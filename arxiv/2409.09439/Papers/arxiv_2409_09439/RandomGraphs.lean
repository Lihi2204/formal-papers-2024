module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphMoments
public import PaperLib.Probability.PointProcess.SecondOrderPoincare
public import PaperLib.Probability.StochasticGeometry.RggSubgraph
public import PaperLib.Probability.StochasticGeometry.RggSubgraphConcentration

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.PointProcess.SkorokhodDomain
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2409_09439.NonUniformBounds

/-!
# Random Geometric Graph Bounds (Section 5.2) and Erdős–Rényi Bounds (Section 5.4)

Formalization of Sections 5.2 and 5.4 of Butzek and Eichelsbacher (`arXiv:2409.09439`):

* **Section 5.2 (`main.tex:893-931`, Random Geometric Graph Subgraph Counts)**:
  * `SchulteThaleRggConcentrationHypothesis` (`schulteThaleRggConcentrationHypothesis_iff`):
    unrefereed `arXiv:2304.00876` preprint concentration hypothesis for Poisson random geometric
    subgraph counts (`2 ≤ q`).
  * `exists_section_5_2_standing_hypotheses_witness`: non-vacuity under standard Lean axioms of
    all joint standing hypotheses of Section 5.2 (`d = 1`, `W = Metric.closedBall 0 (1 / 2)`,
    connected pattern `G = K_2` on `q = 2` vertices, intensities `t_n = n + 2 → ∞`, radius
    `r_n = 1 > 0`, variance lower bound `(5.4)` with `v = 1 > 0`, and positive concentration rate
    `rggRateConst > 0`).
  * `not_theorem_5_3_literal_unstandardized` & `not_theorem_5_3_literal`: Case-1 counterexamples
    under standard Lean axioms showing that the literal unstandardized `S_n(G)` CDF display of
    Theorem 5.3 fails on `W = [-1/2, 1/2] ⊂ ℝ¹`, `G = K_2`, `r_n = 1`, `t_n = n + 2` at `z = 1`.
  * `theorem_5_3` (`main.tex:920-931`): uniform and non-uniform Berry–Esseen bounds together with
    the second-order Poisson Poincaré rate bound for the standardized subgraph count
    `F_n = rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)` for every
    connected pattern graph `G` (`q = 1` proved unconditionally via Poisson Chernoff bounds, and
    `2 ≤ q` conditional on `hST : SchulteThaleRggConcentrationHypothesis`).
  * `exists_theorem_5_3_witness`: instantiation of `theorem_5_3` on the Section 5.2 `K_2`
    configuration.
* **Section 5.4 (`main.tex:1023-1055`, Sparse-Boundary Counterexample + Repaired Theorem 5.7)**:
  * `not_theorem_5_7_without_psi_lower_bound`: counterexample under standard Lean axioms showing
    that Theorem 5.7 fails for `G₀ = K_2` (`k = 4`) when `(1 - p) * Ψ` is allowed to approach `0`
    (`p → 0⁺` on `Fin 2`).
  * `theorem_5_7` (`\label{Theorem:NU_ER}`, `main.tex:1037-1048`): repaired non-uniform
    Berry–Esseen bound for normalized subgraph counts in `G(V, p)` under the standard
    Ruciński–Janson regime `c₀ ≤ (1 - p) * Ψ`, together with a concrete non-vacuity witness
    `exists_theorem_5_7_witness`.

## Formalization Notes

* **Section 5.2, Theorem 5.3 (`main.tex:899, 916, 920-931`)**: `main.tex:899` defines `S_n(G)` as
  the uncentered, unstandardized non-induced subgraph count `(1 / q!) ∑ f(x_1, …, x_q, G, r_n)`,
  whereas `main.tex:916` (which also prints `e^{-x^2/4}` for `e^{-z^2/4}`) and `main.tex:926` print
  `S_n(G)` in `P(· > z/2)` and `|P(· ≤ z) - Φ(z)|` as a typographical shorthand for the centered,
  variance-standardized functional `F_n = (S_n(G) - E[S_n(G)]) / √(Var(S_n(G)))` required by
  Remark 2.6 (`main.tex:399-415`) and the Schulte–Thäle concentration inequality
  (`arXiv:2304.00876`, Theorem 3.2 & Corollary 4.2, cited at `main.tex:902-913`). We commit both
  the literal unstandardized refutations `not_theorem_5_3_literal_unstandardized` and
  `not_theorem_5_3_literal` and the repaired standardized theorem `theorem_5_3` on `F_n`
  (`rggSubgraphNormalized`), together with `exists_section_5_2_standing_hypotheses_witness` and
  `exists_theorem_5_3_witness`.
* **Section 5.4, Theorem 5.7 (`main.tex:1037-1048`)**: Ruciński (1988, Theorem 2) gives uniformly
  bounded `2k`-th standardized moments only when `(1 - p) * Ψ` is bounded away from `0` (when
  `(1 - p) * Ψ → 0`, `F` degenerates to a centered Poisson or Bernoulli limit with unbounded
  standardized moments as `p → 0⁺`). Adding `c₀ ≤ (1 - p) * Ψ` (`c₀ > 0`) restores Theorem 5.7; we
  pair the repaired theorem `theorem_5_7` with the counterexample
  `not_theorem_5_7_without_psi_lower_bound`.
-/

universe u v

public section

noncomputable section

open Bornology Filter Finset MeasureTheory PaperLib PaperLib.ProbabilityTheory
  PaperLib.SimpleGraph ProbabilityTheory Real Set SimpleGraph
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09439

/-! ### Section 5.2: Random Geometric Graph Subgraph Counts (Theorem 5.3) -/

private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private abbrev rggUnitWindow : Set R1 :=
  Metric.closedBall 0 (1 / 2)

private lemma volume_closedBall_r1 {r : ℝ} (_hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : R1) r) = ENNReal.ofReal (2 * r) := by
  let e : R1 ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [PiLp.norm_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Real.norm_eq_abs, sq_abs,
          Finset.sum_singleton, Real.sqrt_sq_eq_abs]
        rfl }
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre : e ⁻¹' Metric.closedBall (0 : ℝ) r = Metric.closedBall (0 : R1) r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← e.norm_map x]
  rw [← hpre, hmp.measure_preimage (measurableSet_closedBall.nullMeasurableSet),
    Real.closedBall_eq_Icc, Real.volume_Icc]
  congr 1
  ring

private lemma volume_real_closedBall_one_r1 :
    (volume (Metric.closedBall (0 : R1) 1)).toReal = 2 := by
  rw [volume_closedBall_r1 zero_le_one, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma volume_rggUnitWindow : volume rggUnitWindow = 1 := by
  rw [volume_closedBall_r1 (by norm_num)]
  norm_num

private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv⟩

private lemma rggSubgraphCount_k2_finset_subset_unitWindow (S : Finset R1)
    (hS : (S : Set R1) ⊆ rggUnitWindow) :
    rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (∑ a ∈ S, Measure.dirac a) =
      (S.card.descFactorial 2 : ℝ) / 2 := by
  rw [rggSubgraphCount_finsetSum_dirac_eq_sum_embedding]
  have hterm : ∀ f : Fin 2 ↪ S,
      rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (fun i ↦ (f i).1) = 1 / 2 := fun f ↦ by
    refine rggTupleSubgraphCount_top_fin_two_of_le ?_
    have h0 : dist (f 0).1 0 ≤ 1 / 2 := Metric.mem_closedBall.mp (hS (f 0).2)
    have h1 : dist (f 1).1 0 ≤ 1 / 2 := Metric.mem_closedBall.mp (hS (f 1).2)
    calc dist (f 0).1 (f 1).1 ≤ dist (f 0).1 0 + dist 0 (f 1).1 := dist_triangle _ 0 _
      _ = dist (f 0).1 0 + dist (f 1).1 0 := by rw [dist_comm 0]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h0 h1
      _ = 1 := by norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, nsmul_eq_mul]
  ring

private lemma window_toMeasure_W_eq_card {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W) (hWb : IsBounded W)
    (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    (ω.window W).toMeasure W = ((ω.pts ∩ W).ncard : ℝ≥0∞) ∧
      (ω.window W).toMeasure Set.univ = ((ω.pts ∩ W).ncard : ℝ≥0∞) ∧
      ⌊((ω.window W).toMeasure W).toNNReal⌋₊ = (ω.pts ∩ W).ncard := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := (ω.finite_inter hWb).toFinset
  have hptsW : (ω.window W).pts ∩ W = (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [S]
  have hptsu : (ω.window W).pts ∩ Set.univ = (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [S]
  have hpts0 : ω.pts ∩ W = (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [S]
  have hnc : (ω.pts ∩ W).ncard = S.card := by rw [hpts0, Set.ncard_coe_finset]
  have hW : (ω.window W).toMeasure W = ((ω.pts ∩ W).ncard : ℝ≥0∞) := by
    rw [PointConfig.toMeasure_apply _ hWm, hptsW, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, hnc]
  have hu : (ω.window W).toMeasure Set.univ = ((ω.pts ∩ W).ncard : ℝ≥0∞) := by
    rw [PointConfig.toMeasure_apply _ MeasurableSet.univ, hptsu,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, hnc]
  exact ⟨hW, hu, by rw [hW]; simp⟩

private lemma rggSubgraphCount_k2_window_eq_descFactorial (ω : PointConfig R1) :
    rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (ω.window rggUnitWindow).toMeasure =
      ((⌊((ω.window rggUnitWindow).toMeasure rggUnitWindow).toNNReal⌋₊).descFactorial 2 : ℝ) /
        2 := by
  classical
  have hWb : IsBounded rggUnitWindow := Metric.isBounded_closedBall
  let S : Finset R1 := (ω.finite_inter hWb).toFinset
  have hS_sub : (S : Set R1) ⊆ rggUnitWindow := fun y hy ↦ by
    have hy' : y ∈ ω.pts ∩ rggUnitWindow := by simpa [S] using hy
    exact hy'.2
  have hmeas : (ω.window rggUnitWindow).toMeasure = ∑ a ∈ S, Measure.dirac a := by
    ext A hA
    rw [PointConfig.toMeasure_apply _ hA]
    have hsum_apply : (∑ a ∈ S, Measure.dirac a) A = ∑ a ∈ S, Measure.dirac a A := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
    rw [hsum_apply]
    have hpts : (ω.window rggUnitWindow).pts ∩ A = ↑(S.filter (· ∈ A)) := by ext y; simp [S]
    rw [hpts, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.dirac_apply' _ hA]
    by_cases ha : a ∈ A <;> simp [ha]
  have hncard := (window_toMeasure_W_eq_card measurableSet_closedBall hWb ω).2.2
  have hS_card : (ω.pts ∩ rggUnitWindow).ncard = S.card := by
    have hpts0 : ω.pts ∩ rggUnitWindow = (S : Set R1) := by ext y; simp [S]
    rw [hpts0, Set.ncard_coe_finset]
  rw [hncard, hS_card, hmeas, rggSubgraphCount_k2_finset_subset_unitWindow S hS_sub]

private lemma descFactorial_two_sq_eq (k : ℕ) :
    ((k.descFactorial 2 : ℝ) / 2) ^ 2 =
      (1 / 4 : ℝ) * (k.descFactorial 4 : ℝ) + (k.descFactorial 3 : ℝ) +
        (1 / 2 : ℝ) * (k.descFactorial 2 : ℝ) := by
  rcases k with _ | _ | _ | _ | k <;> simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · push_cast; ring

private lemma poisson_memLp_two_and_mean_var (lam : ℝ≥0) (g : ℕ → ℝ) (hg_nn : ∀ k, 0 ≤ g k)
    {m1 m2 : ℝ} (hm1_nn : 0 ≤ m1) (hm2_nn : 0 ≤ m2)
    (hs1 : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * g k) m1)
    (hs2 : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * (g k) ^ 2) m2) :
    MemLp g 2 (poissonMeasure lam) ∧
      ∫ k : ℕ, g k ∂poissonMeasure lam = m1 ∧
      Var[g; poissonMeasure lam] = m2 - m1 ^ 2 := by
  have hlint_sq : ∫⁻ k, ENNReal.ofReal ((g k) ^ 2) ∂poissonMeasure lam = ENNReal.ofReal m2 :=
    lintegral_ofReal_poissonMeasure (fun k ↦ sq_nonneg (g k)) lam hs2
  have hmem : MemLp g 2 (poissonMeasure lam) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have heq : (fun k : ℕ ↦ ‖g k‖ₑ ^ (2 : ℝ)) = fun k : ℕ ↦ ENNReal.ofReal ((g k) ^ 2) := by
      ext k
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, hlint_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hlint1 : ∫⁻ k, ENNReal.ofReal (g k) ∂poissonMeasure lam = ENNReal.ofReal m1 :=
    lintegral_ofReal_poissonMeasure hg_nn lam hs1
  have hint1 : Integrable g (poissonMeasure lam) := hmem.integrable one_le_two
  have hmean : ∫ k : ℕ, g k ∂poissonMeasure lam = m1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall hg_nn)
    rw [hlint1] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn) hm1_nn).mp hof
  have hint2 : Integrable (fun k : ℕ ↦ (g k) ^ 2) (poissonMeasure lam) := hmem.integrable_sq
  have hm2 : ∫ k : ℕ, (g k) ^ 2 ∂poissonMeasure lam = m2 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint2
      (Filter.Eventually.of_forall fun k ↦ sq_nonneg (g k))
    rw [hlint_sq] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun k ↦ sq_nonneg (g k)) hm2_nn).mp hof
  have hvar : Var[g; poissonMeasure lam] = m2 - m1 ^ 2 := by
    rw [variance_eq_integral hmem.aemeasurable]
    let μg : ℝ := ∫ x : ℕ, g x ∂poissonMeasure lam
    have hexp : (fun k : ℕ ↦ (g k - μg) ^ 2) =
        fun k : ℕ ↦ ((g k) ^ 2 - (2 * μg) * g k) + μg ^ 2 := by
      ext k; ring
    rw [hexp, integral_add (f := fun k : ℕ ↦ (g k) ^ 2 - (2 * μg) * g k) (g := fun _ ↦ μg ^ 2)
        (hint2.sub (hint1.const_mul _)) (integrable_const _),
      integral_sub (f := fun k : ℕ ↦ (g k) ^ 2) (g := fun k : ℕ ↦ (2 * μg) * g k)
        hint2 (hint1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm2]
    dsimp only [μg]
    rw [hmean]
    ring
  exact ⟨hmem, hmean, hvar⟩

private lemma poisson_pair_count_mean_and_var (lam : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k.descFactorial 2 : ℝ) / 2) 2 (poissonMeasure lam) ∧
      ∫ k : ℕ, (k.descFactorial 2 : ℝ) / 2 ∂poissonMeasure lam = (lam : ℝ) ^ 2 / 2 ∧
      Var[fun k : ℕ ↦ (k.descFactorial 2 : ℝ) / 2; poissonMeasure lam] =
        (lam : ℝ) ^ 3 + (lam : ℝ) ^ 2 / 2 := by
  let g : ℕ → ℝ := fun k ↦ (k.descFactorial 2 : ℝ) / 2
  have hs2 := (hasSum_descFactorial_poissonMeasure lam 2).div_const 2
  have hs3 := hasSum_descFactorial_poissonMeasure lam 3
  have hs4 := (hasSum_descFactorial_poissonMeasure lam 4).div_const 4
  have hs1' : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * g k) ((lam : ℝ) ^ 2 / 2) := by
    convert hs2 using 1; funext k; dsimp only [g]; ring
  have hs2' : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * (g k) ^ 2)
      ((lam : ℝ) ^ 4 / 4 + (lam : ℝ) ^ 3 + (lam : ℝ) ^ 2 / 2) := by
    convert (hs4.add hs3).add hs2 using 1
    funext k; dsimp only [g]; rw [descFactorial_two_sq_eq k]; ring
  have hres := poisson_memLp_two_and_mean_var lam g (fun k ↦ by dsimp only [g]; positivity)
    (by positivity) (by positivity) hs1' hs2'
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.2]
  ring

private lemma hasLaw_window_count {d : ℕ} (t : ℝ) (ht : 0 < t)
    {W : Set (EuclideanSpace ℝ (Fin d))}
    [NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    (hWm : MeasurableSet W) (hWfin : volume W < ⊤) :
    HasLaw (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ⌊((ω.window W).toMeasure W).toNNReal⌋₊)
      (poissonMeasure (t * (volume W).toReal).toNNReal)
      (poissonConfigMeasure t.toNNReal volume) := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure
    (S := EuclideanSpace ℝ (Fin d)) t.toNNReal volume
  have hlt : (t.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d)))) W < ∞ := by
    rw [smul_apply, ENNReal.smul_def]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hWfin
  have hlaw0 := hprm.hasLaw_natFloor hWm hlt
  have hrate : ((t.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d)))) W).toNNReal =
      (t * (volume W).toReal).toNNReal := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (mul_nonneg ht.le ENNReal.toReal_nonneg)]
    change ((t.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d)))) W).toReal =
      t * (volume W).toReal
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.coe_toNNReal t ht.le]
  rw [hrate] at hlaw0
  have heq : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      (ω.window W).toMeasure W = ω.toMeasure W := fun ω ↦ by
    rw [PointConfig.toMeasure_apply _ hWm, PointConfig.toMeasure_apply _ hWm]
    congr 2; ext x; simp
  exact hlaw0.congr (Filter.Eventually.of_forall fun ω ↦ by simp [heq ω])

private lemma nullSingletonClass_volume_r1 : NullSingletonClass (volume : Measure R1) := by
  have : Nontrivial R1 :=
    ⟨⟨EuclideanSpace.single 0 (1 : ℝ), 0, fun h ↦ by
      rw [PiLp.single_eq_zero_iff] at h; exact one_ne_zero h⟩⟩
  exact inferInstance

private lemma hasLaw_window_count_rggUnitWindow (lam : ℝ≥0) (hlam : 0 < (lam : ℝ)) :
    HasLaw (fun ω : PointConfig R1 ↦
      ⌊((ω.window rggUnitWindow).toMeasure rggUnitWindow).toNNReal⌋₊)
      (poissonMeasure lam) (poissonConfigMeasure lam volume) := by
  have := nullSingletonClass_volume_r1
  have hvol1 : (volume rggUnitWindow).toReal = 1 := by rw [volume_rggUnitWindow]; simp
  have hlam_eq : ((lam : ℝ) * (volume rggUnitWindow).toReal).toNNReal = lam := by
    rw [hvol1, mul_one, Real.toNNReal_coe]
  have hlaw := hasLaw_window_count (lam : ℝ) hlam (W := rggUnitWindow) measurableSet_closedBall
    (by rw [volume_rggUnitWindow]; exact ENNReal.one_lt_top)
  rw [hlam_eq, Real.toNNReal_coe] at hlaw
  exact hlaw

private lemma section_5_2_k2_variance_ge (n : ℕ) :
    let t_n : ℝ := (n : ℝ) + 2
    let κ_1 := (volume (Metric.closedBall (0 : R1) 1)).toReal
    let P_n := poissonConfigMeasure t_n.toNNReal volume
    1 * max (t_n ^ (2 - 1) * (κ_1 * (1 : ℝ) ^ 1) ^ (2 * 2 - 2))
        (t_n ^ 2 * (κ_1 * (1 : ℝ) ^ 1) ^ (2 - 1)) ≤
      Var[fun ω ↦ rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1
        (ω.window rggUnitWindow).toMeasure; P_n] := by
  let t_n : ℝ := (n : ℝ) + 2
  let lam : ℝ≥0 := t_n.toNNReal
  have ht_pos : 0 < t_n := by dsimp only [t_n]; positivity
  have hlam : (lam : ℝ) = t_n := Real.coe_toNNReal t_n ht_pos.le
  have hlaw := hasLaw_window_count_rggUnitWindow lam (hlam ▸ ht_pos)
  let g : ℕ → ℝ := fun k ↦ (k.descFactorial 2 : ℝ) / 2
  have hfun : (fun ω : PointConfig R1 ↦
      rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (ω.window rggUnitWindow).toMeasure) =
      fun ω ↦ g (⌊((ω.window rggUnitWindow).toMeasure rggUnitWindow).toNNReal⌋₊) := by
    ext ω; exact rggSubgraphCount_k2_window_eq_descFactorial ω
  have hvar_eq : Var[fun ω : PointConfig R1 ↦
      rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (ω.window rggUnitWindow).toMeasure;
      poissonConfigMeasure lam volume] = t_n ^ 3 + t_n ^ 2 / 2 := by
    rw [hfun]
    have hv := variance_map (X := g) (μ := poissonConfigMeasure lam volume)
      Measurable.of_discrete.aemeasurable hlaw.aemeasurable
    rw [hlaw.map_eq, (poisson_pair_count_mean_and_var lam).2.2, hlam] at hv
    exact hv.symm
  change 1 * max (t_n ^ (2 - 1) * ((volume (Metric.closedBall (0 : R1) 1)).toReal * 1 ^ 1) ^
        (2 * 2 - 2))
      (t_n ^ 2 * ((volume (Metric.closedBall (0 : R1) 1)).toReal * 1 ^ 1) ^ (2 - 1)) ≤
    Var[fun ω ↦ rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (ω.window rggUnitWindow).toMeasure;
      poissonConfigMeasure lam volume]
  rw [volume_real_closedBall_one_r1, hvar_eq]
  have ht2 : 2 ≤ t_n := by dsimp only [t_n]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmax : max (t_n ^ (2 - 1) * (2 * (1 : ℝ) ^ 1) ^ (2 * 2 - 2))
      (t_n ^ 2 * (2 * (1 : ℝ) ^ 1) ^ (2 - 1)) = 2 * t_n ^ 2 := by
    rw [show t_n ^ (2 - 1) * (2 * (1 : ℝ) ^ 1) ^ (2 * 2 - 2) = 4 * t_n by norm_num; ring,
      show t_n ^ 2 * (2 * (1 : ℝ) ^ 1) ^ (2 - 1) = 2 * t_n ^ 2 by norm_num; ring]
    exact max_eq_right (by nlinarith)
  have hcube : 2 * t_n ^ 2 ≤ t_n ^ 3 := by nlinarith [sq_nonneg t_n]
  rw [hmax, one_mul]
  linarith [sq_nonneg t_n]

/-- **Section 5.2 Joint Standing-Hypothesis Non-Vacuity Witness (`main.tex:893-931`,
under standard Lean axioms)**:
explicitly exhibits dimension `d = 1`, compact convex window `W = [-1/2, 1/2]` with nonempty
interior, connected pattern graph `G = K_2` on `q = 2` vertices, diverging positive intensities
`t_n = n + 2 → +∞`, positive radii `r_n = 1`, variance constant `v = 1 > 0` satisfying `(5.4)`
(`main.tex:906`), and positive concentration rate `rggRateConst > 0`. -/
theorem exists_section_5_2_standing_hypotheses_witness :
    ∃ (d q : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph (Fin q))
      (t r : ℕ → ℝ) (v : ℝ),
      2 ≤ q ∧ Convex ℝ W ∧ IsCompact W ∧ (interior W).Nonempty ∧ G.Connected ∧
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ (∀ n, 0 < r n) ∧ 0 < v ∧
      (∀ n,
        let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
            ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
          Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) ∧
      ∀ n, 0 < rggRateConst d v (t n) (r n) q (volume W).toReal := by
  refine ⟨1, 2, rggUnitWindow, ⊤, fun n ↦ (n : ℝ) + 2, fun _ ↦ 1, 1, le_rfl,
    convex_closedBall 0 (1 / 2), isCompact_closedBall 0 (1 / 2),
    ⟨0, by rw [show rggUnitWindow = Metric.closedBall (0 : R1) (1 / 2) from rfl,
      interior_closedBall (0 : R1) (by norm_num)]; simp⟩,
    connected_top_fin_two, fun n ↦ by positivity,
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, fun _ ↦ zero_lt_one, zero_lt_one,
    section_5_2_k2_variance_ge,
    fun n ↦ rggRateConst_pos 1 zero_lt_one (by positivity) zero_lt_one (by norm_num) _⟩

/-- **Refutation of Literal Theorem 5.3 (`main.tex:920-931`, under standard Lean axioms)**:
under all standing hypotheses of Section 5.2 (`W = [-1/2, 1/2] ⊂ ℝ¹`, `G = K_2` on `q = 2`
vertices, `t_n = n + 2 → +∞`, `r_n = 1 > 0`, `v = 1 > 0` satisfying `(5.4)`), for **every**
nonnegative converging rate sequence `A_n → 0` and **every** constant `c : ℝ`, the unstandardized
CDF bound of Theorem 5.3 fails at `z = 1 > 0` for sufficiently large `n`. -/
theorem not_theorem_5_3_literal_unstandardized :
    ∃ (d q : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph (Fin q))
      (t r : ℕ → ℝ) (v : ℝ),
      2 ≤ q ∧ Convex ℝ W ∧ IsCompact W ∧ (interior W).Nonempty ∧ G.Connected ∧
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ (∀ n, 0 < r n) ∧ 0 < v ∧
      (∀ n,
        let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
            ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
          Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) ∧
      ∀ (A : ℕ → ℝ), (∀ n, 0 ≤ A n) → Tendsto A atTop (𝓝 0) →
        ¬ ∃ c : ℝ, ∀ (n : ℕ) (z : ℝ), 0 < z →
          let P_n := poissonConfigMeasure (t n).toNNReal volume
          let volW := (volume W).toReal
          let rate_n := rggRateConst d v (t n) (r n) q volW
          |P_n.real {ω | rggSubgraphCount G (r n) (ω.window W).toMeasure ≤ z} -
              cdf (gaussianReal 0 1) z| ≤
            (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / (2 : ℝ) ^ (q + 2))
                ((z ^ (1 / (q : ℝ)) / (2 : ℝ) ^ (1 / (q : ℝ))) * rate_n ^ (1 / (q : ℝ)))) +
              c * Real.exp (-z ^ 2 / 4)) * A n := by
  let t : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  let r : ℕ → ℝ := fun _ ↦ 1
  refine ⟨1, 2, rggUnitWindow, ⊤, t, r, 1, le_rfl,
    convex_closedBall 0 (1 / 2), isCompact_closedBall 0 (1 / 2),
    ⟨0, by rw [show rggUnitWindow = Metric.closedBall (0 : R1) (1 / 2) from rfl,
      interior_closedBall (0 : R1) (by norm_num)]; simp⟩,
    connected_top_fin_two, fun n ↦ by dsimp only [t]; positivity,
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, fun _ ↦ zero_lt_one, zero_lt_one,
    section_5_2_k2_variance_ge, fun A hA_nn hA_lim ⟨c, hbound⟩ ↦ ?_⟩
  have hcdf_ge : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) 1 := by
    have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      have h1 := gaussianQ_eq_one_sub_cdf 0
      rw [gaussianQ_zero] at h1; linarith
    exact h0 ▸ (cdf (gaussianReal 0 1)).mono zero_le_one
  have hprob_le : ∀ n : ℕ, 34 ≤ n →
      (poissonConfigMeasure (t n).toNNReal volume).real
        {ω : PointConfig R1 |
          rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) (r n)
            (ω.window rggUnitWindow).toMeasure ≤ 1} ≤
      1 / 4 := fun n hn34 ↦ by
    let lam : ℝ≥0 := (t n).toNNReal
    have ht_pos : 0 < t n := by dsimp only [t]; positivity
    have hlam : (lam : ℝ) = t n := Real.coe_toNNReal (t n) ht_pos.le
    have hlaw := hasLaw_window_count_rggUnitWindow lam (hlam ▸ ht_pos)
    let N_fn : PointConfig R1 → ℕ :=
      fun ω ↦ ⌊((ω.window rggUnitWindow).toMeasure rggUnitWindow).toNNReal⌋₊
    have hsub : {ω : PointConfig R1 |
        rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) (r n)
          (ω.window rggUnitWindow).toMeasure ≤ 1} ⊆
        N_fn ⁻¹' ({0, 1, 2} : Set ℕ) := fun ω hω ↦ by
      have hcount := rggSubgraphCount_k2_window_eq_descFactorial ω
      change rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1
        (ω.window rggUnitWindow).toMeasure ≤ 1 at hω
      rw [hcount] at hω
      by_contra hnot
      have hnot' : N_fn ω ≠ 0 ∧ N_fn ω ≠ 1 ∧ N_fn ω ≠ 2 := by
        simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] using hnot
      have hk3 : 3 ≤ N_fn ω := by omega
      have hdesc : 6 ≤ (N_fn ω).descFactorial 2 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, tsub_zero, mul_one]
        exact Nat.mul_le_mul (by omega : 2 ≤ N_fn ω - 1) hk3
      have hdesc_real : (6 : ℝ) ≤ ((N_fn ω).descFactorial 2 : ℝ) := by exact_mod_cast hdesc
      linarith
    have hexp_ge : (t n) ^ 3 / 6 ≤ Real.exp (t n) := by
      have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      nlinarith [sq_nonneg (t n), ht_pos]
    have ht36 : 36 ≤ t n := by
      have : (34 : ℝ) ≤ n := by exact_mod_cast hn34
      dsimp only [t]; linarith
    have hpoly_le : Real.exp (-t n) * (1 + t n + (t n) ^ 2 / 2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg (t n)]
    calc (poissonConfigMeasure lam volume).real
            {ω | rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) (r n)
              (ω.window rggUnitWindow).toMeasure ≤ 1}
        ≤ (poissonConfigMeasure lam volume).real (N_fn ⁻¹' ({0, 1, 2} : Set ℕ)) :=
          measureReal_mono hsub
      _ = (poissonMeasure lam).real ({0, 1, 2} : Set ℕ) := by
          rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
            Measure.map_apply_of_aemeasurable hlaw.aemeasurable (by simp)]
      _ = (poissonMeasure lam).real {0} + (poissonMeasure lam).real {1} +
            (poissonMeasure lam).real {2} := by
          have h012 : ({0, 1, 2} : Set ℕ) = ({0} ∪ {1}) ∪ {2} := by ext x; simp; tauto
          rw [h012, measureReal_union (by simp) (by simp), measureReal_union (by simp) (by simp)]
      _ = Real.exp (-t n) * (1 + t n + (t n) ^ 2 / 2) := by
          simp only [poissonMeasure_real_singleton, hlam]; norm_num [Nat.factorial]; ring
      _ ≤ 1 / 4 := hpoly_le
  let K : ℝ := Real.sqrt 2 + |c| + 1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((by simpa [mul_zero] using hA_lim.const_mul K :
    Tendsto (fun n ↦ K * A n) atTop (𝓝 0)).eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 4)))
  let n₀ : ℕ := max 34 N₁
  have hlhs_ge : 1 / 4 ≤
      |(poissonConfigMeasure (t n₀).toNNReal volume).real
          {ω | rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) (r n₀)
            (ω.window rggUnitWindow).toMeasure ≤ 1} -
        cdf (gaussianReal 0 1) 1| := by
    have hp := hprob_le n₀ (le_max_left 34 N₁)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hrhs_le := hbound n₀ 1 zero_lt_one
  have hmin_nn : 0 ≤ min ((1 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 2))
      (((1 : ℝ) ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ (1 / (2 : ℝ))) *
        (rggRateConst 1 1 (t n₀) (r n₀) 2 (volume rggUnitWindow).toReal) ^ (1 / (2 : ℝ))) :=
    le_min (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (rggRateConst_nonneg ..) _))
  have hexp1_le : Real.exp (-(1 / 8) * min ((1 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 2))
      (((1 : ℝ) ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ (1 / (2 : ℝ))) *
        (rggRateConst 1 1 (t n₀) (r n₀) 2
          (volume rggUnitWindow).toReal) ^ (1 / (2 : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp2_le : Real.exp (-(1 : ℝ) ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hcexp_le : c * Real.exp (-(1 : ℝ) ^ 2 / 4) ≤ |c| :=
    (le_abs_self _).trans_eq (abs_mul c _) |>.trans (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hexp2_le (abs_nonneg c)).trans_eq (mul_one |c|))
  have hfac_le : Real.sqrt 2 * Real.exp (-(1 / 8) * min ((1 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 2))
        (((1 : ℝ) ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ (1 / (2 : ℝ))) *
          (rggRateConst 1 1 (t n₀) (r n₀) 2
            (volume rggUnitWindow).toReal) ^ (1 / (2 : ℝ)))) +
      c * Real.exp (-(1 : ℝ) ^ 2 / 4) ≤ K := by
    dsimp only [K]; nlinarith [Real.sqrt_nonneg 2]
  have hrhs_lt : (Real.sqrt 2 * Real.exp (-(1 / 8) * min ((1 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 2))
        (((1 : ℝ) ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ (1 / (2 : ℝ))) *
          (rggRateConst 1 1 (t n₀) (r n₀) 2
            (volume rggUnitWindow).toReal) ^ (1 / (2 : ℝ)))) +
      c * Real.exp (-(1 : ℝ) ^ 2 / 4)) * A n₀ < 1 / 4 :=
    (mul_le_mul_of_nonneg_right hfac_le (hA_nn n₀)).trans_lt (hN₁ n₀ (le_max_right 34 N₁))
  linarith

/-- **Negation of Literal Universal Theorem 5.3 (`main.tex:920-931`, under standard Lean
axioms)**:
direct negation `¬ (∀ ...)` of the literal compiled statement of Theorem 5.3 across all standing
hypotheses of Section 5.2 (`main.tex:893-931`). -/
theorem not_theorem_5_3_literal :
    ¬ ∀ (d q : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph (Fin q))
      (t r A : ℕ → ℝ) (v : ℝ),
      Convex ℝ W → IsCompact W → (interior W).Nonempty → G.Connected →
      (∀ n, 0 < t n) → Tendsto t atTop atTop → (∀ n, 0 < r n) → 0 < v →
      (∀ n, 0 < A n) → Tendsto A atTop (𝓝 0) →
      (∀ n,
        let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
            ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
          Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) →
      ∃ c : ℝ, ∀ (n : ℕ) (z : ℝ), 0 < z →
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        let volW := (volume W).toReal
        let rate_n := rggRateConst d v (t n) (r n) q volW
        |P_n.real {ω | rggSubgraphCount G (r n) (ω.window W).toMeasure ≤ z} -
            cdf (gaussianReal 0 1) z| ≤
          (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / (2 : ℝ) ^ (q + 2))
              ((z ^ (1 / (q : ℝ)) / (2 : ℝ) ^ (1 / (q : ℝ))) * rate_n ^ (1 / (q : ℝ)))) +
            c * Real.exp (-z ^ 2 / 4)) * A n := by
  intro hall
  obtain ⟨d, q, W, G, t, r, v, _, hconv, hcomp, hint, hconn, ht_pos, ht_lim, hr_pos, hv_pos,
    hvar, hrefut⟩ := not_theorem_5_3_literal_unstandardized
  let A : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) ^ (-(1 / 2 : ℝ))
  have hA_pos : ∀ n, 0 < A n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hA_lim : Tendsto A atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact hrefut A (fun n ↦ (hA_pos n).le) hA_lim
    (hall d q W G t r A v hconv hcomp hint hconn ht_pos ht_lim hr_pos hv_pos hA_pos hA_lim hvar)

private lemma eNNReal_rpow_half_eq_ofReal_sqrt {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a.toReal) := by
  rw [Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal ha]

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂P)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hrpow : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (f ω ^ 2) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hrpow, ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    eNNReal_rpow_half_eq_ofReal_sqrt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : eLpNorm f 1 P ≤ eLpNorm f 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    eLpNorm_two_eq_ofReal_sqrt_integral_sq hf] at h1
  have hl1 : ∫⁻ ω, ‖f ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |f ω| ∂P) := by
    rw [lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (f ω),
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable one_le_two).abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hl1] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h1

/-- **Unrefereed Preprint Hypothesis (`arXiv:2304.00876`) for Poisson Random Geometric Subgraph
Concentration**: conditional `Prop` hypothesis encoding the subexponential upper-tail bound from
the unrefereed `arXiv`-only preprint by M. Schulte and C. Thäle, *"Moderate deviations on Poisson
chaos"*, `arXiv:2304.00876` (2023), for Section 5.2 (`theorem_5_3`). -/
def SchulteThaleRggConcentrationHypothesis : Prop :=
  ∀ (d q : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph (Fin q))
    (t r : ℕ → ℝ) (v : ℝ),
    2 ≤ q → Convex ℝ W → IsCompact W → (interior W).Nonempty → G.Connected →
    (∀ n, 0 < t n) → Tendsto t atTop atTop → (∀ n, 0 < r n) → 0 < v →
    (∀ n,
      let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
      let P_n := poissonConfigMeasure (t n).toNNReal volume
      v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
          ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
        Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) →
    ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      let P_n := poissonConfigMeasure (t n).toNNReal volume
      let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
      let rate_n := rggRateConst d v (t n) (r n) q (volume W).toReal
      P_n.real {ω | z ≤ |F_n ω|} ≤
        2 * Real.exp (-(1 / 4) * min (z ^ 2 / (2 : ℝ) ^ q) ((rate_n * z) ^ ((1 : ℝ) / (q : ℝ))))

/-- Characterization of `Papers.arxiv_2409_09439.SchulteThaleRggConcentrationHypothesis`. -/
theorem schulteThaleRggConcentrationHypothesis_iff :
    SchulteThaleRggConcentrationHypothesis ↔
      ∀ (d q : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))) (G : SimpleGraph (Fin q))
        (t r : ℕ → ℝ) (v : ℝ),
        2 ≤ q → Convex ℝ W → IsCompact W → (interior W).Nonempty → G.Connected →
        (∀ n, 0 < t n) → Tendsto t atTop atTop → (∀ n, 0 < r n) → 0 < v →
        (∀ n,
          let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
          let P_n := poissonConfigMeasure (t n).toNNReal volume
          v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
              ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
            Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) →
        ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
          let P_n := poissonConfigMeasure (t n).toNNReal volume
          let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
          let rate_n := rggRateConst d v (t n) (r n) q (volume W).toReal
          P_n.real {ω | z ≤ |F_n ω|} ≤
            2 * Real.exp (-(1 / 4) *
              min (z ^ 2 / (2 : ℝ) ^ q) ((rate_n * z) ^ ((1 : ℝ) / (q : ℝ)))) :=
  Iff.rfl

private lemma simpleGraph_fin_one_eq_bot (G : SimpleGraph (Fin 1)) : G = ⊥ := by
  ext u v; fin_cases u; fin_cases v; simp

private lemma rggSubgraphCount_q_one_eq_natFloor {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W) (hWb : IsBounded W)
    (G : SimpleGraph (Fin 1)) (r : ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    rggSubgraphCount G r (ω.window W).toMeasure =
      (⌊((ω.window W).toMeasure W).toNNReal⌋₊ : ℝ) := by
  obtain ⟨_, hS_univ, hcard⟩ := window_toMeasure_W_eq_card hWm hWb ω
  have hfin : IsFiniteMeasure (ω.window W).toMeasure :=
    ⟨by rw [hS_univ]; exact ENNReal.natCast_lt_top _⟩
  rw [hcard, simpleGraph_fin_one_eq_bot G, rggSubgraphCount_apply]
  have hinj : {x : Fin 1 → EuclideanSpace ℝ (Fin d) | Function.Injective x} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Function.injective_of_subsingleton x
  have htupl : (fun x : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
      rggTupleSubgraphCount (⊥ : SimpleGraph (Fin 1)) r x) = fun _ ↦ (1 : ℝ) := by
    ext x; rw [rggTupleSubgraphCount_bot]; norm_num [Nat.factorial]
  rw [hinj, Measure.restrict_univ, htupl, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.pi_univ, Fin.prod_univ_one, hS_univ, ENNReal.toReal_natCast]

private lemma measurable_rggSubgraphCount_q_one {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W) (hWb : IsBounded W)
    (G : SimpleGraph (Fin 1)) (r : ℝ) :
    Measurable (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      rggSubgraphCount G r (ω.window W).toMeasure) := by
  have heq : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      rggSubgraphCount G r (ω.window W).toMeasure) =
      fun ω ↦ ((ω.pts ∩ W).ncard : ℝ) := by
    ext ω
    obtain ⟨hS_W, _, _⟩ := window_toMeasure_W_eq_card hWm hWb ω
    rw [rggSubgraphCount_q_one_eq_natFloor hWm hWb G r ω, hS_W]; simp
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_ncard_inter_pointConfig hWm)

private lemma poisson_count_mean_and_var (lam : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure lam) ∧
      ∫ k : ℕ, (k : ℝ) ∂poissonMeasure lam = (lam : ℝ) ∧
      Var[fun k : ℕ ↦ (k : ℝ); poissonMeasure lam] = (lam : ℝ) := by
  have hs1 : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ)) (lam : ℝ) := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero] using
      hasSum_descFactorial_poissonMeasure lam 1
  have hs2 : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ 2)
      ((lam : ℝ) ^ 2 + (lam : ℝ)) := by
    convert (hasSum_descFactorial_poissonMeasure lam 2).add hs1 using 1
    funext k
    have hk2 : (k : ℝ) ^ 2 = (k.descFactorial 2 : ℝ) + (k : ℝ) := by
      rcases k with _ | k
      · norm_num
      · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; push_cast; ring
    rw [hk2]; ring
  have hres := poisson_memLp_two_and_mean_var lam (fun k : ℕ ↦ (k : ℝ))
    (fun k ↦ Nat.cast_nonneg k) lam.2 (add_nonneg (sq_nonneg _) lam.2) hs1 hs2
  exact ⟨hres.1, hres.2.1, hres.2.2.trans (add_sub_cancel_left _ _)⟩

private lemma integrable_exp_mul_poissonMeasure (lam : ℝ≥0) (s : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (s * (k : ℝ))) (poissonMeasure lam) ∧
      ∫ k : ℕ, Real.exp (s * (k : ℝ)) ∂poissonMeasure lam =
        Real.exp ((lam : ℝ) * (Real.exp s - 1)) := by
  have hexp_sum : HasSum (fun k : ℕ ↦ ((lam : ℝ) * Real.exp s) ^ k / (k.factorial : ℝ))
      (Real.exp ((lam : ℝ) * Real.exp s)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * Real.exp s)
  have hsum : HasSum (fun k : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) * Real.exp (s * (k : ℝ)))
      (Real.exp ((lam : ℝ) * (Real.exp s - 1))) := by
    have hmul := hexp_sum.mul_left (Real.exp (-(lam : ℝ)))
    have hrhs : Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * Real.exp s) =
        Real.exp ((lam : ℝ) * (Real.exp s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrhs] at hmul
    convert hmul using 1
    funext k; rw [mul_comm s (k : ℝ), Real.exp_nat_mul, mul_pow]; ring
  have hlint : ∫⁻ k, ENNReal.ofReal (Real.exp (s * (k : ℝ))) ∂poissonMeasure lam =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * (Real.exp s - 1))) :=
    lintegral_ofReal_poissonMeasure (fun k ↦ (Real.exp_pos _).le) lam hsum
  have hint : Integrable (fun k : ℕ ↦ Real.exp (s * (k : ℝ))) (poissonMeasure lam) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun k : ℕ ↦ ‖Real.exp (s * (k : ℝ))‖ₑ) =
        fun k : ℕ ↦ ENNReal.ofReal (Real.exp (s * (k : ℝ))) := by
      ext k; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ k : ℕ, Real.exp (s * (k : ℝ)) ∂poissonMeasure lam =
      Real.exp ((lam : ℝ) * (Real.exp s - 1)) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun k ↦ (Real.exp_pos _).le)
    rw [hlint] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun k ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).mp hof
  exact ⟨hint, hval⟩

private lemma poissonMeasure_real_exp_markov (lam : ℝ≥0) (s c : ℝ) (S : Set ℕ)
    (hS : ∀ k ∈ S, c ≤ s * (k : ℝ)) :
    (poissonMeasure lam).real S ≤ Real.exp ((lam : ℝ) * (Real.exp s - 1) - c) := by
  obtain ⟨hint, hval⟩ := integrable_exp_mul_poissonMeasure lam s
  have hSm : MeasurableSet S := .of_discrete
  have hmono : ∫ k : ℕ, S.indicator (fun _ ↦ Real.exp c) k ∂poissonMeasure lam ≤
      ∫ k : ℕ, Real.exp (s * (k : ℝ)) ∂poissonMeasure lam := by
    refine integral_mono ((integrable_const (Real.exp c)).indicator hSm) hint fun k ↦ ?_
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk]; exact Real.exp_le_exp.mpr (hS k hk)
    · rw [Set.indicator_of_notMem hk]; exact (Real.exp_pos _).le
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, hval] at hmono
  have hpos : 0 < Real.exp c := Real.exp_pos _
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  exact ((le_div_iff₀ hpos).mpr hmono).trans_eq (div_eq_mul_inv _ _)

private lemma poisson_normalized_tail_bound {lam : ℝ≥0} (hlam : 0 < (lam : ℝ)) {rate u : ℝ}
    (_hrate_nn : 0 ≤ rate) (hrate_le : rate ≤ Real.sqrt (lam : ℝ)) (hu : 0 ≤ u) :
    (poissonMeasure lam).real {k : ℕ | u ≤ |((k : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)|} ≤
      2 * Real.exp (-(1 / 4) * min (u ^ 2 / 2) (rate * u)) := by
  let σ : ℝ := Real.sqrt (lam : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlam
  have hσ_sq : σ ^ 2 = (lam : ℝ) := Real.sq_sqrt hlam.le
  let x : ℝ := u / σ
  have hx_nn : 0 ≤ x := div_nonneg hu hσ_pos.le
  have hu_eq : u = x * σ := (div_mul_cancel₀ u hσ_pos.ne').symm
  have hux : u * σ = x * (lam : ℝ) := by
    calc u * σ = (x * σ) * σ := by rw [hu_eq]
      _ = x * σ ^ 2 := by ring
      _ = x * (lam : ℝ) := by rw [hσ_sq]
  have hu2 : u ^ 2 = x ^ 2 * (lam : ℝ) := by
    calc u ^ 2 = (x * σ) ^ 2 := by rw [hu_eq]
      _ = x ^ 2 * σ ^ 2 := by ring
      _ = x ^ 2 * (lam : ℝ) := by rw [hσ_sq]
  have hmin_l : -(1 / 3 : ℝ) * x ^ 2 * (lam : ℝ) ≤ -(1 / 4) * min (u ^ 2 / 2) (rate * u) := by
    have h1 : -(1 / 3 : ℝ) * x ^ 2 * (lam : ℝ) ≤ -(1 / 4) * (u ^ 2 / 2) := by
      rw [hu2]; nlinarith [hlam.le, sq_nonneg x]
    linarith [min_le_left (u ^ 2 / 2) (rate * u)]
  have hupper : (poissonMeasure lam).real {k : ℕ | (lam : ℝ) + u * σ ≤ (k : ℝ)} ≤
      Real.exp (-(1 / 4) * min (u ^ 2 / 2) (rate * u)) := by
    by_cases hx : x ≤ 1
    · let s : ℝ := (2 / 3 : ℝ) * x
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have hs_le : s ≤ 1 := by dsimp only [s]; linarith
      have hb := Real.exp_bound (by rw [abs_of_nonneg hs_nn]; exact hs_le) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, zero_add, div_one, abs_of_nonneg hs_nn] at hb
      have hexp_le : Real.exp s - 1 ≤ s + (3 / 4 : ℝ) * s ^ 2 := by
        have := (abs_le.mp hb).2; linarith
      refine (poissonMeasure_real_exp_markov lam s (s * ((lam : ℝ) + u * σ)) _
        fun _ hk ↦ mul_le_mul_of_nonneg_left hk hs_nn).trans (Real.exp_le_exp.mpr ?_)
      have h1 : (lam : ℝ) * (Real.exp s - 1) - s * ((lam : ℝ) + u * σ) ≤
          (lam : ℝ) * (s + (3 / 4 : ℝ) * s ^ 2) - s * ((lam : ℝ) + x * (lam : ℝ)) := by
        rw [hux]; nlinarith [hlam.le]
      have h2 : (lam : ℝ) * (s + (3 / 4 : ℝ) * s ^ 2) - s * ((lam : ℝ) + x * (lam : ℝ)) =
          -(1 / 3 : ℝ) * x ^ 2 * (lam : ℝ) := by dsimp only [s]; ring
      exact h1.trans (h2.le.trans hmin_l)
    · push Not at hx
      let s : ℝ := Real.log 2
      have hs_pos : 0 < s := Real.log_pos (by norm_num)
      have h23_lt : (2 / 3 : ℝ) < s := by
        refine (Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_
        have hb := Real.exp_bound
          (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num : |(2 / 3 : ℝ)| ≤ 1)
          (n := 3) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        have hrb := (abs_le.mp hb).2
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)] at hrb
        norm_num at hrb; linarith
      refine (poissonMeasure_real_exp_markov lam s (s * ((lam : ℝ) + u * σ)) _
        fun _ hk ↦ mul_le_mul_of_nonneg_left hk hs_pos.le).trans (Real.exp_le_exp.mpr ?_)
      have hexp_s : Real.exp s = 2 := Real.exp_log (by norm_num)
      have hmul : (2 / 3 : ℝ) * ((lam : ℝ) + x * (lam : ℝ)) ≤ s * ((lam : ℝ) + x * (lam : ℝ)) :=
        mul_le_mul_of_nonneg_right h23_lt.le (by positivity)
      rw [hexp_s, hux]
      have h1 : (lam : ℝ) * (2 - 1) - s * ((lam : ℝ) + x * (lam : ℝ)) ≤
          -(1 / 4 : ℝ) * (x * (lam : ℝ)) := by nlinarith [hlam.le]
      have h2 : -(1 / 4 : ℝ) * (x * (lam : ℝ)) ≤ -(1 / 4) * (rate * u) := by
        rw [← hux]; nlinarith [mul_le_mul_of_nonneg_right hrate_le hu]
      linarith [min_le_right (u ^ 2 / 2) (rate * u)]
  have hlower : (poissonMeasure lam).real {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ} ≤
      Real.exp (-(1 / 4) * min (u ^ 2 / 2) (rate * u)) := by
    rcases lt_trichotomy x 1 with hx | hx | hx
    · let s : ℝ := (2 / 3 : ℝ) * x
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have hs_le : s ≤ 1 := by dsimp only [s]; linarith
      have hb := Real.exp_bound (by rw [abs_neg, abs_of_nonneg hs_nn]; exact hs_le) (n := 2)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, zero_add, div_one, abs_neg, abs_of_nonneg hs_nn] at hb
      have hexp_le : Real.exp (-s) - 1 ≤ -s + (3 / 4 : ℝ) * s ^ 2 := by
        have := (abs_le.mp hb).2; linarith
      refine (poissonMeasure_real_exp_markov lam (-s) (-s * ((lam : ℝ) - u * σ)) _ fun k hk ↦ by
        dsimp only [Set.mem_ofPred_eq] at hk; nlinarith).trans (Real.exp_le_exp.mpr ?_)
      have h1 : (lam : ℝ) * (Real.exp (-s) - 1) - (-s * ((lam : ℝ) - u * σ)) ≤
          (lam : ℝ) * (-s + (3 / 4 : ℝ) * s ^ 2) + s * ((lam : ℝ) - x * (lam : ℝ)) := by
        rw [hux]; nlinarith [hlam.le]
      have h2 : (lam : ℝ) * (-s + (3 / 4 : ℝ) * s ^ 2) + s * ((lam : ℝ) - x * (lam : ℝ)) =
          -(1 / 3 : ℝ) * x ^ 2 * (lam : ℝ) := by dsimp only [s]; ring
      exact h1.trans (h2.le.trans hmin_l)
    · have hu_sig : u = σ := by rw [hu_eq, hx, one_mul]
      have hsub_zero : {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ} = {0} := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hu_sig]
        rw [show σ * σ = (lam : ℝ) by rw [← sq, hσ_sq], sub_self]
        refine ⟨fun hk ↦ ?_, fun hk ↦ by subst hk; simp⟩
        by_contra hne
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      rw [hsub_zero, poissonMeasure_real_singleton, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      refine Real.exp_le_exp.mpr ?_
      have hmin : min (u ^ 2 / 2) (rate * u) ≤ (lam : ℝ) / 2 := by
        refine (min_le_left _ _).trans_eq ?_; rw [hu_sig, hσ_sq]
      linarith [hlam.le]
    · have hneg : (lam : ℝ) - u * σ < 0 := by rw [hux]; nlinarith [hlam]
      have hempty : {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hneg.trans_le (Nat.cast_nonneg k)
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  have hsub : {k : ℕ | u ≤ |((k : ℝ) - (lam : ℝ)) / σ|} ⊆
      {k : ℕ | (lam : ℝ) + u * σ ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ} := by
    intro k hk; simp only [Set.mem_ofPred_eq, Set.mem_union] at hk ⊢
    rcases le_abs.mp hk with h1 | h2
    · left; have := (le_div_iff₀ hσ_pos).mp h1; linarith
    · right; have h2' : ((k : ℝ) - (lam : ℝ)) / σ ≤ -u := by linarith
      have := (div_le_iff₀ hσ_pos).mp h2'; linarith
  calc (poissonMeasure lam).real {k : ℕ | u ≤ |((k : ℝ) - (lam : ℝ)) / σ|}
      ≤ (poissonMeasure lam).real ({k : ℕ | (lam : ℝ) + u * σ ≤ (k : ℝ)} ∪
          {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ}) := measureReal_mono hsub
    _ ≤ (poissonMeasure lam).real {k : ℕ | (lam : ℝ) + u * σ ≤ (k : ℝ)} +
          (poissonMeasure lam).real {k : ℕ | (k : ℝ) ≤ (lam : ℝ) - u * σ} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 / 4) * min (u ^ 2 / 2) (rate * u)) := by
        linarith [hupper, hlower]

/-- **Theorem 5.3 (`main.tex:920-931`, Non-Uniform Berry–Esseen Bound for Standardized Subgraph
Counts in Random Geometric Graphs)**:
under all standing hypotheses of Section 5.2 (`main.tex:893-918`) and, for `2 ≤ q`, the
unrefereed preprint hypothesis `hST : SchulteThaleRggConcentrationHypothesis` (`arXiv:2304.00876`;
`q = 1` is proved unconditionally via Poisson Chernoff bounds), there exist nonnegative uniform
Berry–Esseen error bounds `A n ≥ 0` controlled by the second-order Poisson Poincaré functionals
`A₁..A₅` and a universal constant `c > 0` (`c = 3`) such that the standardized non-induced subgraph
count `F_n = rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)` satisfies the
uniform Berry–Esseen bound for all `n, z`, the second-order Poincaré rate bound for `A n`, and the
non-uniform exponential Berry–Esseen bound for all `n` and `z > 0`. -/
theorem theorem_5_3 (hST : SchulteThaleRggConcentrationHypothesis)
    {d q : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph (Fin q)}
    {t r : ℕ → ℝ} {v : ℝ} (hconv : Convex ℝ W) (hcomp : IsCompact W)
    (hint : (interior W).Nonempty) (hconn : G.Connected)
    (ht_pos : ∀ n, 0 < t n) (ht_top : Tendsto t atTop atTop)
    (hr_pos : ∀ n, 0 < r n) (hv : 0 < v)
    (hvar : ∀ n,
      let κ_d := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
      let P_n := poissonConfigMeasure (t n).toNNReal volume
      v * max ((t n) ^ (q - 1) * (κ_d * (r n) ^ d) ^ (2 * q - 2))
          ((t n) ^ q * (κ_d * (r n) ^ d) ^ (q - 1)) ≤
        Var[fun ω ↦ rggSubgraphCount G (r n) (ω.window W).toMeasure; P_n]) :
    ∃ A : ℕ → ℝ, ∃ c : ℝ,
      0 < c ∧
      (∀ n, 0 ≤ A n) ∧
      (∀ n z,
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
        |P_n.real {ω | F_n ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ A n) ∧
      (∀ n,
        let Λ_n := ((t n).toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict W
        let F_fin := rggSubgraphNormalizedFinite Λ_n.poissonLaw G (r n)
        A n ≤ 2 * Real.sqrt (poissonSecondOrderA1 Λ_n F_fin) +
            Real.sqrt (poissonSecondOrderA2 Λ_n F_fin) +
          3 * (Real.sqrt (poissonSecondOrderA3 Λ_n F_fin) +
            Real.sqrt (poissonSecondOrderA4 Λ_n F_fin + poissonSecondOrderA5 Λ_n F_fin))) ∧
      (∀ (n : ℕ) (z : ℝ), 0 < z →
        let P_n := poissonConfigMeasure (t n).toNNReal volume
        let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
        let volW := (volume W).toReal
        let rate_n := rggRateConst d v (t n) (r n) q volW
        |P_n.real {ω | F_n ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / (2 : ℝ) ^ (q + 2))
              ((z ^ (1 / (q : ℝ)) / (2 : ℝ) ^ (1 / (q : ℝ))) * rate_n ^ (1 / (q : ℝ)))) +
            c * Real.exp (-z ^ 2 / 4)) * A n) := by
  have hq_pos : 0 < q := (Fintype.card_pos_iff.mpr hconn.nonempty).trans_eq (Fintype.card_fin q)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    rcases lt_or_ge q 2 with hq1 | hq2
    · obtain rfl : q = 1 := by omega
      have hWm : MeasurableSet W := hcomp.measurableSet
      have hWb : IsBounded W := hcomp.isBounded
      have hsub_fin0 : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y :=
        fun _ _ ↦ PiLp.ext fun i ↦ Fin.elim0 i
      have hbd : ∀ n (ω : PointConfig (EuclideanSpace ℝ (Fin 0))),
          rggSubgraphCount G (r n) (ω.window W).toMeasure ∈ Set.Icc (0 : ℝ) 1 := fun n ω ↦ by
        classical
        obtain ⟨_, _, hfl⟩ := window_toMeasure_W_eq_card hWm hWb ω
        rw [rggSubgraphCount_q_one_eq_natFloor hWm hWb G (r n) ω, hfl]
        have hpts0 : ω.pts ∩ W = ↑((ω.finite_inter hWb).toFinset) :=
          (ω.finite_inter hWb).coe_toFinset.symm
        have hcard_le : (ω.pts ∩ W).ncard ≤ 1 := by
          rw [hpts0, Set.ncard_coe_finset]
          exact Finset.card_le_one.mpr fun a _ b _ ↦ hsub_fin0 a b
        exact ⟨Nat.cast_nonneg _, by exact_mod_cast hcard_le⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_top.eventually_gt_atTop (1 / v))
      have hvar_le : Var[fun ω ↦ rggSubgraphCount G (r N) (ω.window W).toMeasure;
          poissonConfigMeasure (t N).toNNReal volume] ≤ ((1 - 0) / 2 : ℝ) ^ 2 :=
        variance_le_sq_of_bounded (Filter.Eventually.of_forall (hbd N))
          (measurable_rggSubgraphCount_q_one hWm hWb G (r N)).aemeasurable
      have hvarN := hvar N
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hvarN
      have htN : 1 < v * t N := (div_lt_iff₀' hv).mp (hN N le_rfl)
      have h1 : v * t N ≤ v * max 1 (t N) := mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le
      linarith
    · have hinj_empty : {x : Fin q → EuclideanSpace ℝ (Fin 0) | Function.Injective x} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := PiLp.ext fun i ↦ Fin.elim0 i
        have h01 : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ := hx heq
        have hval := congrArg Fin.val h01; simp at hval
      have hvar0 := hvar 0
      dsimp only at hvar0
      have hκ_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal :=
        ENNReal.toReal_pos ((Metric.isOpen_ball.measure_pos volume
          (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
      have hlhs_pos : 0 < v * max ((t 0) ^ (q - 1) *
          ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal * (r 0) ^ 0) ^
            (2 * q - 2))
          ((t 0) ^ q * ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal *
            (r 0) ^ 0) ^ (q - 1)) :=
        mul_pos hv ((mul_pos (pow_pos (ht_pos 0) q)
          (pow_pos (mul_pos hκ_pos (pow_pos (hr_pos 0) 0)) (q - 1))).trans_le (le_max_right _ _))
      have hfn_zero : (fun ω : PointConfig (EuclideanSpace ℝ (Fin 0)) ↦
          rggSubgraphCount G (r 0) (ω.window W).toMeasure) = 0 := by
        ext ω; rw [rggSubgraphCount_apply, hinj_empty, Measure.restrict_empty,
          integral_zero_measure, Pi.zero_apply]
      rw [hfn_zero, variance_zero] at hvar0
      exact absurd (hlhs_pos.trans_le hvar0) (lt_irrefl 0)
  let X := EuclideanSpace ℝ (Fin d)
  have : Nontrivial X :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, fun h ↦ by
      rw [PiLp.single_eq_zero_iff] at h; exact one_ne_zero h⟩⟩
  have : NullSingletonClass (volume : Measure X) := inferInstance
  have hWm : MeasurableSet W := hcomp.measurableSet
  have hWb : IsBounded W := hcomp.isBounded
  let N : PointConfig X → Measure X := fun ω ↦ (ω.window W).toMeasure
  let P : ℕ → Measure (PointConfig X) := fun n ↦ poissonConfigMeasure (t n).toNNReal volume
  let Λ : ℕ → Measure X := fun n ↦ ((t n).toNNReal • (volume : Measure X)).restrict W
  let F_fin : ℕ → Measure X → ℝ := fun n ↦ rggSubgraphNormalizedFinite (Λ n).poissonLaw G (r n)
  have hΛ_fin : ∀ n, IsFiniteMeasure (Λ n) := fun n ↦ ⟨by
    dsimp only [Λ]; rw [Measure.restrict_apply_univ, smul_apply, ENNReal.smul_def]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hcomp.measure_lt_top⟩
  have hκ_pos : 0 < (volume (Metric.closedBall (0 : X) 1)).toReal :=
    ENNReal.toReal_pos ((Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hSob : ∀ n, InPoissonSobolev (Λ n) (F_fin n) := fun n ↦ by
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    exact inPoissonSobolev_rggSubgraphNormalizedFinite (Λ n) (Λ n).poissonLaw G (r n)
  have hmean : ∀ n, ∫ μ, F_fin n μ ∂(Λ n).poissonLaw = 0 := fun n ↦ by
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    exact integral_rggSubgraphNormalizedFinite_eq_zero
      (inPoissonSobolev_rggSubgraphCountFinite (Λ n) G (r n)).integrable
  have hvar_fin : ∀ n, Var[F_fin n; (Λ n).poissonLaw] = 1 := fun n ↦ by
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    have htr_var := (rggSubgraphNormalized_window_eq_comp_finite (t n) (volume : Measure X)
      hWm hWb G (r n)).2.1
    have hvarn := hvar n
    have hpos_lhs : 0 < v * max ((t n) ^ (q - 1) *
        ((volume (Metric.closedBall (0 : X) 1)).toReal * (r n) ^ d) ^ (2 * q - 2))
        ((t n) ^ q * ((volume (Metric.closedBall (0 : X) 1)).toReal * (r n) ^ d) ^ (q - 1)) :=
      mul_pos hv ((mul_pos (pow_pos (ht_pos n) q)
        (pow_pos (mul_pos hκ_pos (pow_pos (hr_pos n) d)) (q - 1))).trans_le (le_max_right _ _))
    exact variance_rggSubgraphNormalizedFinite_eq_one
      (inPoissonSobolev_rggSubgraphCountFinite (Λ n) G (r n)).memLp
      (htr_var ▸ hpos_lhs.trans_le hvarn)
  have hper : ∀ n : ℕ, ∃ K : Measure X → ℝ,
      HasPoissonSkorokhodDiv (Λ n) (fun p ↦ addOneDiff (F_fin n) p.1 p.2 *
          |addOneDiff (poissonPseudoInvOU (Λ n) (F_fin n)) p.1 p.2|) K ∧
      MemLp (fun μ ↦ 1 - poissonSteinWeight (Λ n) (F_fin n) μ) 2 (Λ n).poissonLaw ∧
      Real.sqrt (∫ μ, (1 - poissonSteinWeight (Λ n) (F_fin n) μ) ^ 2 ∂(Λ n).poissonLaw) ≤
        2 * Real.sqrt (poissonSecondOrderA1 (Λ n) (F_fin n)) +
          Real.sqrt (poissonSecondOrderA2 (Λ n) (F_fin n)) ∧
      Real.sqrt (∫ μ, K μ ^ 2 ∂(Λ n).poissonLaw) ≤
        Real.sqrt (poissonSecondOrderA3 (Λ n) (F_fin n)) +
          Real.sqrt (poissonSecondOrderA4 (Λ n) (F_fin n) +
            poissonSecondOrderA5 (Λ n) (F_fin n)) := fun n ↦ by
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ :=
      poissonSecondOrderENN_rggSubgraphNormalizedFinite_ne_top (Λ n) (Λ n).poissonLaw G (r n)
    obtain ⟨K, hdiv, hW2, h1, h2, _⟩ := exists_poissonSecondOrder_rate_bounds (Λ n) (F_fin n)
      (hSob n) (hmean n) (hvar_fin n) hA1 hA2 hA3 hA4 hA5
    exact ⟨K, hdiv, hW2, h1, h2⟩
  choose K hdiv hW2 h1 h2 using hper
  let A : ℕ → ℝ := fun n ↦
    Real.sqrt (∫ μ, (1 - poissonSteinWeight (Λ n) (F_fin n) μ) ^ 2 ∂(Λ n).poissonLaw) +
      3 * Real.sqrt (∫ μ, K n μ ^ 2 ∂(Λ n).poissonLaw)
  refine ⟨A, 3, by norm_num, fun n ↦ by dsimp only [A]; positivity, ?_, ?_, ?_⟩
  · intro n z
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    have hLaw := hasLaw_window_toMeasure_poissonConfigMeasure (t n) (volume : Measure X) hWm
    have hcomp_eq : ∀ ω, rggSubgraphNormalized (P n) N G (r n) ω = F_fin n (N ω) :=
      (rggSubgraphNormalized_window_eq_comp_finite (t n) (volume : Measure X) hWm hWb G (r n)).1
    have hset : {ω : PointConfig X | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} =
        N ⁻¹' {μ : Measure X | F_fin n μ ≤ z} := by
      ext ω; change rggSubgraphNormalized (P n) N G (r n) ω ≤ z ↔ F_fin n (N ω) ≤ z; rw [hcomp_eq ω]
    have hm : MeasurableSet {μ : Measure X | F_fin n μ ≤ z} :=
      (hSob n).measurable measurableSet_Iic
    have hprob_eq : (P n).real {ω | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} =
        ((Λ n).poissonLaw).real {μ | F_fin n μ ≤ z} := by
      rw [hset, measureReal_def, measureReal_def, ← hLaw.map_eq,
        Measure.map_apply_of_aemeasurable hLaw.aemeasurable hm]
    have hL1_W := integral_abs_le_sqrt_integral_sq (hW2 n)
    have hL1_K :=
      integral_abs_le_sqrt_integral_sq ((hasPoissonSkorokhodDiv_iff.mp (hdiv n)).2.2.2.1)
    change |(P n).real {ω | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} -
        cdf (gaussianReal 0 1) z| ≤ A n
    rw [hprob_eq]
    calc |((Λ n).poissonLaw).real {μ | F_fin n μ ≤ z} - cdf (gaussianReal 0 1) z|
        ≤ (∫ μ, |1 - poissonSteinWeight (Λ n) (F_fin n) μ| ∂(Λ n).poissonLaw) +
            2 * ∫ μ, |K n μ| ∂(Λ n).poissonLaw := theorem_2_4 (hSob n) (hmean n) (hdiv n) z
      _ ≤ Real.sqrt (∫ μ, (1 - poissonSteinWeight (Λ n) (F_fin n) μ) ^ 2 ∂(Λ n).poissonLaw) +
            2 * Real.sqrt (∫ μ, K n μ ^ 2 ∂(Λ n).poissonLaw) :=
          add_le_add hL1_W (mul_le_mul_of_nonneg_left hL1_K (by norm_num))
      _ ≤ A n := by dsimp only [A]; linarith [Real.sqrt_nonneg (∫ μ, K n μ ^ 2 ∂(Λ n).poissonLaw)]
  · intro n; exact add_le_add (h1 n) (mul_le_mul_of_nonneg_left (h2 n) (by norm_num))
  · intro n z hz
    have : IsFiniteMeasure (Λ n) := hΛ_fin n
    have hLaw := hasLaw_window_toMeasure_poissonConfigMeasure (t n) (volume : Measure X) hWm
    have hcomp_eq : ∀ ω, rggSubgraphNormalized (P n) N G (r n) ω = F_fin n (N ω) :=
      (rggSubgraphNormalized_window_eq_comp_finite (t n) (volume : Measure X) hWm hWb G (r n)).1
    have hset_le : {ω : PointConfig X | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} =
        N ⁻¹' {μ : Measure X | F_fin n μ ≤ z} := by
      ext ω; change rggSubgraphNormalized (P n) N G (r n) ω ≤ z ↔ F_fin n (N ω) ≤ z; rw [hcomp_eq ω]
    have hm_le : MeasurableSet {μ : Measure X | F_fin n μ ≤ z} :=
      (hSob n).measurable measurableSet_Iic
    have hprob_eq : (P n).real {ω | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} =
        ((Λ n).poissonLaw).real {μ | F_fin n μ ≤ z} := by
      rw [hset_le, measureReal_def, measureReal_def, ← hLaw.map_eq,
        Measure.map_apply_of_aemeasurable hLaw.aemeasurable hm_le]
    have hset_abs : {ω : PointConfig X | z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω|} =
        N ⁻¹' {μ : Measure X | |z| / 2 ≤ |F_fin n μ|} := by
      ext ω; change z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω| ↔ |z| / 2 ≤ |F_fin n (N ω)|
      rw [hcomp_eq ω, abs_of_pos hz]
    have hm_abs : MeasurableSet {μ : Measure X | |z| / 2 ≤ |F_fin n μ|} :=
      (continuous_abs.measurable.comp (hSob n).measurable) measurableSet_Ici
    have htail_eq : ((Λ n).poissonLaw).real {μ | |z| / 2 ≤ |F_fin n μ|} =
        (P n).real {ω | z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω|} := by
      rw [hset_abs, measureReal_def, measureReal_def, ← hLaw.map_eq,
        Measure.map_apply_of_aemeasurable hLaw.aemeasurable hm_abs]
    let rate_n : ℝ := rggRateConst d v (t n) (r n) q (volume W).toReal
    have hrate_nn : 0 ≤ rate_n := rggRateConst_nonneg d v (t n) (r n) q (volume W).toReal
    have hST_n : (P n).real {ω | z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω|} ≤
        2 * Real.exp (-(1 / 4) * min ((z / 2) ^ 2 / (2 : ℝ) ^ q)
          ((rate_n * (z / 2)) ^ ((1 : ℝ) / (q : ℝ)))) := by
      rcases lt_or_ge q 2 with hq1 | hq2
      · obtain rfl : q = 1 := by omega
        obtain ⟨x₀, hx₀⟩ := hint
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
        have hW_pos_m : 0 < (volume : Measure X) W :=
          (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hε_pos)).trans_le
            (measure_mono (hball.trans interior_subset))
        have hvolW_pos : 0 < (volume W).toReal :=
          ENNReal.toReal_pos hW_pos_m.ne' hcomp.measure_lt_top.ne
        let lam : ℝ≥0 := (t n * (volume W).toReal).toNNReal
        have hlam_eq : (lam : ℝ) = t n * (volume W).toReal :=
          Real.coe_toNNReal _ (mul_pos (ht_pos n) hvolW_pos).le
        have hlam_pos : 0 < (lam : ℝ) := hlam_eq ▸ mul_pos (ht_pos n) hvolW_pos
        have hlaw_cnt := hasLaw_window_count (t n) (ht_pos n) hWm hcomp.measure_lt_top
        let N_W : PointConfig X → ℕ := fun ω ↦ ⌊((ω.window W).toMeasure W).toNNReal⌋₊
        have hcnt_eq : (fun ω : PointConfig X ↦ rggSubgraphCount G (r n) (N ω)) =
            fun ω ↦ (N_W ω : ℝ) := by
          ext ω; exact rggSubgraphCount_q_one_eq_natFloor hWm hWb G (r n) ω
        have hmean_n : ∫ ω, rggSubgraphCount G (r n) (N ω) ∂P n = (lam : ℝ) := by
          rw [hcnt_eq]
          change ∫ ω, ((fun k : ℕ ↦ (k : ℝ)) (N_W ω)) ∂P n = (lam : ℝ)
          rw [← integral_map hlaw_cnt.aemeasurable
              Measurable.of_discrete.aestronglyMeasurable, hlaw_cnt.map_eq]
          exact (poisson_count_mean_and_var lam).2.1
        have hvar_n : Var[fun ω ↦ rggSubgraphCount G (r n) (N ω); P n] = (lam : ℝ) := by
          rw [hcnt_eq]
          have hv_map := variance_map (X := fun k : ℕ ↦ (k : ℝ)) (μ := P n)
            Measurable.of_discrete.aemeasurable hlaw_cnt.aemeasurable
          rw [hlaw_cnt.map_eq, (poisson_count_mean_and_var lam).2.2] at hv_map
          exact hv_map.symm
        have hv_le_vol : v ≤ (volume W).toReal := by
          have hvn : v * max ((t n) ^ (1 - 1) * ((volume (Metric.closedBall (0 : X) 1)).toReal *
              (r n) ^ d) ^ (2 * 1 - 2)) ((t n) ^ 1 * ((volume (Metric.closedBall (0 : X)
              1)).toReal * (r n) ^ d) ^ (1 - 1)) ≤
              Var[fun ω ↦ rggSubgraphCount G (r n) (N ω); P n] := hvar n
          rw [hvar_n, hlam_eq] at hvn
          simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hvn
          have h1 : v * t n ≤ v * max 1 (t n) := mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le
          exact (mul_le_mul_iff_left₀ (ht_pos n)).mp (by linarith)
        have hrate_le : rate_n ≤ Real.sqrt (lam : ℝ) := by
          have hrate_eq : rate_n = Real.sqrt (v * t n) / ((volume W).toReal / v) := by
            dsimp only [rate_n]
            rw [rggRateConst_q_one, max_eq_right ((one_le_div hv).mpr hv_le_vol)]
          refine Real.le_sqrt_of_sq_le ?_
          rw [hrate_eq, div_pow, Real.sq_sqrt (mul_pos hv (ht_pos n)).le, hlam_eq]
          have hcube : v ^ 3 ≤ (volume W).toReal ^ 3 := pow_le_pow_left₀ hv.le hv_le_vol 3
          have heq : (v * t n) / ((volume W).toReal / v) ^ 2 =
              v ^ 3 * t n / (volume W).toReal ^ 2 := by field_simp [hv.ne', hvolW_pos.ne']
          rw [heq, div_le_iff₀ (pow_pos hvolW_pos 2)]
          calc v ^ 3 * t n ≤ (volume W).toReal ^ 3 * t n :=
                mul_le_mul_of_nonneg_right hcube (ht_pos n).le
            _ = t n * (volume W).toReal * (volume W).toReal ^ 2 := by ring
        have hFn_eq : ∀ ω, rggSubgraphNormalized (P n) N G (r n) ω =
            ((N_W ω : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ) := fun ω ↦ by
          rw [rggSubgraphNormalized_apply, hmean_n, hvar_n, congrFun hcnt_eq ω]
        have hpre : {ω : PointConfig X | z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω|} =
            N_W ⁻¹' {k : ℕ | z / 2 ≤ |((k : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)|} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hFn_eq ω]
        have hpush : (P n).real {ω | z / 2 ≤ |rggSubgraphNormalized (P n) N G (r n) ω|} =
            (poissonMeasure lam).real
              {k : ℕ | z / 2 ≤ |((k : ℝ) - (lam : ℝ)) / Real.sqrt (lam : ℝ)|} := by
          rw [hpre, measureReal_def, measureReal_def, ← hlaw_cnt.map_eq,
            Measure.map_apply_of_aemeasurable hlaw_cnt.aemeasurable .of_discrete]
        rw [hpush]
        simpa [Nat.cast_one, div_one, pow_one, Real.rpow_one] using
          poisson_normalized_tail_bound hlam_pos hrate_nn hrate_le (by positivity : 0 ≤ z / 2)
      · exact schulteThaleRggConcentrationHypothesis_iff.mp hST d q W G t r v hq2 hconv hcomp
          hint hconn ht_pos ht_top hr_pos hv hvar n (z / 2) (by positivity)
    have hmin1 : (z / 2) ^ 2 / (2 : ℝ) ^ q = z ^ 2 / (2 : ℝ) ^ (q + 2) := by
      rw [pow_add (2 : ℝ) q 2, div_pow, div_div, mul_comm ((2 : ℝ) ^ 2) ((2 : ℝ) ^ q)]
    have hmin2 : (rate_n * (z / 2)) ^ ((1 : ℝ) / (q : ℝ)) =
        (z ^ (1 / (q : ℝ)) / (2 : ℝ) ^ (1 / (q : ℝ))) * rate_n ^ (1 / (q : ℝ)) := by
      rw [Real.mul_rpow hrate_nn (by positivity),
        Real.div_rpow hz.le (by positivity) ((1 : ℝ) / (q : ℝ)), mul_comm]
    rw [hmin1, hmin2] at hST_n
    let m : ℝ := min (z ^ 2 / (2 : ℝ) ^ (q + 2))
      ((z ^ (1 / (q : ℝ)) / (2 : ℝ) ^ (1 / (q : ℝ))) * rate_n ^ (1 / (q : ℝ)))
    have htail_fin : ((Λ n).poissonLaw).real {μ | |z| / 2 ≤ |F_fin n μ|} ≤
        2 * Real.exp (-(1 / 4) * m) :=
      htail_eq.trans_le hST_n
    have hrem := remark_2_6_tail_transfer (hSob n) (hmean n) (hW2 n) (hdiv n) z htail_fin
    have hsqrt_B : Real.sqrt (2 * Real.exp (-(1 / 4) * m)) =
        Real.sqrt 2 * Real.exp (-(1 / 8) * m) := by
      rw [Real.sqrt_mul zero_le_two, ← Real.exp_half (-(1 / 4) * m),
        show (-(1 / 4) * m) / 2 = -(1 / 8) * m by ring]
    rw [hsqrt_B] at hrem
    let E : ℝ := Real.sqrt 2 * Real.exp (-(1 / 8) * m)
    let W_err : ℝ := Real.sqrt (∫ μ, (1 - poissonSteinWeight (Λ n) (F_fin n) μ) ^ 2
      ∂(Λ n).poissonLaw)
    let K_err : ℝ := Real.sqrt (∫ μ, K n μ ^ 2 ∂(Λ n).poissonLaw)
    have h1_le : 2 * Real.exp (-z ^ 2 / 4) + E ≤ E + 3 * Real.exp (-z ^ 2 / 4) := by
      linarith [Real.exp_pos (-z ^ 2 / 4)]
    have h2_le : Real.exp (-z ^ 2 / 4) + E ≤ E + 3 * Real.exp (-z ^ 2 / 4) := by
      linarith [Real.exp_pos (-z ^ 2 / 4)]
    have hcomb : (2 * Real.exp (-z ^ 2 / 4) + E) * W_err +
          (3 * Real.exp (-z ^ 2 / 4) + 3 * E) * K_err ≤
        (E + 3 * Real.exp (-z ^ 2 / 4)) * A n := by
      calc (2 * Real.exp (-z ^ 2 / 4) + E) * W_err +
            (3 * Real.exp (-z ^ 2 / 4) + 3 * E) * K_err
          = (2 * Real.exp (-z ^ 2 / 4) + E) * W_err +
              (Real.exp (-z ^ 2 / 4) + E) * (3 * K_err) := by ring
        _ ≤ (E + 3 * Real.exp (-z ^ 2 / 4)) * W_err +
              (E + 3 * Real.exp (-z ^ 2 / 4)) * (3 * K_err) :=
            add_le_add (mul_le_mul_of_nonneg_right h1_le (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_right h2_le (by positivity))
        _ = (E + 3 * Real.exp (-z ^ 2 / 4)) * A n := by dsimp only [A, W_err, K_err]; ring
    change |(P n).real {ω | rggSubgraphNormalized (P n) N G (r n) ω ≤ z} -
        cdf (gaussianReal 0 1) z| ≤
      (E + 3 * Real.exp (-z ^ 2 / 4)) * A n
    rw [hprob_eq]
    exact hrem.trans hcomb

/-- **Non-Vacuity Witness for Theorem 5.3 (`main.tex:920-931`)**:
instantiates `theorem_5_3 hST` on the Section 5.2 witness (`d = 1`, `q = 2`,
`W = Metric.closedBall 0 (1 / 2)`, `G = K_2`, `t_n = n + 2`, `r_n = 1`, `v = 1`) and records
positivity of the concentration rate `rggRateConst 1 1 ((n : ℝ) + 2) 1 2 (volume W).toReal > 0`
for every `n : ℕ`. -/
theorem exists_theorem_5_3_witness (hST : SchulteThaleRggConcentrationHypothesis) :
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let G : SimpleGraph (Fin 2) := ⊤
    let t : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    let r : ℕ → ℝ := fun _ ↦ 1
    (∀ n, 0 < rggRateConst 1 1 (t n) (r n) 2 (volume W).toReal) ∧
      ∃ A : ℕ → ℝ, ∃ c : ℝ,
        0 < c ∧
        (∀ n, 0 ≤ A n) ∧
        (∀ n z,
          let P_n := poissonConfigMeasure (t n).toNNReal volume
          let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
          |P_n.real {ω | F_n ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ A n) ∧
        (∀ n,
          let Λ_n := ((t n).toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 1)))).restrict W
          let F_fin := rggSubgraphNormalizedFinite Λ_n.poissonLaw G (r n)
          A n ≤ 2 * Real.sqrt (poissonSecondOrderA1 Λ_n F_fin) +
              Real.sqrt (poissonSecondOrderA2 Λ_n F_fin) +
            3 * (Real.sqrt (poissonSecondOrderA3 Λ_n F_fin) +
              Real.sqrt (poissonSecondOrderA4 Λ_n F_fin + poissonSecondOrderA5 Λ_n F_fin))) ∧
        (∀ (n : ℕ) (z : ℝ), 0 < z →
          let P_n := poissonConfigMeasure (t n).toNNReal volume
          let F_n := rggSubgraphNormalized P_n (fun ω ↦ (ω.window W).toMeasure) G (r n)
          let volW := (volume W).toReal
          let rate_n := rggRateConst 1 1 (t n) (r n) 2 volW
          |P_n.real {ω | F_n ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
            (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / (2 : ℝ) ^ (2 + 2))
                ((z ^ (1 / (2 : ℝ)) / (2 : ℝ) ^ (1 / (2 : ℝ))) * rate_n ^ (1 / (2 : ℝ)))) +
              c * Real.exp (-z ^ 2 / 4)) * A n) := by
  intro W G t r
  refine ⟨fun n ↦ rggRateConst_pos 1 zero_lt_one (by dsimp only [t]; positivity) zero_lt_one
      (by norm_num) _,
    theorem_5_3 hST (d := 1) (q := 2) (W := W) (G := G) (t := t) (r := r) (v := 1)
      (convex_closedBall 0 (1 / 2)) (isCompact_closedBall 0 (1 / 2))
      ⟨0, by rw [show W = Metric.closedBall (0 : R1) (1 / 2) from rfl,
        interior_closedBall (0 : R1) (by norm_num)]; simp⟩
      connected_top_fin_two
      (fun n ↦ by dsimp only [t]; positivity)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      (fun _ ↦ zero_lt_one) zero_lt_one section_5_2_k2_variance_ge⟩

/-! ### Section 5.4: Erdős–Rényi Subgraph Counts (Counterexample & Repaired Theorem 5.7) -/

private lemma one_sub_cdf_le_four_div_pow_four {z : ℝ} (hz : 0 < z) :
    1 - cdf (gaussianReal 0 1) z ≤ 4 / z ^ 4 := by
  rw [(gaussianQ_eq_one_sub_cdf z).symm]
  have hcher := gaussianQ_le_half_mul_exp_neg_sq_div_two hz.le
  have hexp_ge : z ^ 4 / 8 ≤ Real.exp (z ^ 2 / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    nlinarith [sq_nonneg z]
  have hexp_le : (1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2) ≤ 4 / z ^ 4 := by
    rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg,
      show (1 / 2 : ℝ) * (Real.exp (z ^ 2 / 2))⁻¹ = 1 / (2 * Real.exp (z ^ 2 / 2)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hcher.trans hexp_le

private lemma fin_two_graph_bot_or_top (G : SimpleGraph (Fin 2)) :
    G = ⊥ ∨ G = ⊤ := by
  by_cases h : G.Adj 0 1
  · right
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  · left
    ext a b
    fin_cases a <;> fin_cases b
    · simp
    · simp [h]
    · simp only [SimpleGraph.bot_adj, iff_false]
      exact fun h10 ↦ h h10.symm
    · simp

private lemma copyCountReal_top_fin_two_self :
    copyCountReal (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 := by
  classical
  rw [copyCountReal_apply]
  suffices (⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 2)) = 1 by
    exact_mod_cast this
  rw [SimpleGraph.copyCount]
  convert Finset.card_singleton (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph)
  ext G'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨SimpleGraph.Subgraph.topIso.symm⟩⟩
  have hverts : G'.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hlt : Fintype.card G'.verts < Fintype.card (Fin 2) :=
      Fintype.card_lt_of_injective_of_notMem (Subtype.val : G'.verts → Fin 2)
        Subtype.val_injective (by simpa using hx)
    have heq := Fintype.card_congr e.toEquiv
    omega
  ext u v
  · simp [hverts]
  · simp only [SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj]
    refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
    have hu : u ∈ G'.verts := hverts ▸ Set.mem_univ u
    have hv : v ∈ G'.verts := hverts ▸ Set.mem_univ v
    have hne : (⟨u, hu⟩ : G'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
      e.symm.injective.ne hne
    simpa [SimpleGraph.Subgraph.coe_adj] using e.symm.map_adj_iff.mp hadj

/-- **Sparse-Boundary Counterexample to Unrepaired Theorem 5.7 (`main.tex:1037-1048`, under
standard Lean axioms)**:
without the lower bound `c₀ ≤ (1 - p) * Ψ` keeping `G(V, p)` away from the degenerate sparse
boundary `(1 - p) * Ψ → 0`, no constant `C > 0` depending only on `(G₀, k)` satisfies the bound of
Theorem 5.7 across `0 < p < 1` (shown at `G₀ = K_2`, `k = 4`, `V = Fin 2` as `p → 0⁺`). -/
theorem not_theorem_5_7_without_psi_lower_bound :
    ¬ ∃ C > 0, ∀ (V : Type) [Fintype V],
      Fintype.card (Fin 2) ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ (z : ℝ),
        |(G(V, p)).real {G | copyCountNormalized V p (⊤ : SimpleGraph (Fin 2)) G ≤ z} -
            cdf (gaussianReal 0 1) z| ≤
          (C / (1 + |z|) ^ 4) /
            Real.sqrt ((1 - (p : ℝ)) *
              subgraphScalingPsi (Fintype.card V) (p : ℝ) (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max 512 ((64 * C + 1) ^ 2))
  have hN_ge : (512 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_C : (64 * C + 1) ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let pv : ℝ := (N : ℝ)⁻¹
  have hp0 : 0 < pv := by dsimp only [pv]; positivity
  have hp1 : pv < 1 := by
    dsimp only [pv]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hp_le : pv ≤ 1 / 512 := by
    dsimp only [pv]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN_ge.le
  let p : unitInterval := ⟨pv, hp0.le, hp1.le⟩
  have hp_coe : (p : ℝ) = pv := rfl
  obtain ⟨hmean, hvar, hpsi, _⟩ := copyCountNormalized_top_fin_two_moments (p := p) hp0 hp1
  let σ : ℝ := Real.sqrt (pv * (1 - pv))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  let z : ℝ := (1 - pv) / (2 * σ)
  have hz_pos : 0 < z := div_pos (sub_pos.mpr hp1) (mul_pos two_pos hσ_pos)
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj := SimpleGraph.ext_iff.mp h
    have h01 := congrFun (congrFun hadj 0) 1
    simp at h01
  have hset : {G : SimpleGraph (Fin 2) |
      copyCountNormalized (Fin 2) p (⊤ : SimpleGraph (Fin 2)) G ≤ z} = {⊥} := by
    ext G
    rcases fin_two_graph_bot_or_top G with rfl | rfl
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true, copyCountNormalized_apply,
        hmean, hvar, hp_coe]
      have h0 : copyCountReal (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) = 0 := by
        simp [copyCountReal_apply, copyCount_eq_zero.mpr (free_bot hne)]
      rw [h0]
      exact (div_neg_of_neg_of_pos (by linarith) hσ_pos).le.trans hz_pos.le
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hne, iff_false, not_le,
        copyCountNormalized_apply, hmean, hvar, hp_coe, copyCountReal_top_fin_two_self]
      change (1 - pv) / (2 * σ) < (1 - pv) / σ
      exact div_lt_div_of_pos_left (sub_pos.mpr hp1) hσ_pos (by linarith)
  have hprob_bot : (G(Fin 2, p)).real {⊥} = 1 - pv := by
    have hcard2 : (Nat.card (Fin 2)).choose 2 = 1 := by simp
    rw [measureReal_def, binomialRandom_singleton, hcard2]
    simp [p]
  have hz4 : z ^ 4 = (1 - pv) ^ 2 / (16 * pv ^ 2) := by
    have hσ2 : σ ^ 2 = pv * (1 - pv) := Real.sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le
    have hσ4 : σ ^ 4 = pv ^ 2 * (1 - pv) ^ 2 := by
      calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
        _ = pv ^ 2 * (1 - pv) ^ 2 := by rw [hσ2]; ring
    dsimp only [z]
    rw [div_pow, mul_pow, hσ4]
    field_simp [(sub_pos.mpr hp1).ne', hp0.ne']
    ring
  have htail_le : 1 - cdf (gaussianReal 0 1) z ≤ pv / 2 := by
    have h4 := one_sub_cdf_le_four_div_pow_four hz_pos
    rw [hz4] at h4
    have hsimp : 4 / ((1 - pv) ^ 2 / (16 * pv ^ 2)) = 64 * pv ^ 2 / (1 - pv) ^ 2 := by
      field_simp [(sub_pos.mpr hp1).ne']
      ring
    rw [hsimp] at h4
    have h1mpv : 1 / 2 ≤ 1 - pv := by linarith
    have hsq : 1 / 4 ≤ (1 - pv) ^ 2 := by nlinarith
    have hbound_pv : 64 * pv ^ 2 / (1 - pv) ^ 2 ≤ 256 * pv ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpv2 : 256 * pv ^ 2 ≤ pv / 2 := by nlinarith [hp0]
    exact h4.trans (hbound_pv.trans hpv2)
  have hlhs_ge : pv / 2 ≤
      |(G(Fin 2, p)).real {G | copyCountNormalized (Fin 2) p (⊤ : SimpleGraph (Fin 2)) G ≤ z} -
        cdf (gaussianReal 0 1) z| := by
    rw [hset, hprob_bot, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hle := hbound (Fin 2) le_rfl p hp0 hp1 z
  rw [Fintype.card_fin, hpsi, hp_coe] at hle
  have hsqrt_psi : Real.sqrt ((1 - pv) * (4 * pv)) = 2 * σ := by
    rw [show (1 - pv) * (4 * pv) = 2 ^ 2 * (pv * (1 - pv)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  rw [hsqrt_psi] at hle
  have h1z : z ^ 4 ≤ (1 + |z|) ^ 4 :=
    pow_le_pow_left₀ hz_pos.le (by rw [abs_of_pos hz_pos]; linarith) 4
  have hrhs_le : (C / (1 + |z|) ^ 4) / (2 * σ) ≤ 32 * C * pv * Real.sqrt pv := by
    have hc1 : C / (1 + |z|) ^ 4 ≤ C / z ^ 4 :=
      div_le_div_of_nonneg_left hC_pos.le (by positivity) h1z
    have hc2 : (C / z ^ 4) / (2 * σ) = 8 * C * pv ^ 2 / ((1 - pv) ^ 2 * σ) := by
      rw [hz4]
      field_simp [(sub_pos.mpr hp1).ne', hσ_pos.ne']
      ring
    have hden_ge : (1 / 4) * Real.sqrt pv ≤ (1 - pv) ^ 2 * σ := by
      have h1 : 3 / 4 ≤ 1 - pv := by linarith
      have hσ_ge : (1 / 2) * Real.sqrt pv ≤ σ := by
        dsimp only [σ]
        rw [Real.sqrt_mul hp0.le]
        have hsqrt1 : 1 / 2 ≤ Real.sqrt (1 - pv) := Real.le_sqrt_of_sq_le (by linarith)
        nlinarith [Real.sqrt_pos.mpr hp0]
      have hsq : 1 / 2 ≤ (1 - pv) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_pos.mpr hp0, hσ_pos]
    calc (C / (1 + |z|) ^ 4) / (2 * σ)
        ≤ (C / z ^ 4) / (2 * σ) := div_le_div_of_nonneg_right hc1 (by positivity)
      _ = 8 * C * pv ^ 2 / ((1 - pv) ^ 2 * σ) := hc2
      _ ≤ 8 * C * pv ^ 2 / ((1 / 4) * Real.sqrt pv) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 32 * C * pv * Real.sqrt pv := by
          have hsq_pv : Real.sqrt pv * Real.sqrt pv = pv := Real.mul_self_sqrt hp0.le
          rw [div_eq_iff (by positivity)]
          calc 8 * C * pv ^ 2
              = 8 * C * pv * (Real.sqrt pv * Real.sqrt pv) := by rw [hsq_pv]; ring
            _ = 32 * C * pv * Real.sqrt pv * (1 / 4 * Real.sqrt pv) := by ring
  have hpv_ineq : pv / 2 ≤ 32 * C * pv * Real.sqrt pv := hlhs_ge.trans (hle.trans hrhs_le)
  have hsqrt_ge : 1 ≤ 64 * C * Real.sqrt pv := by
    have : 1 / 2 ≤ 32 * C * Real.sqrt pv := by nlinarith [hp0]
    linarith
  have hsqrt_lt : 64 * C * Real.sqrt pv < 1 := by
    have hsqrt_pv : Real.sqrt pv = (Real.sqrt N)⁻¹ := by
      dsimp only [pv]; rw [Real.sqrt_inv]
    rw [hsqrt_pv, show 64 * C * (Real.sqrt N)⁻¹ = 64 * C / Real.sqrt N by ring,
      div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    have : 64 * C + 1 < Real.sqrt N := Real.lt_sqrt_of_sq_lt hN_C
    linarith
  linarith

/-- **Theorem 5.7 (`\label{Theorem:NU_ER}`, `main.tex:1037-1048`, Repaired Non-Uniform Berry–Esseen
Bound for Subgraph Counts in `G(V, p)`)**:
for every finite pattern graph `G₀ : SimpleGraph W` with at least one edge (`G₀ ≠ ⊥`), every moment
order `k : ℕ`, and every threshold `c₀ > 0`, there exists `C > 0` depending only on `(G₀, k, c₀)`
such that for all finite vertex types `V` with `Fintype.card W ≤ Fintype.card V`, all `p ∈ (0, 1)`
satisfying `c₀ ≤ (1 - p) * subgraphScalingPsi (Fintype.card V) p G₀`, and all `z : ℝ`,
`|(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - Φ(z)| ≤
  (C / (1 + |z|) ^ k) / √((1 - p) * subgraphScalingPsi (Fintype.card V) p G₀)`. -/
theorem theorem_5_7 {W : Type v} [Fintype W] {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥)
    (k : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
        c₀ ≤ (1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀ → ∀ (z : ℝ),
        |(G(V, p)).real {G | copyCountNormalized V p G₀ G ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (C / (1 + |z|) ^ k) /
            Real.sqrt ((1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card V) (p : ℝ) G₀) :=
  exists_nonuniform_copyCountNormalized_le.{u, v} hG₀ k hc₀

/-- **Non-Vacuity Witness for Repaired Theorem 5.7**:
at `G₀ = K_2 = (⊤ : SimpleGraph (Fin 2))` (`G₀ ≠ ⊥`), `V = Fin 4`, and `p = 1 / 2`, all hypotheses
of `theorem_5_7` hold simultaneously with `(1 - p) * Ψ = 4 ≥ 1`. -/
theorem exists_theorem_5_7_witness :
    ∃ (G₀ : SimpleGraph (Fin 2)) (p : unitInterval),
      G₀ ≠ ⊥ ∧ Fintype.card (Fin 2) ≤ Fintype.card (Fin 4) ∧
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      1 ≤ (1 - (p : ℝ)) * subgraphScalingPsi (Fintype.card (Fin 4)) (p : ℝ) G₀ := by
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have hadj := SimpleGraph.ext_iff.mp h
    have h01 := congrFun (congrFun hadj 0) 1
    simp at h01
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⊤, p, hne, by decide, by norm_num [p], by norm_num [p], ?_⟩
  rw [Fintype.card_fin, subgraphScalingPsi_top_fin_two 4 (p : ℝ)]
  norm_num [p]

end Papers.arxiv_2409_09439

end
