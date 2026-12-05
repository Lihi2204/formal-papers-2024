module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.MeanField
public import Papers.arxiv_2407_17373.Mollifier

/-!
# Positive-Mass Propagation and Initial-Mass Compactness for Min-Max CBO

Formalizes the expectation evolution of the smooth tensor-product mollifier
$\phi_r^{\bar y}(\bar X_t, \bar Y_t)$ along the mean-field McKean--Vlasov CBO dynamics via the
finite separable product $C^2$ Itô formula, proves the repaired exponential positive-mass
propagation lower bound (Proposition 3.3) for the joint and marginal $\ell^\infty$-balls, and
establishes continuity and compactness-based uniform positivity of the initial mollifier
expectation over $\bar y \in \overline B_{\bar c_2}(0)$, all under standard Lean axioms.

## Main declarations

- **Mollifier Itô expectation identity and continuity**:
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.mollifier_expectation_sub_eq`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.continuous_mollifier_expectation`
- **Repaired Proposition 3.3 positive-mass propagation and measure bounds**:
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.mollifier_expectation_ge_exp`
  - `Papers.«arxiv-2407.17373».integral_mollifier_le_prob_prod`
  - `Papers.«arxiv-2407.17373».integral_mollifier_le_map_X_linfClosedBall`
  - `Papers.«arxiv-2407.17373».integral_mollifier_le_map_Y_linfClosedBall`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.prob_prod_linfOpenBall_ge`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.prob_X_linfClosedBall_ge`
  - `Papers.«arxiv-2407.17373».IsMeanFieldCBO.prob_Y_linfClosedBall_ge`
- **Compactness and uniform initial-mass positivity**:
  - `Papers.«arxiv-2407.17373».continuous_integral_mollifier_center`
  - `Papers.«arxiv-2407.17373».exists_pos_le_integral_mollifier_of_pos`

## Source correspondence

- `propositive` and Appendix (`CBO_for_MinMax_Problems.tex`, Proposition 3.3, lines 704--709 and
  1050--1154): `IsMeanFieldCBO.mollifier_expectation_sub_eq`,
  `IsMeanFieldCBO.continuous_mollifier_expectation`,
  `IsMeanFieldCBO.mollifier_expectation_ge_exp`,
  `integral_mollifier_le_prob_prod`, `integral_mollifier_le_map_X_linfClosedBall`,
  `integral_mollifier_le_map_Y_linfClosedBall`,
  `IsMeanFieldCBO.prob_prod_linfOpenBall_ge`, `IsMeanFieldCBO.prob_X_linfClosedBall_ge`,
  `IsMeanFieldCBO.prob_Y_linfClosedBall_ge`.
- Initial-data condition `(*)` (`CBO_for_MinMax_Problems.tex`, lines 714--716 and 723--725):
  `continuous_integral_mollifier_center`, `exists_pos_le_integral_mollifier_of_pos`.

## Formalization notes

In Proposition 3.3 (`propositive`, `CBO_for_MinMax_Problems.tex`, lines 704--709), the display
inequality `(positive)` writes $\mathbb{E}[\phi_r^{\bar y}(\bar X_t, \bar Y_t)] \exp(-\vartheta t)$
on the right-hand side instead of the initial expectation
$\mathbb{E}[\phi_r^{\bar y}(\bar X_0, \bar Y_0)] \exp(-\vartheta t)$ proved in the appendix
(line 1148), and the expectation hypothesis
$\sup_{t \in [0, T]} \mathbb{E}[|x^* - X_{\alpha,\beta}(\rho_t^X)| +
|y^* - Y_\beta(\rho_t^Y, \bar X_t)|] \le B$ is strengthened to the uniform local consensus bounds
`hB_X` and `hB_Y` on $B_r(x^*)$ used pointwise in the appendix proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_17373

/-! ### Private Algebraic, Generator, and Integrability Helpers -/

section PrivateHelpers

private noncomputable def mollifierGenSum {d : ℕ} (lam sig r : ℝ)
    (xStar yBar x y mX mY : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, mollifier1D r (xStar j) (x j)) *
    (∏ j : Fin d, mollifier1D r (yBar j) (y j)) * mollifierGen1D lam sig r (xStar k) (x k) (mX k)) +
  (∑ k : Fin d, (∏ j : Fin d, mollifier1D r (xStar j) (x j)) *
    (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (y j)) *
    mollifierGen1D lam sig r (yBar k) (y k) (mY k))

private lemma timeMeasure_eq_nnvolume_restrict (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma disjoint_map_inl_inr {α β : Type*} (s : Finset α) (t : Finset β) :
    Disjoint (s.map ⟨Sum.inl, Sum.inl_injective⟩) (t.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
  rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm

private lemma prod_univ_erase_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → ℝ) (g : β → ℝ) (k : α) :
    ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).erase (Sum.inl k), Sum.elim f g j =
      (∏ j ∈ Finset.univ.erase k, f j) * (∏ j : β, g j) := by
  have heq : (Finset.univ : Finset (α ⊕ β)).erase (Sum.inl k) =
      ((Finset.univ.erase k).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset β).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext x; cases x <;> simp [Finset.mem_erase, Sum.inl.injEq]
  rw [heq, Finset.prod_union (disjoint_map_inl_inr _ _), Finset.prod_map, Finset.prod_map]; rfl

private lemma prod_univ_erase_inr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → ℝ) (g : β → ℝ) (k : β) :
    ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).erase (Sum.inr k), Sum.elim f g j =
      (∏ j : α, f j) * (∏ j ∈ Finset.univ.erase k, g j) := by
  have heq : (Finset.univ : Finset (α ⊕ β)).erase (Sum.inr k) =
      ((Finset.univ : Finset α).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.erase k).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext x; cases x <;> simp [Finset.mem_erase, Sum.inr.injEq]
  rw [heq, Finset.prod_union (disjoint_map_inl_inr _ _), Finset.prod_map, Finset.prod_map]; rfl

private lemma abs_finsetProd_mollifier1D_le_one {ι : Type*} {r : ℝ} (hr : 0 < r)
    (s : Finset ι) (a u : ι → ℝ) : |∏ j ∈ s, mollifier1D r (a j) (u j)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ mollifier1D_nonneg _ _ _)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ mollifier1D_nonneg _ _ _)
    (fun _ _ ↦ mollifier1D_le_one hr _ _)

private lemma abs_mollifierGen1D_le_fourthMoment {d : ℕ} {lam sig r a K M1 M2 : ℝ}
    {u v : EuclideanSpace ℝ (Fin d)} (k : Fin d) (hv : ‖v‖ ≤ K)
    (hM1 : |deriv (mollifier1D r a) (u k)| ≤ M1)
    (hM2 : |deriv (deriv (mollifier1D r a)) (u k)| ≤ M2) :
    |mollifierGen1D lam sig r a (u k) (v k)| ≤
      (M1 * |lam| + M2 * sig ^ 2) * (3 + 2 * K ^ 2) * (1 + ‖u‖ ^ 4) := by
  have hnorm : |u k - v k| ≤ ‖u‖ + K :=
    (abs_sub_le_norm v u k).trans ((norm_sub_le u v).trans (by linarith))
  have hsq : (u k - v k) ^ 2 ≤ 2 * (1 + K ^ 2) * (1 + ‖u‖ ^ 4) := by
    have h1 : (u k - v k) ^ 2 ≤ (‖u‖ + K) ^ 2 := by
      rw [← sq_abs (u k - v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    have h4 : ‖u‖ ^ 2 ≤ 1 + ‖u‖ ^ 4 := by nlinarith [sq_nonneg (‖u‖ ^ 2 - 1)]
    nlinarith [sq_nonneg (‖u‖ - K), sq_nonneg K, pow_nonneg (norm_nonneg u) 4]
  have habs : |u k - v k| ≤ (3 + 2 * K ^ 2) * (1 + ‖u‖ ^ 4) := by
    nlinarith [sq_nonneg (|u k - v k| - 1), sq_abs (u k - v k),
      pow_nonneg (norm_nonneg u) 4, sq_nonneg K]
  have hsq' : (u k - v k) ^ 2 / 2 ≤ (3 + 2 * K ^ 2) * (1 + ‖u‖ ^ 4) := by
    nlinarith [pow_nonneg (norm_nonneg u) 4, sq_nonneg K]
  rw [mollifierGen1D_def]
  have ht1 : |-lam * (u k - v k) * deriv (mollifier1D r a) (u k)| ≤
      M1 * |lam| * ((3 + 2 * K ^ 2) * (1 + ‖u‖ ^ 4)) := by
    rw [abs_mul, abs_mul, abs_neg]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left habs (abs_nonneg lam)) hM1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ht2 : |(sig ^ 2 / 2) * (u k - v k) ^ 2 * deriv (deriv (mollifier1D r a)) (u k)| ≤
      M2 * sig ^ 2 * ((3 + 2 * K ^ 2) * (1 + ‖u‖ ^ 4)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ sig ^ 2 / 2),
      abs_of_nonneg (sq_nonneg _), show sig ^ 2 / 2 * (u k - v k) ^ 2 *
        |deriv (deriv (mollifier1D r a)) (u k)| =
      sig ^ 2 * ((u k - v k) ^ 2 / 2) * |deriv (deriv (mollifier1D r a)) (u k)| by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq' (sq_nonneg sig)) hM2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

private lemma mollifierGenSum_ge_neg_mul_of_local {d : ℕ} {lam sig r cBar2 B0 : ℝ}
    {xStar yStar yBar mX mY x y : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r) (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B0)
    (hyBar : ‖yBar‖ ≤ cBar2) (hmX : ‖xStar - mX‖ ≤ B0)
    (hmY : x ∈ linfClosedBall xStar r → ‖yStar - mY‖ ≤ B0) :
    -(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0) * mollifier r xStar yBar x y ≤
      mollifierGenSum lam sig r xStar yBar x y mX mY := by
  by_cases hx : x ∈ linfOpenBall xStar r
  · exact mollifierGen_sum_ge_neg_mul hlam hsig hr hcBar2 hB hyBar hmX
      (hmY (linfOpenBall_subset_linfClosedBall xStar r hx)) x y
  · rw [mem_linfOpenBall_iff] at hx; push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    have hprodX0 : ∏ j : Fin d, mollifier1D r (xStar j) (x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (mollifier1D_eq_zero_of_ge hr hj₀)
    have hsumX0 : ∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, mollifier1D r (xStar j) (x j)) *
        (∏ j : Fin d, mollifier1D r (yBar j) (y j)) *
        mollifierGen1D lam sig r (xStar k) (x k) (mX k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j₀
      · subst hkj
        rw [mollifierGen1D_def, deriv_mollifier1D_eq_zero_of_ge hr hj₀,
          deriv_deriv_mollifier1D_eq_zero_of_ge hr hj₀]; simp
      · have hj_mem : j₀ ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j₀⟩
        rw [Finset.prod_eq_zero hj_mem (mollifier1D_eq_zero_of_ge hr hj₀), zero_mul, zero_mul]
    have hsumY0 : ∑ k : Fin d, (∏ j : Fin d, mollifier1D r (xStar j) (x j)) *
        (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (y j)) *
        mollifierGen1D lam sig r (yBar k) (y k) (mY k) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by rw [hprodX0, zero_mul, zero_mul]
    rw [mollifier_eq_zero_of_exists_ge_left hr ⟨j₀, hj₀⟩, mul_zero, mollifierGenSum,
      hsumX0, hsumY0, add_zero]

private lemma isStronglyPredictable_mollifier_prod {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ k : Fin d, IsStronglyPredictable ℱ (fun s ω ↦ Z s ω k))
    (r : ℝ) (a : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d)) :
    IsStronglyPredictable ℱ (fun s ω ↦ ∏ j ∈ S, mollifier1D r (a j) (Z s ω j)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∏ j ∈ S, mollifier1D r (a j) (Z p.1 p.2 j))
  exact Finset.stronglyMeasurable_fun_prod S fun j _ ↦
    (contDiff_two_mollifier1D r (a j)).continuous.stronglyMeasurable.comp_measurable
      (hZ j).measurable

private lemma isStronglyPredictable_mollifierGen1D_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z M : ℝ≥0 → Ω → ℝ} (lam sig r a : ℝ)
    (hZ : IsStronglyPredictable ℱ Z) (hM : IsStronglyPredictable ℱ M) :
    IsStronglyPredictable ℱ (fun s ω ↦ mollifierGen1D lam sig r a (Z s ω) (M s ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hd1 : Continuous (deriv (mollifier1D r a)) :=
    (contDiff_two_mollifier1D r a).continuous_deriv (by norm_num)
  have hd2 : Continuous (deriv (deriv (mollifier1D r a))) :=
    (show ContDiff ℝ 1 (deriv (mollifier1D r a)) from
      ((contDiff_two_mollifier1D r a) : ContDiff ℝ ((1 : ℕ) + 1) (mollifier1D r a)).deriv'
    ).continuous_deriv le_rfl
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
    -lam * (Z p.1 p.2 - M p.1 p.2) * deriv (mollifier1D r a) (Z p.1 p.2) +
      (sig ^ 2 / 2) * (Z p.1 p.2 - M p.1 p.2) ^ 2 *
        deriv (deriv (mollifier1D r a)) (Z p.1 p.2))
  exact (((hZ.sub hM).const_mul (-lam)).mul (hd1.stronglyMeasurable.comp_measurable hZ.measurable)
    ).add ((((hZ.sub hM).pow 2).const_mul (sig ^ 2 / 2)).mul
      (hd2.stronglyMeasurable.comp_measurable hZ.measurable))

private lemma integrable_mollifier {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r : ℝ} (hr : 0 < r) (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ mollifier r xStar yBar (X0 ω) (Y0 ω)) P :=
  Integrable.of_bound
    ((continuous_mollifier r xStar yBar).stronglyMeasurable.comp_measurable
      (hX0.prodMk hY0)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mollifier_nonneg _ _ _ _ _)]; exact mollifier_le_one hr _ _ _ _)

private lemma integrable_mollifierGen_coord {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lam sig r K M : ℝ} {Z MV : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {W : ℝ≥0 → Ω → ℝ} (hr : 0 < r) (a : ℝ) (k : Fin d) (T : ℝ≥0)
    (hW_pred : IsStronglyPredictable ℱ W) (hW_le : ∀ s ω, |W s ω| ≤ 1)
    (hZ_pred : IsStronglyPredictable ℱ (fun s ω ↦ Z s ω k))
    (hM_pred : IsStronglyPredictable ℱ (fun s ω ↦ MV s ω k))
    (hZ4 : ∀ s ≤ T, Integrable (fun ω ↦ ‖Z s ω‖ ^ 4) P ∧ ∫ ω, ‖Z s ω‖ ^ 4 ∂P ≤ M)
    (hMV : ∀ s ≤ T, ∀ ω, ‖MV s ω‖ ≤ K) :
    Integrable (Function.uncurry fun s ω ↦
      W s ω * mollifierGen1D lam sig r a (Z s ω k) (MV s ω k)) ((timeMeasure T).prod P) ∧
    ∀ s ≤ T, Integrable (fun ω ↦ W s ω * mollifierGen1D lam sig r a (Z s ω k) (MV s ω k)) P := by
  obtain ⟨M1, hM1_nn, hM1⟩ := exists_bound_deriv_mollifier1D hr a
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_bound_deriv_deriv_mollifier1D hr a
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ W s ω * mollifierGen1D lam sig r a (Z s ω k) (MV s ω k)) :=
    hW_pred.mul (isStronglyPredictable_mollifierGen1D_comp lam sig r a hZ_pred hM_pred)
  let A : ℝ := (M1 * |lam| + M2 * sig ^ 2) * (3 + 2 * K ^ 2)
  have hA_nn : 0 ≤ A := by positivity
  have hdom (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      |W s ω * mollifierGen1D lam sig r a (Z s ω k) (MV s ω k)| ≤ A * (1 + ‖Z s ω‖ ^ 4) := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right (hW_le s ω) (abs_nonneg _)).trans_eq (one_mul _)).trans
      (abs_mollifierGen1D_le_fourthMoment k (hMV s hs ω) (hM1 _) (hM2 _))
  refine ⟨integrable_prod_of_fourthMoment_dom (Φ := fun s ω ↦ ‖Z s ω‖) T hA_nn hpred
    (fun s hs ↦ (hZ4 s hs).1) (fun s hs ↦ (hZ4 s hs).2) hdom, fun s hs ↦ ?_⟩
  exact (((integrable_const (1 : ℝ)).add (hZ4 s hs).1).const_mul A).mono'
    ((hpred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hdom s hs ω)

private lemma integrable_mollifierGen_prod {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r)
    (xStar yBar : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) :
    Integrable (Function.uncurry fun s ω ↦ mollifierGenSum lam sig r xStar yBar (X s ω) (Y s ω)
      (mfOuterConsensus P E α β X Y s) (mfInnerConsensus P E β Y s (X s ω)))
      ((timeMeasure T).prod P) ∧
    ∀ s ≤ T, Integrable (fun ω ↦ mollifierGenSum lam sig r xStar yBar (X s ω) (Y s ω)
      (mfOuterConsensus P E α β X Y s) (mfInnerConsensus P E β Y s (X s ω))) P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  obtain ⟨MX, _, hMX⟩ := hMF.exists_fourthMoment_X T
  obtain ⟨MY, _, hMY⟩ := hMF.exists_fourthMoment_Y T
  obtain ⟨KX, _, hKX⟩ := hMF.exists_bound_mfOuter hE_cont hLow hHigh hα hβ T
  obtain ⟨KY, _, hKY⟩ := hMF.exists_bound_mfInner hE_cont hLow hHigh hβ T
  have hW_le (SX SY : Finset (Fin d)) (s : ℝ≥0) (ω : Ω) :
      |(∏ j ∈ SX, mollifier1D r (xStar j) (X s ω j)) *
        (∏ j ∈ SY, mollifier1D r (yBar j) (Y s ω j))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_finsetProd_mollifier1D_le_one hr SX xStar (X s ω))
      (abs_finsetProd_mollifier1D_le_one hr SY yBar (Y s ω))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have htermX (k : Fin d) := integrable_mollifierGen_coord (ℱ := ℱ) (P := P) (lam := lam)
    (sig := sig) (K := KX) (M := MX) (Z := X) (MV := fun s _ ↦ mfOuterConsensus P E α β X Y s)
    (W := fun s ω ↦ (∏ j ∈ Finset.univ.erase k, mollifier1D r (xStar j) (X s ω j)) *
      (∏ j : Fin d, mollifier1D r (yBar j) (Y s ω j))) hr (xStar k) k T
    ((isStronglyPredictable_mollifier_prod hMF.isStronglyPredictable_X r xStar _).mul
      (isStronglyPredictable_mollifier_prod hMF.isStronglyPredictable_Y r yBar _))
    (hW_le _ _) (hMF.isStronglyPredictable_X k)
    (hMF.isStronglyPredictable_mfOuter hE_cont hLow hHigh hα hβ k) hMX (fun s hs _ ↦ hKX s hs)
  have htermY (k : Fin d) := integrable_mollifierGen_coord (ℱ := ℱ) (P := P) (lam := lam)
    (sig := sig) (K := KY) (M := MY) (Z := Y) (MV := fun s ω ↦ mfInnerConsensus P E β Y s (X s ω))
    (W := fun s ω ↦ (∏ j : Fin d, mollifier1D r (xStar j) (X s ω j)) *
      (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (Y s ω j))) hr (yBar k) k T
    ((isStronglyPredictable_mollifier_prod hMF.isStronglyPredictable_X r xStar _).mul
      (isStronglyPredictable_mollifier_prod hMF.isStronglyPredictable_Y r yBar _))
    (hW_le _ _) (hMF.isStronglyPredictable_Y k)
    (hMF.isStronglyPredictable_mfInner hE_cont hLow hHigh hβ k) hMY (fun s hs ω ↦ hKY s hs (X s ω))
  exact ⟨(integrable_finsetSum Finset.univ fun k _ ↦ (htermX k).1).add
      (integrable_finsetSum Finset.univ fun k _ ↦ (htermY k).1),
    fun s hs ↦ (integrable_finsetSum Finset.univ fun k _ ↦ (htermX k).2 s hs).add
      (integrable_finsetSum Finset.univ fun k _ ↦ (htermY k).2 s hs)⟩

end PrivateHelpers

/-! ### Mollifier Itô Expectation Identity and Continuity -/

section MollifierEvolution

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Exact expectation increment identity for the smooth tensor-product mollifier
`mollifier r xStar yBar` along the mean-field CBO dynamics `(X, Y)`, obtained from the finite
separable product `C²` Itô formula. -/
theorem IsMeanFieldCBO.mollifier_expectation_sub_eq
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r)
    (xStar yBar : EuclideanSpace ℝ (Fin d)) {u v : ℝ≥0} (huv : u ≤ v) :
    (∫ ω, mollifier r xStar yBar (X v ω) (Y v ω) ∂P) -
      (∫ ω, mollifier r xStar yBar (X u ω) (Y u ω) ∂P) =
      ∫ s in Set.Ioc u v,
        (∫ ω,
          ((∑ k : Fin d,
              (∏ j ∈ Finset.univ.erase k, mollifier1D r (xStar j) (X s ω j)) *
                (∏ j : Fin d, mollifier1D r (yBar j) (Y s ω j)) *
                mollifierGen1D lam sig r (xStar k) (X s ω k)
                  (mfOuterConsensus P E α β X Y s k)) +
           (∑ k : Fin d,
              (∏ j : Fin d, mollifier1D r (xStar j) (X s ω j)) *
                (∏ j ∈ Finset.univ.erase k, mollifier1D r (yBar j) (Y s ω j)) *
                mollifierGen1D lam sig r (yBar k) (Y s ω k)
                  (mfInnerConsensus P E β Y s (X s ω) k))) ∂P) ∂nnvolume := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  let g : (Fin d ⊕ Fin d) → ℝ → ℝ :=
    Sum.elim (fun k ↦ mollifier1D r (xStar k)) (fun k ↦ mollifier1D r (yBar k))
  let Z : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ :=
    Sum.elim (fun k t ω ↦ X t ω k) (fun k t ω ↦ Y t ω k)
  let b : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ :=
    Sum.elim (fun k t ω ↦ -lam * (X t ω k - mfOuterConsensus P E α β X Y t k))
      (fun k t ω ↦ -lam * (Y t ω k - mfInnerConsensus P E β Y t (X t ω) k))
  let σ : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ :=
    Sum.elim (fun k t ω ↦ sig * (X t ω k - mfOuterConsensus P E α β X Y t k))
      (fun k t ω ↦ sig * (Y t ω k - mfInnerConsensus P E β Y t (X t ω) k))
  have hg : ∀ i, ContDiff ℝ 2 (g i) :=
    Sum.rec (fun k ↦ contDiff_two_mollifier1D r (xStar k))
      (fun k ↦ contDiff_two_mollifier1D r (yBar k))
  have hZ_pred : ∀ i, IsStronglyPredictable ℱ (Z i) :=
    Sum.rec hMF.isStronglyPredictable_X hMF.isStronglyPredictable_Y
  have hZ_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Z i t ω) :=
    Sum.rec hMF.ae_continuous_X hMF.ae_continuous_Y
  have hσ_bi_all : ∀ i, BrownianIntegrable ℱ P (σ i) :=
    Sum.rec (hMF.brownianIntegrable_diffX hE_cont hLow hHigh hα hβ)
      (hMF.brownianIntegrable_diffY hE_cont hLow hHigh hβ)
  have hb_int : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b i s ω) (Set.Iic v) nnvolume :=
    Sum.rec (fun k ↦ hMF.ae_integrableOn_driftX hE_cont hLow hHigh hα hβ k v)
      (fun k ↦ hMF.ae_integrableOn_driftY hE_cont hLow hHigh hβ k v)
  have hZ_sde : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ v, Z i t ω = Z i 0 ω +
      (hMF.isIndepBrownian.coord_isFilteredPreBrownianReal i).localItoIntegral (σ i) t ω +
      ∫ s in Set.Iic t, b i s ω ∂nnvolume :=
    Sum.rec (fun k ↦ hMF.sde_X k v) (fun k ↦ hMF.sde_Y k v)
  have hprod_eq (t : ℝ≥0) (ω : Ω) :
      ∏ i : Fin d ⊕ Fin d, g i (Z i t ω) = mollifier r xStar yBar (X t ω) (Y t ω) := by
    rw [Fintype.prod_sum_type, mollifier_def]; rfl
  have hsum_eq (s : ℝ≥0) (ω : Ω) :
      ∑ i : Fin d ⊕ Fin d, (∏ j ∈ Finset.univ.erase i, g j (Z j s ω)) *
        (deriv (g i) (Z i s ω) * b i s ω +
          (1 / 2) * deriv (deriv (g i)) (Z i s ω) * (σ i s ω) ^ 2) =
      mollifierGenSum lam sig r xStar yBar (X s ω) (Y s ω)
        (mfOuterConsensus P E α β X Y s) (mfInnerConsensus P E β Y s (X s ω)) := by
    have hfun : ∀ j : Fin d ⊕ Fin d, g j (Z j s ω) =
        Sum.elim (fun j : Fin d ↦ mollifier1D r (xStar j) (X s ω j))
          (fun j : Fin d ↦ mollifier1D r (yBar j) (Y s ω j)) j := fun j ↦ by cases j <;> rfl
    rw [Fintype.sum_sum_type, mollifierGenSum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_congr rfl fun j _ ↦ hfun j, prod_univ_erase_inl]
      dsimp only [g, Z, b, σ, Sum.elim_inl]; rw [mollifierGen1D_def]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_congr rfl fun j _ ↦ hfun j, prod_univ_erase_inr]
      dsimp only [g, Z, b, σ, Sum.elim_inr]; rw [mollifierGen1D_def]; ring
  have hσ_bi (i : Fin d ⊕ Fin d) : BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ v then
      (if i ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)) then
        (∏ j ∈ Finset.univ.erase i, g j (Z j s ω)) * deriv (g i) (Z i s ω) * σ i s ω else 0)
      else 0) := by
    simp only [Finset.mem_univ, ↓reduceIte]
    obtain ⟨M1, hM1_nn, hM1⟩ : ∃ C ≥ 0, ∀ u, |deriv (g i) u| ≤ C :=
      i.rec (fun k ↦ exists_bound_deriv_mollifier1D hr (xStar k))
        (fun k ↦ exists_bound_deriv_mollifier1D hr (yBar k))
    have hfac_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ (∏ j ∈ Finset.univ.erase i, g j (Z j s ω)) * deriv (g i) (Z i s ω)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (Finset.stronglyMeasurable_fun_prod (Finset.univ.erase i) fun j _ ↦
        (hg j).continuous.stronglyMeasurable.comp_measurable (hZ_pred j).measurable).mul
        (((hg i).continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable
          (hZ_pred i).measurable)
    have hpred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ v then
        (∏ j ∈ Finset.univ.erase i, g j (Z j s ω)) * deriv (g i) (Z i s ω) * σ i s ω else 0) :=
      (hfac_pred.mul (hσ_bi_all i).isStronglyPredictable).measurable.isStronglyPredictable_ite_zero
        (P := (· ≤ v)) measurableSet_Iic
    refine ⟨hpred, fun T' ↦ ?_⟩
    have hm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (T' : ℝ)))).prod P)
    refine (((hσ_bi_all i).2 T').norm.const_mul M1).mono' hm (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    by_cases hp : p.1 ≤ v
    · simp only [hp, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hprod_le : |∏ j ∈ Finset.univ.erase i, g j (Z j p.1 p.2)| ≤ 1 := by
        have hnn : ∀ j ∈ Finset.univ.erase i, 0 ≤ g j (Z j p.1 p.2) :=
          fun j _ ↦ by cases j <;> exact mollifier1D_nonneg _ _ _
        rw [abs_of_nonneg (Finset.prod_nonneg hnn)]
        exact Finset.prod_le_one₀ hnn fun j _ ↦ by cases j <;> exact mollifier1D_le_one hr _ _
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul hprod_le (hM1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M1))
        (abs_nonneg _)
    · simp only [hp, ↓reduceIte, norm_zero]; exact mul_nonneg hM1_nn (norm_nonneg _)
  have h0_int : Integrable (fun ω ↦ ∏ i : Fin d ⊕ Fin d, g i (Z i 0 ω)) P :=
    (integrable_mollifier (hMF.measurable_X 0) (hMF.measurable_Y 0) hr xStar yBar).congr
      (.of_forall fun ω ↦ (hprod_eq 0 ω).symm)
  have hd_prod : Integrable (Function.uncurry fun s ω ↦
      ∑ i : Fin d ⊕ Fin d, (∏ j ∈ Finset.univ.erase i, g j (Z j s ω)) *
        (deriv (g i) (Z i s ω) * b i s ω +
          (1 / 2) * deriv (deriv (g i)) (Z i s ω) * (σ i s ω) ^ 2))
      ((timeMeasure v).prod P) :=
    (integrable_mollifierGen_prod hMF hE_cont hLow hHigh hα hβ hr xStar yBar v).1.congr
      (.of_forall fun p ↦ (hsum_eq p.1 p.2).symm)
  have hres := (hMF.isIndepBrownian.integral_finsetProd_comp_contDiff_sub_eq hMF.ae_continuous_B
    Finset.univ hg hZ_pred hZ_cont (fun i ↦ (hσ_bi_all i).locallyBrownianIntegrable)
    hb_int hZ_sde hσ_bi h0_int hd_prod huv le_rfl).2
  simp_rw [hprod_eq] at hres
  exact hres.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    integral_congr_ae (.of_forall fun ω ↦ hsum_eq s ω))

/-- Continuity of the expected mollifier `t ↦ ∫ ω, mollifier r xStar yBar (X t ω) (Y t ω) ∂P`
for every `r > 0`, by dominated convergence with constant bound `1`. -/
theorem IsMeanFieldCBO.continuous_mollifier_expectation
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {r : ℝ} (hr : 0 < r) (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, mollifier r xStar yBar (X t ω) (Y t ω) ∂P) := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  refine continuous_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ))
    (fun t ↦ ((continuous_mollifier r xStar yBar).stronglyMeasurable.comp_measurable
      ((hMF.measurable_X t).prodMk (hMF.measurable_Y t))).aestronglyMeasurable)
    (fun t ↦ .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mollifier_nonneg _ _ _ _ _)]; exact mollifier_le_one hr _ _ _ _)
    (integrable_const (1 : ℝ)) ?_
  filter_upwards [ae_all_iff.mpr hMF.ae_continuous_X, ae_all_iff.mpr hMF.ae_continuous_Y]
    with ω hXω hYω
  have heq : (fun t : ℝ≥0 ↦ mollifier r xStar yBar (X t ω) (Y t ω)) =
      fun t ↦ (∏ k : Fin d, mollifier1D r (xStar k) (X t ω k)) *
        (∏ k : Fin d, mollifier1D r (yBar k) (Y t ω k)) := funext fun _ ↦ mollifier_def ..
  rw [heq]
  exact (continuous_finsetProd Finset.univ fun k _ ↦
      (contDiff_two_mollifier1D r (xStar k)).continuous.comp (hXω k)).mul
    (continuous_finsetProd Finset.univ fun k _ ↦
      (contDiff_two_mollifier1D r (yBar k)).continuous.comp (hYω k))

end MollifierEvolution

/-! ### Repaired Proposition 3.3: Positive-Mass Propagation and Measure Bounds -/

section PositiveMassBounds

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
  {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lam sig α β : ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Core Grönwall lower bound for the mollifier expectation: under uniform local consensus bounds
`hB_X` and `hB_Y` over `[0, T]`, the expected mollifier decays at most exponentially at rate
`mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0`. -/
theorem IsMeanFieldCBO.mollifier_expectation_ge_exp
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh cBar2 B0 r : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B0)
    {xStar yStar yBar : EuclideanSpace ℝ (Fin d)} (hyBar : ‖yBar‖ ≤ cBar2) {T : ℝ≥0}
    (hB_X : ∀ s ≤ T, ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ B0)
    (hB_Y : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r, ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ B0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, mollifier r xStar yBar (X 0 ω) (Y 0 ω) ∂P) *
        Real.exp (-(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0) * (t : ℝ)) ≤
      ∫ ω, mollifier r xStar yBar (X t ω) (Y t ω) ∂P := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  let γ : ℝ := mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0
  let φ : ℝ≥0 → ℝ := fun s ↦ ∫ ω, mollifier r xStar yBar (X s ω) (Y s ω) ∂P
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ mollifierGenSum lam sig r xStar yBar (X s ω) (Y s ω)
    (mfOuterConsensus P E α β X Y s) (mfInnerConsensus P E β Y s (X s ω))
  obtain ⟨hG_prod, hG_int⟩ :=
    integrable_mollifierGen_prod hMF hE_cont hLow hHigh hα hβ hr xStar yBar T
  have hint_ge (s : ℝ≥0) (hs : s ≤ T) : -γ * φ s ≤ ∫ ω, G s ω ∂P := by
    rw [← integral_const_mul]
    exact integral_mono
      ((integrable_mollifier (hMF.measurable_X s) (hMF.measurable_Y s) hr xStar yBar).const_mul _)
      (hG_int s hs) fun ω ↦ mollifierGenSum_ge_neg_mul_of_local hlam hsig hr hcBar2 hB hyBar
        (hB_X s hs) (hB_Y s hs (X s ω))
  have hEG_int : IntegrableOn (fun s ↦ ∫ ω, G s ω ∂P) (Set.Ioc 0 T) nnvolume := by
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      hG_prod.integral_prod_left
  have hφ_cont : Continuous φ := hMF.continuous_mollifier_expectation hr xStar yBar
  have hsub_ge (u v : ℝ≥0) (huv : u ≤ v) (hvT : v ≤ T) :
      -γ * ∫ s in Set.Ioc u v, φ s ∂nnvolume ≤ φ v - φ u := by
    rw [hMF.mollifier_expectation_sub_eq hE_cont hLow hHigh hα hβ hr xStar yBar huv,
      ← integral_const_mul]
    exact setIntegral_mono_on
      ((integrableOn_Iic_of_continuous (continuous_const.mul hφ_cont) v).mono_set fun _ h ↦ h.2)
      (hEG_int.mono_set (Set.Ioc_subset_Ioc zero_le hvT)) measurableSet_Ioc fun s hs ↦
        hint_ge s (hs.2.trans hvT)
  let g : ℝ → ℝ := fun u ↦ -(φ u.toNNReal)
  have hg_sub : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ (T : ℝ) → g v - g u ≤ -γ * ∫ s in u..v, g s := by
    intro u v hu huv hvT
    have huv' : u.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal huv
    have hstep := hsub_ge u.toNNReal v.toNNReal huv' (Real.toNNReal_le_iff_le_coe.mpr hvT)
    have hint_eq : ∫ s in u..v, g s = -(∫ s in Set.Ioc u.toNNReal v.toNNReal, φ s ∂nnvolume) := by
      have hIoc := integral_Ioc_eq_intervalIntegral (f := φ) huv'
      rw [Real.coe_toNNReal u hu, Real.coe_toNNReal v (hu.trans huv)] at hIoc
      rw [hIoc]; exact intervalIntegral.integral_neg
    rw [hint_eq]; dsimp only [g]; linarith
  have hgr := le_mul_exp_neg_of_sub_le_neg_mul_integral
    (hφ_cont.comp continuous_real_toNNReal).neg.continuousOn hg_sub (t : ℝ)
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simp only [Function.comp_apply, Pi.neg_apply, Real.toNNReal_coe, Real.toNNReal_zero] at hgr
  linarith

/-- Pointwise comparison between the mollifier expectation and the probability of the open
product $\ell^\infty$-ball `linfOpenBall xStar r ×ˢ linfOpenBall yBar r`. -/
theorem integral_mollifier_le_prob_prod {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r : ℝ} (hr : 0 < r) (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P ≤
      (P {ω | X0 ω ∈ linfOpenBall xStar r ∧ Y0 ω ∈ linfOpenBall yBar r}).toReal := by
  let S : Set Ω := {ω | X0 ω ∈ linfOpenBall xStar r ∧ Y0 ω ∈ linfOpenBall yBar r}
  have hS_meas : MeasurableSet S :=
    (hX0 (isOpen_linfOpenBall xStar r).measurableSet).inter
      (hY0 (isOpen_linfOpenBall yBar r).measurableSet)
  have hpw (ω : Ω) : mollifier r xStar yBar (X0 ω) (Y0 ω) ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := by
    refine (mollifier_le_indicator_prod hr xStar yBar (X0 ω) (Y0 ω)).trans_eq ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem]; exact ⟨hω.1, hω.2⟩
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem]; exact fun h ↦ hω ⟨h.1, h.2⟩
  calc ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P
      ≤ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono (integrable_mollifier hX0 hY0 hr xStar yBar)
          ((integrable_const (1 : ℝ)).indicator hS_meas) hpw
    _ = (P S).toReal := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

/-- Pointwise comparison between the mollifier expectation and the `X0`-marginal probability of
the closed $\ell^\infty$-ball `linfClosedBall xStar r`. -/
theorem integral_mollifier_le_map_X_linfClosedBall {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r : ℝ} (hr : 0 < r) (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P ≤
      ((P.map X0) (linfClosedBall xStar r)).toReal := by
  refine (integral_mollifier_le_prob_prod hX0 hY0 hr xStar yBar).trans ?_
  rw [Measure.map_apply hX0 (measurableSet_linfClosedBall xStar r)]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun _ h ↦ linfOpenBall_subset_linfClosedBall xStar r h.1)

/-- Pointwise comparison between the mollifier expectation and the `Y0`-marginal probability of
the closed $\ell^\infty$-ball `linfClosedBall yBar r`. -/
theorem integral_mollifier_le_map_Y_linfClosedBall {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r : ℝ} (hr : 0 < r) (xStar yBar : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P ≤
      ((P.map Y0) (linfClosedBall yBar r)).toReal := by
  refine (integral_mollifier_le_prob_prod hX0 hY0 hr xStar yBar).trans ?_
  rw [Measure.map_apply hY0 (measurableSet_linfClosedBall yBar r)]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun _ h ↦ linfOpenBall_subset_linfClosedBall yBar r h.2)

/-- Exponential positive-mass lower bound for the joint law
`P ((X t, Y t) ∈ linfOpenBall xStar r ×ˢ linfOpenBall yBar r)` over `[0, T]`. -/
theorem IsMeanFieldCBO.prob_prod_linfOpenBall_ge
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh cBar2 B0 r : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B0)
    {xStar yStar yBar : EuclideanSpace ℝ (Fin d)} (hyBar : ‖yBar‖ ≤ cBar2) {T : ℝ≥0}
    (hB_X : ∀ s ≤ T, ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ B0)
    (hB_Y : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r, ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ B0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, mollifier r xStar yBar (X 0 ω) (Y 0 ω) ∂P) *
        Real.exp (-(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0) * (t : ℝ)) ≤
      (P {ω | X t ω ∈ linfOpenBall xStar r ∧ Y t ω ∈ linfOpenBall yBar r}).toReal := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact (hMF.mollifier_expectation_ge_exp hE_cont hLow hHigh hlam hsig hr hα hβ hcBar2 hB
    hyBar hB_X hB_Y ht).trans
    (integral_mollifier_le_prob_prod (hMF.measurable_X t) (hMF.measurable_Y t) hr xStar yBar)

/-- Exponential positive-mass lower bound for the outer marginal law `P.map (X t)` on
`linfClosedBall xStar r` over `[0, T]`. -/
theorem IsMeanFieldCBO.prob_X_linfClosedBall_ge
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh cBar2 B0 r : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B0)
    {xStar yStar yBar : EuclideanSpace ℝ (Fin d)} (hyBar : ‖yBar‖ ≤ cBar2) {T : ℝ≥0}
    (hB_X : ∀ s ≤ T, ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ B0)
    (hB_Y : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r, ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ B0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, mollifier r xStar yBar (X 0 ω) (Y 0 ω) ∂P) *
        Real.exp (-(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0) * (t : ℝ)) ≤
      ((P.map (X t)) (linfClosedBall xStar r)).toReal := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact (hMF.mollifier_expectation_ge_exp hE_cont hLow hHigh hlam hsig hr hα hβ hcBar2 hB
    hyBar hB_X hB_Y ht).trans
    (integral_mollifier_le_map_X_linfClosedBall (hMF.measurable_X t) (hMF.measurable_Y t)
      hr xStar yBar)

/-- Exponential positive-mass lower bound for the inner marginal law `P.map (Y t)` on
`linfClosedBall yBar r` over `[0, T]`. -/
theorem IsMeanFieldCBO.prob_Y_linfClosedBall_ge
    (hMF : IsMeanFieldCBO ℱ P B E lam sig α β X Y)
    {cLow cHigh cBar2 B0 r : ℝ} (hE_cont : Continuous (Function.uncurry E))
    (hLow : ∀ x y, cLow ≤ E x y) (hHigh : ∀ x y, E x y ≤ cHigh)
    (hlam : 0 < lam) (hsig : 0 < sig) (hr : 0 < r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcBar2 : 0 ≤ cBar2) (hB : 0 ≤ B0)
    {xStar yStar yBar : EuclideanSpace ℝ (Fin d)} (hyBar : ‖yBar‖ ≤ cBar2) {T : ℝ≥0}
    (hB_X : ∀ s ≤ T, ‖xStar - mfOuterConsensus P E α β X Y s‖ ≤ B0)
    (hB_Y : ∀ s ≤ T, ∀ x ∈ linfClosedBall xStar r, ‖yStar - mfInnerConsensus P E β Y s x‖ ≤ B0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, mollifier r xStar yBar (X 0 ω) (Y 0 ω) ∂P) *
        Real.exp (-(mollifierDecayRate d lam sig r ‖yStar‖ cBar2 B0) * (t : ℝ)) ≤
      ((P.map (Y t)) (linfClosedBall yBar r)).toReal := by
  have := hMF.isIndepBrownian.isProbabilityMeasure
  exact (hMF.mollifier_expectation_ge_exp hE_cont hLow hHigh hlam hsig hr hα hβ hcBar2 hB
    hyBar hB_X hB_Y ht).trans
    (integral_mollifier_le_map_Y_linfClosedBall (hMF.measurable_X t) (hMF.measurable_Y t)
      hr xStar yBar)

end PositiveMassBounds

/-! ### Compactness and Uniform Initial-Mass Positivity -/

section InitialMassCompactness

private lemma mollifier1D_symm (r a u : ℝ) : mollifier1D r a u = mollifier1D r u a := by
  rw [mollifier1D_def, mollifier1D_def, show (u - a) ^ 2 = (a - u) ^ 2 by ring]

private lemma continuous_mollifier_center {d : ℕ} (r : ℝ)
    (xStar x y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun yBar : EuclideanSpace ℝ (Fin d) ↦ mollifier r xStar yBar x y) := by
  have heq : (fun yBar : EuclideanSpace ℝ (Fin d) ↦ mollifier r xStar yBar x y) =
      fun yBar ↦ (∏ k : Fin d, mollifier1D r (xStar k) (x k)) *
        (∏ k : Fin d, mollifier1D r (y k) (yBar k)) := by
    ext yBar; rw [mollifier_def]; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ mollifier1D_symm r (yBar k) (y k)
  rw [heq]
  exact continuous_const.mul (continuous_finsetProd Finset.univ fun k _ ↦
    (contDiff_two_mollifier1D r (y k)).continuous.comp (EuclideanSpace.proj k).continuous)

/-- Continuity of the expected mollifier with respect to the inner center `yBar`, via dominated
convergence with constant bound `1`. -/
theorem continuous_integral_mollifier_center {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r : ℝ} (hr : 0 < r) (xStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun yBar : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P) :=
  continuous_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ))
    (fun yBar ↦ ((continuous_mollifier r xStar yBar).stronglyMeasurable.comp_measurable
      (hX0.prodMk hY0)).aestronglyMeasurable)
    (fun yBar ↦ .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mollifier_nonneg _ _ _ _ _)]; exact mollifier_le_one hr _ _ _ _)
    (integrable_const (1 : ℝ))
    (.of_forall fun ω ↦ continuous_mollifier_center r xStar (X0 ω) (Y0 ω))

/-- Uniform positive lower bound on the initial mollifier expectation over the closed Euclidean
ball `‖yBar‖ ≤ cBar2` from pointwise positivity, via compactness of `Metric.closedBall 0 cBar2`. -/
theorem exists_pos_le_integral_mollifier_of_pos {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X0 Y0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {r cBar2 : ℝ} (hr : 0 < r) (hcBar2 : 0 ≤ cBar2) (xStar : EuclideanSpace ℝ (Fin d))
    (hpos : ∀ yBar : EuclideanSpace ℝ (Fin d), ‖yBar‖ ≤ cBar2 →
      0 < ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P) :
    ∃ m > 0, ∀ yBar : EuclideanSpace ℝ (Fin d), ‖yBar‖ ≤ cBar2 →
      m ≤ ∫ ω, mollifier r xStar yBar (X0 ω) (Y0 ω) ∂P := by
  obtain ⟨yMin, hyMin_mem, hyMin_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) cBar2).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hcBar2⟩
      (continuous_integral_mollifier_center (P := P) hX0 hY0 hr xStar).continuousOn
  refine ⟨∫ ω, mollifier r xStar yMin (X0 ω) (Y0 ω) ∂P,
    hpos yMin (by simpa only [Metric.mem_closedBall, dist_zero_right] using hyMin_mem),
    fun yBar hyBar ↦ hyMin_min (by simpa only [Metric.mem_closedBall, dist_zero_right] using hyBar)⟩

end InitialMassCompactness

end Papers.arxiv_2407_17373

end
