module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sommariva, M. Vianello, "Random sampling
   and polynomial-free interpolation by Generalized MultiQuadrics", arXiv:2404.10117,
   https://arxiv.org/abs/2404.10117. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2404_10117.Kernel

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.HasLawExists
import Papers.arxiv_2404_10117.AnalyticExtension

/-!
# Polynomial-Free Random Sampling for Generalized Multiquadrics

This module establishes the main probabilistic unisolvence theorem of Alvise Sommariva and
Marco Vianello, *"Random sampling and polynomial-free interpolation by Generalized MultiQuadrics"*
(`main.tex`, `lines 1–290`): for an i.i.d. sequence of random
points distributed on an open preconnected domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) with
probability density $\sigma \in L^1_+(\Omega)$ satisfying $\int_\Omega \sigma = 1$, the first $n$
points are almost surely distinct and the $n \times n$ generalized multiquadric (GMQ)
interpolation matrix $V_n = [(1 + (\varepsilon \|X_i - X_j\|_2)^{2k})^\beta]$ is almost surely
nonsingular for every $n \in \mathbb{N}$ whenever $k \ge 1$, $\varepsilon > 0$, and $\beta > 0$
with $\beta \notin \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2404_10117.ae_injective_and_det_gmqMatrix_ne_zero`: almost-sure distinctness of
  the first $n$ samples and nonvanishing of $\det(V_n)$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2404_10117.ae_injective_and_isUnit_gmqMatrix`: equivalent nonsingularity
  formulation asserting `IsUnit (gmqMatrix k ε β (fun i : Fin n ↦ X i.val ω))` almost surely.
* `Papers.arxiv_2404_10117.gmqRandomSampling_intended_witness`: joint consistency and non-vacuity
  witness on the unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ with uniform density
  $\sigma \equiv \pi^{-1}$ and parameters $k = 2$, $\varepsilon = 1$, $\beta = 3 / 2$.

## Source correspondence

`main.tex` (`lines 1–290`):
* Theorem 1 (`lines 81–90`): `Papers.arxiv_2404_10117.ae_injective_and_det_gmqMatrix_ne_zero`,
  `Papers.arxiv_2404_10117.ae_injective_and_isUnit_gmqMatrix`.
* Inductive determinant and null-measure conclusion (`lines 215–225`): proved by combining
  `Papers.arxiv_2404_10117.volume_setOf_gmqAugMatrix_det_eq_zero` with product-measure
  disintegration in `Papers.arxiv_2404_10117.ae_injective_and_det_gmqMatrix_ne_zero`.
-/

public section

namespace Papers.arxiv_2404_10117

private lemma isProbabilityMeasure_restrict_withDensity {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω) (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ Ω MeasureTheory.volume)
    (hσ_prob : (∫ x in Ω, σ x) = 1) :
    MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) := by
  refine ⟨?_⟩
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hσ_int
      (MeasureTheory.ae_restrict_of_forall_mem hΩ_open.measurableSet hσ_nonneg),
    hσ_prob, ENNReal.ofReal_one]

private lemma ae_ne_of_indepFun {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P : MeasureTheory.Measure Ω'}
    {X : ℕ → Ω' → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d)
    (hμ_prob : MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)))
    (hX_law : ∀ i : ℕ,
      ProbabilityTheory.HasLaw (X i)
        ((MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) P)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    {i j : ℕ} (hne : i ≠ j) :
    ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
  let μ := (MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)
  have : MeasureTheory.IsProbabilityMeasure P := (hX_law i).isProbabilityMeasure
  have hprod : ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, X j ω)) (μ.prod μ) P :=
    (hX_indep.indepFun hne).hasLaw_prod (hX_law i) (hX_law j)
  have hdiag : MeasurableSet (Set.diagonal (EuclideanSpace ℝ (Fin d))) :=
    isClosed_diagonal.measurableSet
  have hmeas : P {ω | X i ω = X j ω} = (μ.prod μ) (Set.diagonal (EuclideanSpace ℝ (Fin d))) :=
    hprod.measure_eq hdiag
  rw [MeasureTheory.Measure.prod_apply hdiag] at hmeas
  have hnull : ∀ x : EuclideanSpace ℝ (Fin d),
      μ (Prod.mk x ⁻¹' Set.diagonal (EuclideanSpace ℝ (Fin d))) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' Set.diagonal (EuclideanSpace ℝ (Fin d)) = {x} := by
      ext y
      simp [Set.mem_diagonal_iff, eq_comm]
    rw [hpre]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) {x} =
        0 := MeasureTheory.measure_singleton x
    have hres : (MeasureTheory.volume.restrict Ω) {x} = 0 :=
      nonpos_iff_eq_zero.mp ((MeasureTheory.Measure.restrict_le_self {x}).trans_eq hvol)
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ hres
  simp only [hnull, MeasureTheory.lintegral_zero] at hmeas
  rw [MeasureTheory.ae_iff]
  simpa using hmeas

private lemma continuous_gmqKernel_pair {d : ℕ} (k : ℕ) (ε β : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gmqKernel k ε β p.1 p.2 := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ gmqKernel k ε β p.1 p.2) =
        fun p ↦ (1 + (ε * ‖p.1 - p.2‖) ^ (2 * k)) ^ β := by
    ext p
    rw [gmqKernel_def, gmqPhi_def]
  rw [heq]
  refine Continuous.rpow_const ?_ fun p ↦ Or.inl ?_
  · exact continuous_const.add
      ((continuous_const.mul (continuous_fst.sub continuous_snd).norm).pow (2 * k))
  · have hpow : 0 ≤ (ε * ‖p.1 - p.2‖) ^ (2 * k) := by
      rw [mul_comm 2 k, pow_mul]
      exact sq_nonneg _
    linarith

private lemma continuous_gmqMatrix_det {d n : ℕ} (k : ℕ) (ε β : ℝ) :
    Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gmqMatrix k ε β x).det := by
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ gmqMatrix k ε β x i j) =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ gmqKernel k ε β p.1 p.2) ∘
        fun x ↦ (x i, x j) := by
    ext x
    rw [Function.comp_apply, gmqMatrix_apply]
  rw [heq]
  exact (continuous_gmqKernel_pair k ε β).comp ((continuous_apply i).prodMk (continuous_apply j))

private lemma continuous_gmqAugMatrix_det {d m : ℕ} (k : ℕ) (ε β : ℝ) :
    Continuous fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      (gmqAugMatrix k ε β p.1 p.2).det := by
  have heq :
      (fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        (gmqAugMatrix k ε β p.1 p.2).det) =
      fun p ↦ (gmqMatrix k ε β (Fin.snoc p.1 p.2)).det := by
    ext p
    rw [gmqAugMatrix_def]
  rw [heq]
  refine (continuous_gmqMatrix_det k ε β).comp (continuous_pi fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

private lemma isOpen_injective_and_det_gmqMatrix_ne_zero {d m : ℕ} (k : ℕ) (ε β : ℝ) :
    IsOpen {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      Function.Injective x ∧ (gmqMatrix k ε β x).det ≠ 0} := by
  have h1 : IsOpen {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | Function.Injective x} := by
    have heq : {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | Function.Injective x} =
        ⋂ (i : Fin (m + 1)), ⋂ (j : Fin (m + 1)),
          if i = j then Set.univ else {x | x i ≠ x j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun hx i j ↦ ?_, fun hx i j hij ↦ ?_⟩
      · split_ifs with hij
        · trivial
        · exact hx.ne hij
      · by_contra hne
        have h := hx i j
        simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h hij
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs
    · exact isOpen_univ
    · change IsOpen ((fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) ⁻¹'
        (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ)
      exact isClosed_diagonal.isOpen_compl.preimage
        ((continuous_apply i).prodMk (continuous_apply j))
  have h2 : IsOpen {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      (gmqMatrix k ε β x).det ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage (continuous_gmqMatrix_det k ε β)
  exact h1.inter h2

private lemma withDensity_setOf_gmqAugMatrix_det_eq_zero {d m k : ℕ} {ε β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hε : 0 < ε) (hβ : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hx_inj : Function.Injective x) (hx_det : (gmqMatrix k ε β x).det ≠ 0) :
    ((MeasureTheory.volume.restrict Ω).withDensity fun z ↦ ENNReal.ofReal (σ z))
      {z | (gmqAugMatrix k ε β x z).det = 0} = 0 := by
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      {z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0} = 0 :=
    volume_setOf_gmqAugMatrix_det_eq_zero hd hk hε hβ hβ_notNat hΩ_open hΩ_conn hx_inj hx_det
  have hres1 : (MeasureTheory.volume.restrict Ω)
      {z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0} = 0 :=
    nonpos_iff_eq_zero.mp ((MeasureTheory.Measure.restrict_le_self _).trans_eq hvol)
  have hres2 : (MeasureTheory.volume.restrict Ω) Ωᶜ = 0 := by
    rw [MeasureTheory.Measure.restrict_apply hΩ_open.measurableSet.compl]
    simp
  have hsub : {z | (gmqAugMatrix k ε β x z).det = 0} ⊆
      {z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0} ∪ Ωᶜ := fun z hz ↦ by
    by_cases hzΩ : z ∈ Ω
    · exact Or.inl ⟨hzΩ, hz⟩
    · exact Or.inr hzΩ
  have hres : (MeasureTheory.volume.restrict Ω) {z | (gmqAugMatrix k ε β x z).det = 0} = 0 :=
    MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hres1 hres2)
  exact MeasureTheory.withDensity_absolutelyContinuous _ _ hres

private lemma injective_snoc_of_ne {α : Type*} {n : ℕ} {x : Fin n → α} {z : α}
    (hx : Function.Injective x) (hne : ∀ i : Fin n, x i ≠ z) :
    Function.Injective (Fin.snoc (α := fun _ ↦ α) x z) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact False.elim (hne j hab.symm)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact False.elim (hne i hab)
    | cast j =>
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hx hab)

/-- Given i.i.d. random points `(X i)_{i : ℕ}` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with
probability density `σ` supported on an open preconnected set `Ω` (`∀ x ∈ Ω, 0 ≤ σ x`,
`IntegrableOn σ Ω volume`, `∫ x in Ω, σ x = 1`), and GMQ parameters `1 ≤ k`, `0 < ε`, and
`0 < β` with `β ∉ ℕ`, for every `n : ℕ` the first `n` points `fun i : Fin n ↦ X i.val ω` are
almost surely pairwise distinct and their GMQ interpolation matrix has nonzero determinant almost
surely. -/
theorem ae_injective_and_det_gmqMatrix_ne_zero {d k : ℕ} {ε β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P : MeasureTheory.Measure Ω'}
    {X : ℕ → Ω' → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hε : 0 < ε) (hβ : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ Ω MeasureTheory.volume)
    (hσ_prob : (∫ x in Ω, σ x) = 1)
    (hX_law : ∀ i : ℕ,
      ProbabilityTheory.HasLaw (X i)
        ((MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) P)
    (hX_indep : ProbabilityTheory.iIndepFun X P) :
    ∀ n : ℕ,
      ∀ᵐ ω ∂P,
        Function.Injective (fun i : Fin n ↦ X i.val ω) ∧
          (gmqMatrix k ε β (fun i : Fin n ↦ X i.val ω)).det ≠ 0 := by
  let μ := (MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ :=
    isProbabilityMeasure_restrict_withDensity hΩ_open hσ_nonneg hσ_int hσ_prob
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  intro n
  induction n with
  | zero =>
    refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
    · intro i _
      exact Fin.elim0 i
    · rw [Matrix.det_fin_zero]
      exact one_ne_zero
  | succ n ih =>
    rcases n with _ | m
    · refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
      · intro i j _
        exact (Fin.eq_zero i).trans (Fin.eq_zero j).symm
      · rw [gmqMatrix_one_det hk]
        exact one_ne_zero
    · have hdistinct : ∀ᵐ ω ∂P, ∀ i : Fin (m + 1), X i.val ω ≠ X (m + 1) ω :=
        MeasureTheory.ae_all_iff.mpr fun i ↦
          ae_ne_of_indepFun hd hμ_prob hX_law hX_indep (Nat.ne_of_lt i.isLt)
      let Y : Ω' → Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X i.val ω
      have hY_law : ProbabilityTheory.HasLaw Y (MeasureTheory.Measure.pi fun _ ↦ μ) P :=
        (hX_indep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX_law i.val
      have hYZ_indep : ProbabilityTheory.IndepFun Y (X (m + 1)) P := by
        have hind := hX_indep.indepFun_finset₀ (Finset.range (m + 1)) {m + 1}
          (Finset.disjoint_singleton_right.mpr (by simp))
          fun i ↦ (hX_law i).aemeasurable
        let φ : (↑(Finset.range (m + 1)) → EuclideanSpace ℝ (Fin d)) →
            (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
          fun f i ↦ f ⟨i.val, Finset.mem_range.mpr i.isLt⟩
        let ψ : (↑({m + 1} : Finset ℕ) → EuclideanSpace ℝ (Fin d)) →
            EuclideanSpace ℝ (Fin d) :=
          fun g ↦ g ⟨m + 1, Finset.mem_singleton_self (m + 1)⟩
        have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
        have hψ : Measurable ψ := measurable_pi_apply _
        exact hind.comp hφ hψ
      have hprod_law : ProbabilityTheory.HasLaw (fun ω ↦ (Y ω, X (m + 1) ω))
          ((MeasureTheory.Measure.pi fun _ ↦ μ).prod μ) P :=
        hYZ_indep.hasLaw_prod hY_law (hX_law (m + 1))
      let Bad : Set ((Fin (m + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
        {p | (gmqAugMatrix k ε β p.1 p.2).det = 0}
      have hBad_meas : MeasurableSet Bad :=
        (isClosed_singleton.preimage (continuous_gmqAugMatrix_det (m := m) k ε β)).measurableSet
      have hY_ae : ∀ᵐ x ∂(MeasureTheory.Measure.pi fun _ ↦ μ),
          Function.Injective x ∧ (gmqMatrix k ε β x).det ≠ 0 :=
        (hY_law.ae_iff
          (isOpen_injective_and_det_gmqMatrix_ne_zero (m := m) k ε β).measurableSet.mem).mp ih
      have haug_meas : P {ω | (gmqAugMatrix k ε β (Y ω) (X (m + 1) ω)).det = 0} = 0 := by
        rw [hprod_law.measure_eq hBad_meas, MeasureTheory.Measure.prod_apply hBad_meas]
        have hslice : ∀ᵐ x ∂(MeasureTheory.Measure.pi fun _ ↦ μ),
            μ (Prod.mk x ⁻¹' Bad) = 0 := by
          filter_upwards [hY_ae] with x ⟨hx_inj, hx_det⟩
          exact withDensity_setOf_gmqAugMatrix_det_eq_zero hd hk hε hβ hβ_notNat
            hΩ_open hΩ_conn hx_inj hx_det
        rw [MeasureTheory.lintegral_congr_ae hslice, MeasureTheory.lintegral_zero]
      have haug_ne : ∀ᵐ ω ∂P, (gmqAugMatrix k ε β (Y ω) (X (m + 1) ω)).det ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        simpa using haug_meas
      filter_upwards [ih, hdistinct, haug_ne] with ω ⟨hinj, _⟩ hne hdet
      have hsnoc : (fun i : Fin (m + 2) ↦ X i.val ω) =
          Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (Y ω) (X (m + 1) ω) := by
        ext i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp [Y]
      rw [hsnoc]
      refine ⟨injective_snoc_of_ne hinj hne, ?_⟩
      rwa [← gmqAugMatrix_def]

/-- Given i.i.d. random points `(X i)_{i : ℕ}` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with
probability density `σ` supported on an open preconnected set `Ω` (`∀ x ∈ Ω, 0 ≤ σ x`,
`IntegrableOn σ Ω volume`, `∫ x in Ω, σ x = 1`), and GMQ parameters `1 ≤ k`, `0 < ε`, and
`0 < β` with `β ∉ ℕ`, for every `n : ℕ` the first `n` points `fun i : Fin n ↦ X i.val ω` are
almost surely pairwise distinct and the GMQ interpolation matrix
`gmqMatrix k ε β (fun i : Fin n ↦ X i.val ω)` is almost surely nonsingular (`IsUnit`). -/
theorem ae_injective_and_isUnit_gmqMatrix {d k : ℕ} {ε β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P : MeasureTheory.Measure Ω'}
    {X : ℕ → Ω' → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hε : 0 < ε) (hβ : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hσ_nonneg : ∀ x ∈ Ω, 0 ≤ σ x)
    (hσ_int : MeasureTheory.IntegrableOn σ Ω MeasureTheory.volume)
    (hσ_prob : (∫ x in Ω, σ x) = 1)
    (hX_law : ∀ i : ℕ,
      ProbabilityTheory.HasLaw (X i)
        ((MeasureTheory.volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) P)
    (hX_indep : ProbabilityTheory.iIndepFun X P) :
    ∀ n : ℕ,
      ∀ᵐ ω ∂P,
        Function.Injective (fun i : Fin n ↦ X i.val ω) ∧
          IsUnit (gmqMatrix k ε β (fun i : Fin n ↦ X i.val ω)) := by
  intro n
  filter_upwards [ae_injective_and_det_gmqMatrix_ne_zero hd hk hε hβ hβ_notNat
    hΩ_open hΩ_conn hσ_nonneg hσ_int hσ_prob hX_law hX_indep n] with ω ⟨hinj, hdet⟩
  exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩

/-- Joint intended-domain consistency witness for
`Papers.arxiv_2404_10117.ae_injective_and_isUnit_gmqMatrix`:
on the open unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` with uniform density
`Real.pi⁻¹` and parameters `k = 2`, `ε = 1`, `β = 3 / 2`, all hypotheses hold simultaneously
and there exists an i.i.d. sequence whose GMQ interpolation matrices are almost surely
nonsingular with distinct nodes for every `n : ℕ`. -/
theorem gmqRandomSampling_intended_witness :
    (1 : ℝ) < (3 / 2 : ℝ) ∧ (∀ n : ℕ, (3 / 2 : ℝ) ≠ (n : ℝ)) ∧
      IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsPreconnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ _ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (0 : ℝ) ≤ Real.pi⁻¹) ∧
      MeasureTheory.IntegrableOn (fun _ ↦ Real.pi⁻¹ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) MeasureTheory.volume ∧
      (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Real.pi⁻¹) = 1 ∧
      ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P : @MeasureTheory.Measure Ω' mΩ')
        (X : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)),
        MeasureTheory.IsProbabilityMeasure P ∧
        (∀ i : ℕ, ProbabilityTheory.HasLaw (X i)
          ((MeasureTheory.volume.restrict
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).withDensity
            fun _ ↦ ENNReal.ofReal Real.pi⁻¹) P) ∧
        ProbabilityTheory.iIndepFun X P ∧
        ∀ n : ℕ,
          ∀ᵐ ω ∂P,
            Function.Injective (fun i : Fin n ↦ X i.val ω) ∧
              IsUnit (gmqMatrix 2 1 (3 / 2) (fun i : Fin n ↦ X i.val ω)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Real.pi⁻¹
  let μ := (MeasureTheory.volume.restrict Ω).withDensity fun _ ↦ ENNReal.ofReal Real.pi⁻¹
  have hβ_gt : (1 : ℝ) < (3 / 2 : ℝ) := by norm_num
  have hβ_notNat : ∀ n : ℕ, (3 / 2 : ℝ) ≠ (n : ℝ) := fun n h ↦ by
    have h2 : (3 : ℝ) = 2 * (n : ℝ) := by linarith
    have h2n : 3 = 2 * n := by exact_mod_cast h2
    omega
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_conn : IsPreconnected Ω := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have hσ_nonneg : ∀ _ ∈ Ω, 0 ≤ Real.pi⁻¹ := fun _ _ ↦ inv_nonneg.mpr Real.pi_pos.le
  have hvol_Ω : MeasureTheory.volume Ω = ENNReal.ofReal Real.pi := by
    dsimp only [Ω]
    rw [EuclideanSpace.volume_ball_fin_two]
    simp
  have hσ_int : MeasureTheory.IntegrableOn σ Ω MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (by rw [hvol_Ω]; exact ENNReal.ofReal_ne_top)
  have hσ_prob : (∫ _ in Ω, Real.pi⁻¹) = 1 := by
    rw [MeasureTheory.setIntegral_const]
    have hreal : (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).real Ω =
        Real.pi := by
      rw [MeasureTheory.measureReal_def, hvol_Ω, ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hreal, smul_eq_mul, mul_inv_cancel₀ Real.pi_ne_zero]
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ :=
    isProbabilityMeasure_restrict_withDensity hΩ_open hσ_nonneg hσ_int hσ_prob
  obtain ⟨Ω', mΩ', P, X, _, hX_law, hX_indep, hP⟩ := ProbabilityTheory.exists_iid ℕ μ
  refine ⟨hβ_gt, hβ_notNat, hΩ_open, hΩ_conn, hσ_nonneg, hσ_int, hσ_prob,
    Ω', mΩ', P, X, hP, hX_law, hX_indep, ?_⟩
  exact ae_injective_and_isUnit_gmqMatrix (by omega) (by omega) one_pos (by norm_num)
    hβ_notNat hΩ_open hΩ_conn hσ_nonneg hσ_int hσ_prob hX_law hX_indep

end Papers.arxiv_2404_10117
