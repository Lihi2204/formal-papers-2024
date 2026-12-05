module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.PointProcessAppendix

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Correlation Functions of Symmetric Particle Distributions (Remark 7.4)

Formalizes Remark 7.4 (`\label{rem:corr}`) of Padilla-Garza, Peilen, and Thoma
(`arXiv:2405.02625`, Section 7): if `N` particles in `Space d` have a symmetric joint
probability density `p` with respect to product Lebesgue measure, then the `k`-point correlation
functions of the unscaled configuration and of the zoomed-in `localPointProcess` are given by
normalized `(N - k)`-fold marginal integrals for `k ≤ N` and `0` for `k > N`.

## Main declarations

- `Papers.«arxiv-2405.02625».splitConfig`: embeds `(Fin k → Space d) × (Fin (N - k) → Space d)`
  into `Fin N → Space d` when `k ≤ N`.
- `Papers.«arxiv-2405.02625».symmetricCorrelation`: unscaled `k`-point correlation function
  `R_k(x₁, ..., x_k) = (N! / (N - k)!) ∫ p(x₁, ..., x_k, x_{k+1}, ..., x_N) dx_{k+1} ... dx_N`.
- `Papers.«arxiv-2405.02625».localPointProcessCorrelation`: zoomed-in `k`-point correlation
  function for `localPointProcess d xStar`.
- `Papers.«arxiv-2405.02625».symmetric_density_hasCorrelationFunctions`,
  `Papers.«arxiv-2405.02625».localPointProcess_hasCorrelationFunctions`: Remark 7.4.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`, Section 7, Remark 7.4
  `\label{rem:corr}`, eq. `\label{eq:corr_sym}`, and Section 6 Step 1 eq. `\label{eq:corrfunc}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Pointwise

namespace Papers.arxiv_2405_02625

section SymmetricCorrelations

variable {d : ℕ}

/-- Combines a `k`-particle prefix `X` and an `(N - k)`-particle suffix `Y` into an `N`-particle
configuration when `k ≤ N`. -/
def splitConfig {N k : ℕ} (hk : k ≤ N) (X : Fin k → Space d) (Y : Fin (N - k) → Space d) :
    Fin N → Space d :=
  (Fin.append X Y) ∘ (finCongr (Nat.add_sub_of_le hk)).symm

/-- Definitional formula for `splitConfig`. -/
theorem splitConfig_def {N k : ℕ} (hk : k ≤ N) (X : Fin k → Space d) (Y : Fin (N - k) → Space d) :
    splitConfig hk X Y = (Fin.append X Y) ∘ (finCongr (Nat.add_sub_of_le hk)).symm := rfl

/-- The `i`-th entry (`i : Fin k`) of `splitConfig hk X Y` is `X i`. -/
@[simp]
theorem splitConfig_left {N k : ℕ} (hk : k ≤ N) (X : Fin k → Space d)
    (Y : Fin (N - k) → Space d) (i : Fin k) :
    splitConfig hk X Y (Fin.castLE hk i) = X i := by
  simp only [splitConfig, Function.comp_apply]
  have hidx : (finCongr (Nat.add_sub_of_le hk)).symm (Fin.castLE hk i) =
      Fin.castAdd (N - k) i := by
    ext
    simp
  rw [hidx, Fin.append_left]

/-- Unscaled `k`-point correlation function of a symmetric `N`-particle probability density `p`
(Remark 7.4, eq. `\label{eq:corr_sym}`). -/
def symmetricCorrelation (N : ℕ) (p : (Fin N → Space d) → ℝ) (k : ℕ)
    (X : Fin k → Space d) : ℝ :=
  if hk : k ≤ N then
    ((N.factorial / (N - k).factorial : ℕ) : ℝ) *
      ∫ Y : Fin (N - k) → Space d, p (splitConfig hk X Y) ∂Measure.pi (fun _ ↦ volume)
  else 0

/-- Zoomed-in `k`-point correlation function of `localPointProcess d xStar` under a symmetric
`N`-particle probability density `p` (Section 6 Step 1, eq. `\label{eq:corrfunc}`). -/
def localPointProcessCorrelation (d N : ℕ) (xStar : Space d) (p : (Fin N → Space d) → ℝ)
    (k : ℕ) (Y : Fin k → Space d) : ℝ :=
  if hk : k ≤ N then
    ((N.factorial / (N - k).factorial : ℕ) : ℝ) * ((N : ℝ) ^ k)⁻¹ *
      ∫ Z : Fin (N - k) → Space d,
        p (splitConfig hk (fun i ↦ xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i) Z)
        ∂Measure.pi (fun _ ↦ volume)
  else 0

/-- Definitional formula for `localPointProcessCorrelation`. -/
theorem localPointProcessCorrelation_def (d N : ℕ) (xStar : Space d) (p : (Fin N → Space d) → ℝ)
    (k : ℕ) (Y : Fin k → Space d) :
    localPointProcessCorrelation d N xStar p k Y =
      if hk : k ≤ N then
        ((N.factorial / (N - k).factorial : ℕ) : ℝ) * ((N : ℝ) ^ k)⁻¹ *
          ∫ Z : Fin (N - k) → Space d,
            p (splitConfig hk (fun i ↦ xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i) Z)
            ∂Measure.pi (fun _ ↦ volume)
      else 0 := rfl

private lemma measurable_splitConfig {N k : ℕ} (hk : k ≤ N) :
    Measurable
      (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2) := by
  rw [measurable_pi_iff]
  intro j
  simp only [splitConfig, Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) ((finCongr (Nat.add_sub_of_le hk)).symm j)
  · simp only [Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

private lemma measurePreserving_splitConfig {N k : ℕ} (hk : k ≤ N) :
    MeasurePreserving
      (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2)
      ((Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).prod
        (Measure.pi (fun _ : Fin (N - k) ↦ (volume : Measure (Space d)))))
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))) := by
  refine ⟨measurable_splitConfig hk, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_splitConfig hk) (MeasurableSet.univ_pi hs)]
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hpre : (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2) ⁻¹'
      (Set.pi Set.univ s) =
      (Set.pi Set.univ fun i : Fin k ↦ s (e (Sum.inl i))) ×ˢ
        (Set.pi Set.univ fun i : Fin (N - k) ↦ s (e (Sum.inr i))) := by
    ext ⟨X, Y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      splitConfig, Function.comp_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := h (finCongr (Nat.add_sub_of_le hk) (Fin.castAdd (N - k) i))
        simpa using h1
      · have h2 := h (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k i))
        simpa using h2
    · rintro ⟨h1, h2⟩ j
      have hm : finCongr (Nat.add_sub_of_le hk) ((finCongr (Nat.add_sub_of_le hk)).symm j) = j :=
        Equiv.apply_symm_apply _ j
      cases h : (finCongr (Nat.add_sub_of_le hk)).symm j using Fin.addCases with
      | left i =>
        rw [h] at hm
        simp only [Fin.append_left, ← hm]
        exact h1 i
      | right i =>
        rw [h] at hm
        simp only [Fin.append_right, ← hm]
        exact h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Fintype.prod_sum_type fun x : Fin k ⊕ Fin (N - k) ↦ (volume : Measure (Space d)) (s (e x)),
    Equiv.prod_comp e fun i : Fin N ↦ (volume : Measure (Space d)) (s i)]

private lemma lintegral_finset_sum_measures {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma integrable_finset_sum_measures {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measures {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    (∫ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measures s μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_subset_prod_eq_castLE {N : ℕ} {p : (Fin N → Space d) → ℝ}
    (hp_symm : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → Space d), p (X ∘ σ) = p X)
    {u : Space d → ℝ}
    {s : Finset (Fin N)} {k : ℕ} (hs : s.card = k) (hk : k ≤ N) :
    (∫ X : Fin N → Space d, (∏ i ∈ s, u (X i)) * p X ∂Measure.pi (fun _ ↦ volume)) =
      ∫ X : Fin N → Space d, (∏ j : Fin k, u (X (Fin.castLE hk j))) * p X
        ∂Measure.pi (fun _ ↦ volume) := by
  let f₁ : Fin k ≃ (s : Set (Fin N)) := (s.orderIsoOfFin hs).toEquiv
  let f₂ : Fin k ≃ Set.range (Fin.castLE hk) :=
    Equiv.ofInjective (Fin.castLE hk) (Fin.castLE_injective hk)
  let g_range : (s : Set (Fin N)) ≃ Set.range (Fin.castLE hk) := f₁.symm.trans f₂
  have hcard_compl : Fintype.card ((s : Set (Fin N))ᶜ : Set (Fin N)) =
      Fintype.card ((Set.range (Fin.castLE hk))ᶜ : Set (Fin N)) := by
    simp only [Fintype.card_compl_set]
    have h1 : Fintype.card (s : Set (Fin N)) = k := by simpa using hs
    have h2 : Fintype.card (Set.range (Fin.castLE hk)) = k :=
      (Fintype.card_congr f₂).symm.trans (Fintype.card_fin k)
    rw [h1, h2]
  let g_compl : ((s : Set (Fin N))ᶜ : Set (Fin N)) ≃
      ((Set.range (Fin.castLE hk))ᶜ : Set (Fin N)) :=
    Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.Set.sumCompl (s : Set (Fin N))).symm.trans
      ((Equiv.sumCongr g_range g_compl).trans (Equiv.Set.sumCompl (Set.range (Fin.castLE hk))))
  have hσ_apply : ∀ j : Fin k, σ (s.orderIsoOfFin hs j : Fin N) = Fin.castLE hk j := by
    intro j
    have hmem : (s.orderIsoOfFin hs j : Fin N) ∈ (s : Set (Fin N)) := (s.orderIsoOfFin hs j).2
    simp only [σ, Equiv.trans_apply]
    have hleft : (Equiv.Set.sumCompl (s : Set (Fin N))).symm (s.orderIsoOfFin hs j : Fin N) =
        Sum.inl (s.orderIsoOfFin hs j) :=
      Equiv.Set.sumCompl_symm_apply_of_mem hmem
    rw [hleft, Equiv.sumCongr_apply, Sum.map_inl]
    have hf1 : f₁.symm (s.orderIsoOfFin hs j) = j := by
      apply f₁.injective
      simp [f₁]
    simp only [g_range, Equiv.trans_apply, hf1, Equiv.Set.sumCompl_apply_inl]
    rfl
  let e_pi : (Fin N → Space d) ≃ᵐ (Fin N → Space d) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ Space d) σ.symm
  have he_apply : ∀ X : Fin N → Space d, e_pi X = X ∘ σ := by
    intro X
    funext i
    simp [e_pi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmp : MeasurePreserving e_pi
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d))))
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))) := by
    refine ⟨e_pi.measurable, ?_⟩
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [e_pi.measurableEmbedding.map_apply]
    have hpre : e_pi ⁻¹' (Set.pi Set.univ t) =
        Set.pi Set.univ fun i : Fin N ↦ t (σ.symm i) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, he_apply,
        Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ by simpa using h (σ i)⟩
    rw [hpre, Measure.pi_pi (fun _ : Fin N ↦ (volume : Measure (Space d)))
      (fun i : Fin N ↦ t (σ.symm i))]
    exact Equiv.prod_comp σ.symm fun i : Fin N ↦ (volume : Measure (Space d)) (t i)
  rw [← hmp.integral_comp e_pi.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  simp only [he_apply X, Function.comp_apply, hp_symm σ X]
  congr 1
  have hmap_univ : Finset.univ.map (s.orderEmbOfFin hs).toEmbedding = s := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem s hs j
    · intro hi
      exact ⟨(s.orderIsoOfFin hs).symm ⟨i, hi⟩, by
        change ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm ⟨i, hi⟩) : Fin N) = i
        simp⟩
  conv_lhs => rw [← hmap_univ, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hval : (s.orderEmbOfFin hs).toEmbedding j = (s.orderIsoOfFin hs j : Fin N) := rfl
  rw [hval, hσ_apply j]

private lemma laplace_symmetric_expansion {N : ℕ} {p : (Fin N → Space d) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ X, 0 ≤ p X)
    (hp_int : Integrable p (Measure.pi (fun _ ↦ volume)))
    (hp_prob : ∫ X : Fin N → Space d, p X ∂Measure.pi (fun _ ↦ volume) = 1)
    (hp_symm : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → Space d), p (X ∘ σ) = p X)
    {φ : Space d → Space d} (hφ : Measurable φ) (f : Space d → ℝ≥0) (hf : Continuous f) :
    pointProcessLaplace
      ((Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
        fun X ↦ ENNReal.ofReal (p X))
      (fun X : Fin N → Space d ↦ ∑ i : Fin N, Measure.dirac (φ (X i))) f =
    1 + ∑ k ∈ (Finset.range N).attach, ((k.1 + 1).factorial : ℝ)⁻¹ *
      (((N.factorial / (N - (k.1 + 1)).factorial : ℕ) : ℝ) *
        ∫ X : Fin (k.1 + 1) → Space d,
          (∏ j : Fin (k.1 + 1), (Real.exp (-(f (φ (X j)) : ℝ)) - 1)) *
            ∫ Y : Fin (N - (k.1 + 1)) → Space d,
              p (splitConfig (by have := Finset.mem_range.mp k.2; omega : k.1 + 1 ≤ N) X Y)
              ∂Measure.pi (fun _ ↦ volume)
          ∂Measure.pi (fun _ ↦ volume)) := by
  let μN : Measure (Fin N → Space d) := Measure.pi (fun _ ↦ volume)
  let PN : Measure (Fin N → Space d) := μN.withDensity fun X ↦ ENNReal.ofReal (p X)
  have hPN_prob : IsProbabilityMeasure PN := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hl : (∫⁻ X, ENNReal.ofReal (p X) ∂μN) = ENNReal.ofReal (∫ X, p X ∂μN) := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg)]
    rw [hl, hp_prob, ENNReal.ofReal_one]
  let u : Space d → ℝ := fun x ↦ Real.exp (-(f (φ x) : ℝ)) - 1
  have hu_meas : Measurable u := by unfold u; fun_prop
  have hu_bound : ∀ x : Space d, |u x| ≤ 1 := fun x ↦ by
    have hle1 : Real.exp (-(f (φ x) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (NNReal.coe_nonneg _))
    have hge0 : 0 ≤ Real.exp (-(f (φ x) : ℝ)) := (Real.exp_pos _).le
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith
  have hfin_lint : ∀ X : Fin N → Space d,
      (∫⁻ y : Space d, (f y : ℝ≥0∞)
        ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) ≠ ∞ := by
    intro X
    rw [lintegral_finset_sum_measures Finset.univ]
    refine ENNReal.sum_ne_top.mpr fun i _ ↦ ?_
    rw [lintegral_dirac' (φ (X i)) (by fun_prop : Measurable fun y : Space d ↦ (f y : ℝ≥0∞))]
    exact ENNReal.coe_ne_top
  rw [pointProcessLaplace_eq_integral_exp PN hf.measurable (ae_of_all _ hfin_lint)]
  have hintegrand_eq : ∀ X : Fin N → Space d,
      Real.exp (-∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) =
        ∏ i : Fin N, (1 + u (X i)) := by
    intro X
    have hint_sum : (∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) =
        ∑ i : Fin N, (f (φ (X i)) : ℝ) := by
      rw [integral_finset_sum_measures Finset.univ _ fun _ _ ↦ integrable_dirac (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_dirac' (fun y : Space d ↦ (f y : ℝ)) (φ (X i))
        (NNReal.continuous_coe.comp hf).stronglyMeasurable]
    rw [hint_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [u]
  have hprod_expand : ∀ X : Fin N → Space d,
      (∏ i : Fin N, (1 + u (X i))) =
        1 + ∑ k ∈ Finset.Icc 1 N, ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, u (X i) := by
    intro X
    rw [Finset.prod_one_add]
    have hpart : (Finset.univ : Finset (Fin N)).powerset =
        (Finset.range (N + 1)).biUnion (fun k ↦ (Finset.univ : Finset (Fin N)).powersetCard k) := by
      ext s
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ), trivial, rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · rw [Finset.sum_range_succ']
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
      rw [add_comm]
      congr 1
      have himg : Finset.Icc 1 N = Finset.image (· + 1) (Finset.range N) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ hab ?_
      rw [Finset.mem_powersetCard] at hs1 hs2
      exact hs1.2.symm.trans hs2.2
  have hPN_int : (∫ X : Fin N → Space d,
        Real.exp (-∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) ∂PN) =
      ∫ X : Fin N → Space d, (∏ i : Fin N, (1 + u (X i))) * p X ∂μN := by
    have hmeas_lhs : Measurable (fun X : Fin N → Space d ↦
        Real.exp (-∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i))))) := by
      simp_rw [hintegrand_eq]
      exact Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.add (hu_meas.comp (measurable_pi_apply i))
    have hmeas_rhs : Measurable (fun X : Fin N → Space d ↦
        (∏ i : Fin N, (1 + u (X i))) * p X) := by
      refine Measurable.mul ?_ hp_meas
      exact Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.add (hu_meas.comp (measurable_pi_apply i))
    have hnonneg_lhs : ∀ X : Fin N → Space d,
        0 ≤ Real.exp (-∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) :=
      fun _ ↦ (Real.exp_pos _).le
    have hnonneg_rhs : ∀ X : Fin N → Space d, 0 ≤ (∏ i : Fin N, (1 + u (X i))) * p X := by
      intro X
      rw [← hintegrand_eq X]
      exact mul_nonneg (hnonneg_lhs X) (hp_nonneg X)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_lhs) hmeas_lhs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_rhs) hmeas_rhs.aestronglyMeasurable]
    congr 1
    change ∫⁻ a : Fin N → Space d,
      ENNReal.ofReal (Real.exp (-∫ y : Space d, (f y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (a i)))))
      ∂(μN.withDensity (ENNReal.ofReal ∘ p)) = _
    rw [lintegral_withDensity_eq_lintegral_mul μN (ENNReal.measurable_ofReal.comp hp_meas)
      hmeas_lhs.ennreal_ofReal]
    refine lintegral_congr fun X ↦ ?_
    simp only [Pi.mul_apply, Function.comp_apply, hintegrand_eq X]
    rw [← ENNReal.ofReal_mul (hp_nonneg X), mul_comm]
  rw [hPN_int]
  have hterm_int (s : Finset (Fin N)) :
      Integrable (fun X : Fin N → Space d ↦ (∏ i ∈ s, u (X i)) * p X) μN := by
    refine hp_int.bdd_mul (c := 1) ?_ (ae_of_all _ fun X ↦ ?_)
    · exact (Finset.measurable_prod s fun i _ ↦
        hu_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hu_bound (X i))
  have hswap : (∫ X : Fin N → Space d, (∏ i : Fin N, (1 + u (X i))) * p X ∂μN) =
      1 + ∑ k ∈ Finset.Icc 1 N, ∑ s ∈ Finset.univ.powersetCard k,
        ∫ X : Fin N → Space d, (∏ i ∈ s, u (X i)) * p X ∂μN := by
    have hrew : (fun X : Fin N → Space d ↦ (∏ i : Fin N, (1 + u (X i))) * p X) =
        fun X ↦ p X + ∑ k ∈ Finset.Icc 1 N, ∑ s ∈ Finset.univ.powersetCard k,
          (∏ i ∈ s, u (X i)) * p X := by
      ext X
      rw [hprod_expand X, add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hrew, integral_add hp_int, hp_prob]
    · congr 1
      rw [integral_finset_sum_fn]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact integral_finset_sum_fn _ _ _ fun s _ ↦ hterm_int s
      · intro k _
        exact integrable_finset_sum_fn _ _ _ fun s _ ↦ hterm_int s
    · exact integrable_finset_sum_fn _ _ _ fun k _ ↦
        integrable_finset_sum_fn _ _ _ fun s _ ↦ hterm_int s
  have himg_attach : Finset.Icc 1 N =
      Finset.image (fun k : {x // x ∈ Finset.range N} ↦ k.1 + 1) (Finset.range N).attach := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_attach, Finset.mem_range,
      true_and, Subtype.exists]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hswap, himg_attach, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (Nat.add_right_cancel h))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : k.1 + 1 ≤ N := by have := Finset.mem_range.mp k.2; omega
  have hinner_eq : (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (k.1 + 1),
        ∫ X : Fin N → Space d, (∏ i ∈ s, u (X i)) * p X ∂μN) =
      (N.choose (k.1 + 1) : ℝ) *
        ∫ X : Fin N → Space d, (∏ j : Fin (k.1 + 1), u (X (Fin.castLE hk_le j))) * p X ∂μN := by
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (k.1 + 1),
        (∫ X : Fin N → Space d, (∏ i ∈ s, u (X i)) * p X ∂μN) =
          ∫ X : Fin N → Space d, (∏ j : Fin (k.1 + 1), u (X (Fin.castLE hk_le j))) * p X ∂μN := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      exact integral_subset_prod_eq_castLE hp_symm hs.2 hk_le
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner_eq]
  have hchoose : (N.choose (k.1 + 1) : ℝ) =
      ((k.1 + 1).factorial : ℝ)⁻¹ * ((N.factorial / (N - (k.1 + 1)).factorial : ℕ) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hk_le
    have hdiv : N.factorial / (N - (k.1 + 1)).factorial =
        N.choose (k.1 + 1) * (k.1 + 1).factorial := by
      have hpos : 0 < (N - (k.1 + 1)).factorial := Nat.factorial_pos _
      rw [← hnat, Nat.mul_div_cancel _ hpos]
    rw [hdiv, Nat.cast_mul]
    have hfac_ne : ((k.1 + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne]
  rw [hchoose, mul_assoc]
  congr 2
  have hmp_split := measurePreserving_splitConfig (d := d) hk_le
  let g_prod : (Fin N → Space d) → ℝ := fun X ↦
    (∏ j : Fin (k.1 + 1), u (X (Fin.castLE hk_le j))) * p X
  have hmeas_prod : Measurable g_prod := by
    refine Measurable.mul ?_ hp_meas
    exact Finset.measurable_prod Finset.univ fun j _ ↦
      hu_meas.comp (measurable_pi_apply (Fin.castLE hk_le j))
  dsimp only [μN]
  rw [← hmp_split.map_eq, integral_map hmp_split.measurable.aemeasurable
    hmeas_prod.aestronglyMeasurable]
  have hcomp_prod : Integrable
      (fun q : (Fin (k.1 + 1) → Space d) × (Fin (N - (k.1 + 1)) → Space d) ↦
        (∏ j : Fin (k.1 + 1), u (q.1 j)) * p (splitConfig hk_le q.1 q.2))
      ((Measure.pi (fun _ : Fin (k.1 + 1) ↦ (volume : Measure (Space d)))).prod
        (Measure.pi (fun _ : Fin (N - (k.1 + 1)) ↦ (volume : Measure (Space d))))) := by
    have hcomp0 := hmp_split.integrable_comp_of_integrable
      (hterm_int (Finset.univ.map (Fin.castLEOrderEmb hk_le).toEmbedding))
    refine hcomp0.congr (ae_of_all _ fun q ↦ ?_)
    simp [Function.comp_apply, Finset.prod_map]
  dsimp only [g_prod]
  simp_rw [splitConfig_left]
  rw [integral_prod _ hcomp_prod]
  refine integral_congr_ae (G := ℝ) (ae_of_all _ fun X ↦ ?_)
  simp only [← smul_eq_mul]
  rw [integral_smul]

/-- Remark 7.4 (`\label{rem:corr}`): if `N` particles have a symmetric probability density `p`
with respect to product Lebesgue measure, then the unscaled point process
`X ↦ ∑ i, δ_{X i}` has `k`-point correlation functions `symmetricCorrelation N p`. -/
theorem symmetric_density_hasCorrelationFunctions {N : ℕ} {p : (Fin N → Space d) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ X, 0 ≤ p X)
    (hp_int : Integrable p (Measure.pi (fun _ ↦ volume)))
    (hp_prob : ∫ X : Fin N → Space d, p X ∂Measure.pi (fun _ ↦ volume) = 1)
    (hp_symm : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → Space d), p (X ∘ σ) = p X) :
    HasCorrelationFunctions
      ((Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
        fun X ↦ ENNReal.ofReal (p X))
      (fun X : Fin N → Space d ↦ ∑ i : Fin N, Measure.dirac (X i))
      (symmetricCorrelation N p) := by
  refine
    { measurable := Finset.measurable_sum Finset.univ fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
      nonneg := by
        intro k X
        unfold symmetricCorrelation
        split_ifs with hk
        · exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun Y ↦ hp_nonneg _)
        · exact le_rfl
      locallyIntegrable := by
        intro k
        unfold symmetricCorrelation
        split_ifs with hk
        · have hcomp := (measurePreserving_splitConfig hk).integrable_comp_of_integrable hp_int
          exact (hcomp.integral_prod_left.const_mul _).locallyIntegrable
        · exact locallyIntegrable_const 0
      laplace_eq := fun f hf _ ↦ ?_ }
  have hvanish : ∀ k : ℕ, N < k + 1 →
      ((k + 1).factorial : ℝ)⁻¹ *
        ∫ X : Fin (k + 1) → Space d,
          (∏ i : Fin (k + 1), (Real.exp (-(f (X i) : ℝ)) - 1)) * symmetricCorrelation N p (k + 1) X
            ∂Measure.pi (fun _ ↦ volume) = 0 := by
    intro k hk
    have hnot : ¬(k + 1 ≤ N) := not_le.mpr hk
    simp [symmetricCorrelation, hnot]
  refine ⟨summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_range, not_lt] at hk
    exact hvanish k (by omega)
  · have hφ_id : (fun X : Fin N → Space d ↦ ∑ i : Fin N, Measure.dirac (X i)) =
        fun X : Fin N → Space d ↦ ∑ i : Fin N, Measure.dirac (id (X i)) := rfl
    rw [hφ_id,
      laplace_symmetric_expansion hp_meas hp_nonneg hp_int hp_prob hp_symm measurable_id f hf,
      tsum_eq_sum (s := Finset.range N) fun k hk ↦ hvanish k (by
        rw [Finset.mem_range, not_lt] at hk; omega),
      ← Finset.sum_attach (Finset.range N)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 + 1 ≤ N := by have := Finset.mem_range.mp k.2; omega
    congr 1
    unfold symmetricCorrelation
    simp only [hk_le, ↓reduceDIte, id_eq]
    simp_rw [← smul_eq_mul]
    rw [← integral_smul]
    refine integral_congr_ae (G := ℝ) (ae_of_all _ fun X ↦ ?_)
    dsimp only
    simp only [smul_eq_mul]
    ring

private def affineZoomEquiv (d N : ℕ) (hN : 1 ≤ N) (xStar : Space d) : Space d ≃ᵐ Space d :=
  let r : ℝ := (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  (Homeomorph.smulOfNeZero r hr_pos.ne').toMeasurableEquiv.trans
    (Homeomorph.addLeft xStar).toMeasurableEquiv

private lemma affineZoomEquiv_apply (d N : ℕ) (hN : 1 ≤ N) (xStar y : Space d) :
    affineZoomEquiv d N hN xStar y = xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • y :=
  rfl

private lemma volume_map_affineZoomEquiv (d N : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (xStar : Space d) :
    (volume : Measure (Space d)).map (affineZoomEquiv d N hN xStar) =
      (N : ℝ≥0) • (volume : Measure (Space d)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hN_pos _
  refine Measure.ext fun s hs ↦ ?_
  rw [(affineZoomEquiv d N hN xStar).measurableEmbedding.map_apply, smul_apply, ENNReal.smul_def]
  have hpre : affineZoomEquiv d N hN xStar ⁻¹' s =
      (fun y : Space d ↦ r • y) ⁻¹' ((fun z : Space d ↦ xStar + z) ⁻¹' s) := rfl
  have hsmul_pre : (fun y : Space d ↦ r • y) ⁻¹' ((fun z : Space d ↦ xStar + z) ⁻¹' s) =
      r⁻¹ • ((fun z : Space d ↦ xStar + z) ⁻¹' s) := by
    ext y
    simp only [Set.mem_preimage]
    exact ⟨fun hy ↦ ⟨r • y, hy, inv_smul_smul₀ hr_pos.ne' y⟩,
      by rintro ⟨z, hz, rfl⟩; simpa [smul_inv_smul₀ hr_pos.ne'] using hz⟩
  rw [hpre, hsmul_pre, Measure.addHaar_smul, measure_preimage_add]
  have hfinrank : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  rw [hfinrank, abs_of_pos (pow_pos (inv_pos.mpr hr_pos) d)]
  have hr_pow : (r⁻¹) ^ d = (N : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_neg hN_pos.le, neg_neg, ← Real.rpow_mul hN_pos.le]
    have hdiv : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hdiv, Real.rpow_one]
  rw [hr_pow, ENNReal.ofReal_natCast]
  rfl

private def affineZoomPiEquiv (d N k : ℕ) (hN : 1 ≤ N) (xStar : Space d) :
    (Fin k → Space d) ≃ᵐ (Fin k → Space d) :=
  MeasurableEquiv.piCongrRight fun _ : Fin k ↦ affineZoomEquiv d N hN xStar

private lemma volume_pi_map_affineZoomPiEquiv (d N k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (xStar : Space d) :
    (Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).map
        (affineZoomPiEquiv d N k hN xStar) =
      ((N : ℝ≥0) ^ k) •
        Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d))) := by
  have h1 : (Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).map
      (affineZoomPiEquiv d N k hN xStar) =
      Measure.pi (fun _ : Fin k ↦ (N : ℝ≥0) • (volume : Measure (Space d))) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [(affineZoomPiEquiv d N k hN xStar).measurableEmbedding.map_apply]
    have hpre : affineZoomPiEquiv d N k hN xStar ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ fun i : Fin k ↦ affineZoomEquiv d N hN xStar ⁻¹' s i := by
      ext Y
      simp [affineZoomPiEquiv, MeasurableEquiv.piCongrRight, Equiv.piCongrRight]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm := congrFun (congrArg DFunLike.coe (volume_map_affineZoomEquiv d N hN hd xStar)) (s i)
    rw [(affineZoomEquiv d N hN xStar).measurableEmbedding.map_apply] at hm
    exact hm
  have h2 : Measure.pi (fun _ : Fin k ↦ (N : ℝ≥0) • (volume : Measure (Space d))) =
      ((N : ℝ≥0) ^ k) •
        Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]
  exact h1.trans h2

/-- Remark 7.4 applied to the rescaled local point process `localPointProcess d xStar`:
when `1 ≤ N` and `1 ≤ d`, `localPointProcess d xStar` has `k`-point correlation functions
`localPointProcessCorrelation d N xStar p`. -/
theorem localPointProcess_hasCorrelationFunctions {N : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (xStar : Space d) {p : (Fin N → Space d) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ X, 0 ≤ p X)
    (hp_int : Integrable p (Measure.pi (fun _ ↦ volume)))
    (hp_prob : ∫ X : Fin N → Space d, p X ∂Measure.pi (fun _ ↦ volume) = 1)
    (hp_symm : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → Space d), p (X ∘ σ) = p X) :
    HasCorrelationFunctions
      ((Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
        fun X ↦ ENNReal.ofReal (p X))
      (localPointProcess d xStar)
      (localPointProcessCorrelation d N xStar p) := by
  let φ : Space d → Space d := fun x ↦ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x - xStar)
  have hφ_meas : Measurable φ := by unfold φ; fun_prop
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloc_eq : (localPointProcess d xStar : (Fin N → Space d) → Measure (Space d)) =
      fun X ↦ ∑ i : Fin N, Measure.dirac (φ (X i)) := by
    ext X; rfl
  rw [hloc_eq]
  refine
    { measurable := Finset.measurable_sum Finset.univ fun i _ ↦
        Measure.measurable_dirac.comp (hφ_meas.comp (measurable_pi_apply i))
      nonneg := by
        intro k Y
        unfold localPointProcessCorrelation
        split_ifs with hk
        · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
          exact integral_nonneg fun Z ↦ hp_nonneg _
        · exact le_rfl
      locallyIntegrable := by
        intro k
        unfold localPointProcessCorrelation
        split_ifs with hk
        · have hcomp1 := (measurePreserving_splitConfig hk).integrable_comp_of_integrable hp_int
          have hint_fst := hcomp1.integral_prod_left
          have hmap := volume_pi_map_affineZoomPiEquiv d N k hN hd xStar
          have hint_map : Integrable
              (fun X : Fin k → Space d ↦
                ∫ Z : Fin (N - k) → Space d, p (splitConfig hk X Z) ∂Measure.pi (fun _ ↦ volume))
              ((Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).map
                (affineZoomPiEquiv d N k hN xStar)) := by
            rw [hmap]
            exact hint_fst.smul_measure
              (μ := Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d))))
              ENNReal.coe_ne_top
          have hcomp2 :=
            (affineZoomPiEquiv d N k hN xStar).measurableEmbedding.integrable_map_iff.mp hint_map
          exact (hcomp2.const_mul _).locallyIntegrable
        · exact locallyIntegrable_const 0
      laplace_eq := fun f hf _ ↦ ?_ }
  have hvanish : ∀ k : ℕ, N < k + 1 →
      ((k + 1).factorial : ℝ)⁻¹ *
        ∫ Y : Fin (k + 1) → Space d,
          (∏ i : Fin (k + 1), (Real.exp (-(f (Y i) : ℝ)) - 1)) *
            localPointProcessCorrelation d N xStar p (k + 1) Y
            ∂Measure.pi (fun _ ↦ volume) = 0 := by
    intro k hk
    have hnot : ¬(k + 1 ≤ N) := not_le.mpr hk
    simp [localPointProcessCorrelation, hnot]
  refine ⟨summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_, ?_⟩
  · rw [Finset.mem_range, not_lt] at hk
    exact hvanish k (by omega)
  · rw [laplace_symmetric_expansion hp_meas hp_nonneg hp_int hp_prob hp_symm hφ_meas f hf,
      tsum_eq_sum (s := Finset.range N) fun k hk ↦ hvanish k (by
        rw [Finset.mem_range, not_lt] at hk; omega),
      ← Finset.sum_attach (Finset.range N)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.1 + 1 ≤ N := by have := Finset.mem_range.mp k.2; omega
    congr 1
    have hφψ : ∀ (Y : Fin (k.1 + 1) → Space d) (i : Fin (k.1 + 1)),
        φ (affineZoomPiEquiv d N (k.1 + 1) hN xStar Y i) = Y i := by
      intro Y i
      change (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) •
        ((xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i) - xStar) = Y i
      rw [add_sub_cancel_left, smul_smul, ← Real.rpow_add hN_pos, add_neg_cancel,
        Real.rpow_zero, one_smul]
    let G : (Fin (k.1 + 1) → Space d) → ℝ := fun X ↦
      (∏ j : Fin (k.1 + 1), (Real.exp (-(f (φ (X j)) : ℝ)) - 1)) *
        ∫ Z : Fin (N - (k.1 + 1)) → Space d,
          p (splitConfig hk_le X Z) ∂Measure.pi (fun _ ↦ volume)
    have hmap := volume_pi_map_affineZoomPiEquiv d N (k.1 + 1) hN hd xStar
    have hchange : (∫ Y : Fin (k.1 + 1) → Space d, G (affineZoomPiEquiv d N (k.1 + 1) hN xStar Y)
          ∂Measure.pi (fun _ ↦ volume)) =
        (N : ℝ) ^ (k.1 + 1) *
          ∫ X : Fin (k.1 + 1) → Space d, G X ∂Measure.pi (fun _ ↦ volume) := by
      rw [← (affineZoomPiEquiv d N (k.1 + 1) hN xStar).measurableEmbedding.integral_map, hmap,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_pow,
        NNReal.coe_natCast]
    have hpow_ne : ((N : ℝ) ^ (k.1 + 1)) ≠ 0 := pow_ne_zero _ hN_pos.ne'
    have hinv_eq : (∫ X : Fin (k.1 + 1) → Space d, G X ∂Measure.pi (fun _ ↦ volume)) =
        ((N : ℝ) ^ (k.1 + 1))⁻¹ *
          ∫ Y : Fin (k.1 + 1) → Space d, G (affineZoomPiEquiv d N (k.1 + 1) hN xStar Y)
            ∂Measure.pi (fun _ ↦ volume) := by
      rw [hchange, inv_mul_cancel_left₀ hpow_ne]
    rw [hinv_eq]
    unfold localPointProcessCorrelation
    simp only [hk_le, ↓reduceDIte]
    simp_rw [← smul_eq_mul]
    rw [← integral_smul, ← integral_smul]
    refine integral_congr_ae (G := ℝ) (ae_of_all _ fun Y ↦ ?_)
    dsimp only [G]
    simp_rw [hφψ]
    simp_rw [← smul_eq_mul]
    rw [← integral_smul, ← integral_smul, ← integral_smul, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (G := ℝ) (ae_of_all _ fun Z ↦ ?_)
    have haff : (affineZoomPiEquiv d N (k.1 + 1) hN xStar Y) =
        fun i ↦ xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • Y i := rfl
    rw [haff]
    simp only [smul_eq_mul]
    ring

end SymmetricCorrelations

end Papers.arxiv_2405_02625
