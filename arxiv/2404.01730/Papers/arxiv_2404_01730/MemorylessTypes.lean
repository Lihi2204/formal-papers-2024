module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.Defs
public import Papers.arxiv_2404_01730.KLAlignment
public import TauCeti.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Sanov

import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Memoryless Sources, Empirical Types, Product Tilting, and Tilted Typical Sets

Formalization of the Section 4 setup, Section 4.1 optimal memoryless RL alignment, Example 1
(ternary memoryless source on the probability simplex), Appendix B tilted typical sets, and
Appendix C $m$-grained distributions of Yang, Salamatian, Sun, Suresh, and Beirami
(arXiv:2404.01730v1).

## Main declarations

- `Papers.arxiv_2404_01730.InSimplexInterior.card_ge_two`,
  `Papers.arxiv_2404_01730.InSimplexInterior.existsUnique_argmax`,
  `Papers.arxiv_2404_01730.InSimplexInterior.existsUnique_argmin`
- `Papers.arxiv_2404_01730.pmfPi`, `Papers.arxiv_2404_01730.pmfPi_apply`,
  `Papers.arxiv_2404_01730.realCrossEntropy_pmfPi`,
  `Papers.arxiv_2404_01730.realKL_pmfPi`,
  `Papers.arxiv_2404_01730.mismatchedTilt_pmfPi`,
  `Papers.arxiv_2404_01730.solution_to_KL_RL_iid`,
  `Papers.arxiv_2404_01730.pure_kmax_isOptimalKLAligned_iid_of_ge`,
  `Papers.arxiv_2404_01730.solution_to_KL_RL_iid_all_budgets`
- `Papers.arxiv_2404_01730.seqType`, `Papers.arxiv_2404_01730.seqType_apply`,
  `Papers.arxiv_2404_01730.neg_log_pmfPi_div_eq_crossEntropy_seqType`,
  `Papers.arxiv_2404_01730.IsMGrained`,
  `Papers.arxiv_2404_01730.seqType_isMGrained`,
  `Papers.arxiv_2404_01730.exists_finset_isMGrained_card_le`
- `Papers.arxiv_2404_01730.ternaryRefPMF`, `Papers.arxiv_2404_01730.ternaryAlignPMF`,
  `Papers.arxiv_2404_01730.ternaryRefPMF_inSimplexInterior`,
  `Papers.arxiv_2404_01730.ternaryAlignPMF_inSimplexInterior`
- `Papers.arxiv_2404_01730.uniformPMF`, `Papers.arxiv_2404_01730.uniformTilt`,
  `Papers.arxiv_2404_01730.tiltedUpperSet`, `Papers.arxiv_2404_01730.tiltedLowerSet`,
  `Papers.arxiv_2404_01730.tiltedBandSet`,
  `Papers.arxiv_2404_01730.tiltedTypical_inclusions`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Assumption 1 & Assumption 2 (L467–477): `InSimplexInterior`, `pmfPi`.
  - Definition 6 (empirical type, L488–495): `seqType`, `seqType_apply`,
    `neg_log_pmfPi_div_eq_crossEntropy_seqType`.
  - Lemma 4 (L529–556): `realCrossEntropy_pmfPi`, `realKL_pmfPi`, `mismatchedTilt_pmfPi`,
    `solution_to_KL_RL_iid`, `pure_kmax_isOptimalKLAligned_iid_of_ge`,
    `solution_to_KL_RL_iid_all_budgets`.
  - Example 1 (ternary memoryless source, L569–571, Figure 1 L559–566): `ternaryRefPMF`,
    `ternaryAlignPMF`, `ternaryRefPMF_inSimplexInterior`, `ternaryAlignPMF_inSimplexInterior`.
  - Eqs. (41)–(43) (L1199–1219): `uniformPMF`, `uniformTilt`, `tiltedUpperSet`,
    `tiltedLowerSet`, `tiltedBandSet`, `tiltedTypical_inclusions`.
  - Definition 8 ($m$-grained distribution, L1437–1439): `IsMGrained`, `seqType_isMGrained`,
    `exists_finset_isMGrained_card_le`.

## Formalization notes

- In Lemma 4 (`main.tex:546`), $\alpha(\delta)$ is written as solving
  $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$, which requires
  $0 \le \delta < -\log p(k_{\max})$ (since $\sup_{\alpha \ge 0} D_{\mathrm{KL}}(T(q, p, \alpha)
  \Vert p) = -\log p(k_{\max})$); furthermore, $T(q, p, \alpha(\delta))$ lies in the open
  probability simplex ($0 < \phi_\delta(k)$ for all $k$), though distinctness of coordinates
  ($\phi_\delta(k) \ne \phi_\delta(k')$) need not hold at isolated collision tilts. Both facts
  are formalized in `solution_to_KL_RL_iid`, `solution_to_KL_RL_iid_all_budgets`, and
  `FormalizationNotes.lean`.
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 1. Simplex interior $\mathcal{S}^K_\zeta$ (Assumptions 1 and 2) -/

section SimplexInterior

/-- Any distribution in $\mathcal{S}^K_\zeta$ has full support (`p k ≠ 0` for all `k`). -/
lemma InSimplexInterior.apply_ne_zero {K : ℕ} {ζ : ℝ} {p : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (k : Fin K) : p k ≠ 0 := by
  intro h0
  have hgt := hp.prob_gt k
  simp [h0] at hgt
  linarith [hp.zeta_pos]

/-- Any distribution in $\mathcal{S}^K_\zeta$ has strictly positive real coordinates. -/
lemma InSimplexInterior.apply_toReal_pos {K : ℕ} {ζ : ℝ} {p : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (k : Fin K) : 0 < (p k).toReal :=
  lt_trans hp.zeta_pos (hp.prob_gt k)

/-- Any distribution in $\mathcal{S}^K_\zeta$ satisfies $p(k) < 1$ when $2 \le K$. -/
lemma InSimplexInterior.apply_toReal_lt_one {K : ℕ} (hK : 2 ≤ K) {ζ : ℝ} {p : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (k : Fin K) : (p k).toReal < 1 := by
  have hsum := p.sum_toReal_eq_one
  have hex : ∃ k' : Fin K, k' ≠ k := by
    have : 1 < Fintype.card (Fin K) := by simp; omega
    obtain ⟨k₁, k₂, hne⟩ := Fintype.exists_pair_of_one_lt_card this
    by_cases h1 : k₁ = k
    · exact ⟨k₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨k₁, h1⟩
  obtain ⟨k', hk'⟩ := hex
  have hle : (p k).toReal + (p k').toReal ≤ ∑ j : Fin K, (p j).toReal := by
    have hsub : ({k, k'} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ j ∈ ({k, k'} : Finset (Fin K)), (p j).toReal ≤
        ∑ j : Fin K, (p j).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    rwa [Finset.sum_pair hk'.symm] at hsum_pair
  linarith [hp.apply_toReal_pos k']

/-- Every distribution in $\mathcal{S}^K_\zeta$ has a unique maximum coordinate when $1 \le K$. -/
lemma InSimplexInterior.existsUnique_argmax {K : ℕ} [NeZero K] {ζ : ℝ} {p : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) :
    ∃! kmax : Fin K, ∀ k : Fin K, k ≠ kmax → (p k).toReal < (p kmax).toReal := by
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin K ↦ (p k).toReal)
    Finset.univ_nonempty
  refine ⟨kmax, fun k hk ↦ ?_, fun k₁ hk₁ ↦ ?_⟩
  · have hle := hkmax k (Finset.mem_univ k)
    refine lt_of_le_of_ne hle fun heq ↦ hp.pairwise_ne k kmax hk ?_
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top k) (p.apply_ne_top kmax)).mp heq
  · by_contra hne
    have h1 := hk₁ kmax (Ne.symm hne)
    have h2 := hkmax k₁ (Finset.mem_univ k₁)
    linarith

/-- Every distribution in $\mathcal{S}^K_\zeta$ has a unique minimum coordinate when $1 \le K$. -/
lemma InSimplexInterior.existsUnique_argmin {K : ℕ} [NeZero K] {ζ : ℝ} {p : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) :
    ∃! kmin : Fin K, ∀ k : Fin K, k ≠ kmin → (p kmin).toReal < (p k).toReal := by
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ (fun k : Fin K ↦ (p k).toReal)
    Finset.univ_nonempty
  refine ⟨kmin, fun k hk ↦ ?_, fun k₁ hk₁ ↦ ?_⟩
  · have hle := hkmin k (Finset.mem_univ k)
    refine lt_of_le_of_ne hle fun heq ↦ hp.pairwise_ne kmin k (Ne.symm hk) ?_
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top kmin) (p.apply_ne_top k)).mp heq
  · by_contra hne
    have h1 := hk₁ kmin (Ne.symm hne)
    have h2 := hkmin k₁ (Finset.mem_univ k₁)
    linarith

end SimplexInterior

/-! ### 2. Product distributions $p^{\otimes m}$, product KL/cross-entropy, and Lemma 4 -/

section ProductDistribution

variable {Y : Type*} [Fintype Y]

private lemma pmfPi_weights_sum_one (m : ℕ) (p : PMF Y) :
    ∑ y : Fin m → Y, ∏ i : Fin m, p (y i) = 1 := by
  rw [← Fintype.prod_sum]
  have h1 : ∑ j : Y, p j = 1 := by simpa using p.tsum_coe
  simp [h1]

/-- The $m$-fold independent product distribution $p^{\otimes m}$ on sequences `Fin m → Y`. -/
noncomputable def pmfPi (m : ℕ) (p : PMF Y) : PMF (Fin m → Y) :=
  PMF.ofFintype (fun y : Fin m → Y ↦ ∏ i : Fin m, p (y i)) (pmfPi_weights_sum_one m p)

/-- Pointwise evaluation of `pmfPi m p` in $\mathbb{R}_{\ge 0}^\infty$. -/
@[simp, grind =]
lemma pmfPi_apply (m : ℕ) (p : PMF Y) (y : Fin m → Y) :
    pmfPi m p y = ∏ i : Fin m, p (y i) := by
  unfold pmfPi
  rw [PMF.ofFintype_apply]

/-- Real-valued pointwise evaluation of `pmfPi m p`. -/
lemma pmfPi_apply_toReal (m : ℕ) (p : PMF Y) (y : Fin m → Y) :
    (pmfPi m p y).toReal = ∏ i : Fin m, (p (y i)).toReal := by
  rw [pmfPi_apply, ENNReal.toReal_prod]

/-- Full support of `pmfPi m p` when `p` has full support. -/
lemma pmfPi_apply_ne_zero (m : ℕ) {p : PMF Y} (hp : ∀ y : Y, p y ≠ 0) (y : Fin m → Y) :
    pmfPi m p y ≠ 0 := by
  rw [pmfPi_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp (y i)

/-- Single-coordinate marginal expectation under `pmfPi m p`. -/
lemma sum_pmfPi_eval (m : ℕ) (p : PMF Y) (i : Fin m) (f : Y → ℝ) :
    ∑ y : Fin m → Y, (pmfPi m p y).toReal * f (y i) = ∑ a : Y, (p a).toReal * f a := by
  classical
  have hsum : ∀ y : Fin m → Y, (pmfPi m p y).toReal * f (y i) =
      ∏ j : Fin m, if j = i then (p (y j)).toReal * f (y j) else (p (y j)).toReal := by
    intro y
    rw [pmfPi_apply_toReal,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ (p (y j)).toReal) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin m ↦ if j = i then (p (y j)).toReal * f (y j) else (p (y j)).toReal)
        (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ j ∈ Finset.univ.erase i, (p (y j)).toReal =
        ∏ j ∈ Finset.univ.erase i,
          if j = i then (p (y j)).toReal * f (y j) else (p (y j)).toReal :=
      Finset.prod_congr rfl fun j hj ↦ by simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
    rw [hrest]
    ring
  simp_rw [hsum]
  rw [← Fintype.prod_sum
    (f := fun (j : Fin m) (a : Y) ↦ if j = i then (p a).toReal * f a else (p a).toReal),
    Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, p.sum_toReal_eq_one]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Product cross-entropy identity (`main.tex:553`):
$H(\phi^{\otimes m} \Vert q^{\otimes m}) = m \, H(\phi \Vert q)$ when `q` has full support. -/
theorem realCrossEntropy_pmfPi (m : ℕ) (ϕ : PMF Y) {q : PMF Y} (hq : ∀ y : Y, q y ≠ 0) :
    realCrossEntropy (pmfPi m ϕ) (pmfPi m q) = (m : ℝ) * realCrossEntropy ϕ q := by
  rw [realCrossEntropy_def]
  have hlog : ∀ y : Fin m → Y, -Real.log (pmfPi m q y).toReal =
      ∑ i : Fin m, (-Real.log (q (y i)).toReal) := fun y ↦ by
    rw [pmfPi_apply_toReal, Real.log_prod fun i _ ↦
      (ENNReal.toReal_pos (hq (y i)) (q.apply_ne_top (y i))).ne', Finset.sum_neg_distrib]
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_pmfPi_eval m ϕ _ fun a ↦ -Real.log (q a).toReal]
  simp [realCrossEntropy_def]

/-- Product KL divergence identity (`main.tex:554`):
$D_{\mathrm{KL}}(\phi^{\otimes m} \Vert p^{\otimes m}) = m \, D_{\mathrm{KL}}(\phi \Vert p)$
when `p` has full support. -/
theorem realKL_pmfPi (m : ℕ) (ϕ : PMF Y) {p : PMF Y} (hp : ∀ y : Y, p y ≠ 0) :
    realKL (pmfPi m ϕ) (pmfPi m p) = (m : ℝ) * realKL ϕ p := by
  rw [realKL_def]
  have hlog : ∀ y : Fin m → Y, (pmfPi m ϕ y).toReal *
      Real.log ((pmfPi m ϕ y).toReal / (pmfPi m p y).toReal) =
      ∑ i : Fin m, (pmfPi m ϕ y).toReal *
        Real.log ((ϕ (y i)).toReal / (p (y i)).toReal) := fun y ↦ by
    by_cases hϕy : pmfPi m ϕ y = 0
    · simp [hϕy]
    · have h_coord : ∀ i : Fin m, ϕ (y i) ≠ 0 := by
        intro i hi
        apply hϕy
        rw [pmfPi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hdiv : (pmfPi m ϕ y).toReal / (pmfPi m p y).toReal =
          ∏ i : Fin m, ((ϕ (y i)).toReal / (p (y i)).toReal) := by
        rw [pmfPi_apply_toReal, pmfPi_apply_toReal, Finset.prod_div_distrib]
      rw [hdiv, Real.log_prod fun i _ ↦ div_ne_zero
        (ENNReal.toReal_pos (h_coord i) (ϕ.apply_ne_top (y i))).ne'
        (ENNReal.toReal_pos (hp (y i)) (p.apply_ne_top (y i))).ne', Finset.mul_sum]
  simp_rw [hlog]
  rw [Finset.sum_comm]
  simp_rw [sum_pmfPi_eval m ϕ _ fun a ↦ Real.log ((ϕ a).toReal / (p a).toReal)]
  simp [realKL_def]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Mismatched tilt commutes with i.i.d. product:
$T(q^{\otimes m}, p^{\otimes m}, \alpha) = (T(q, p, \alpha))^{\otimes m}$. -/
theorem mismatchedTilt_pmfPi [Nonempty Y] (m : ℕ) {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0)
    (hq : ∀ y : Y, q y ≠ 0) (α : ℝ) :
    mismatchedTilt (pmfPi_apply_ne_zero m hp) (pmfPi_apply_ne_zero m hq) α =
      pmfPi m (mismatchedTilt hp hq α) := by
  have hZ_prod : mismatchedTiltZ (pmfPi m q) (pmfPi m p) α =
      (mismatchedTiltZ q p α) ^ m := by
    rw [mismatchedTiltZ_def, mismatchedTiltZ_def]
    have hterm : ∀ y : Fin m → Y, (pmfPi m p y).toReal * (pmfPi m q y).toReal ^ α =
        ∏ i : Fin m, ((p (y i)).toReal * (q (y i)).toReal ^ α) := fun y ↦ by
      rw [pmfPi_apply_toReal, pmfPi_apply_toReal,
        finset_prod_rpow_nonneg _ _ (fun i _ ↦ ENNReal.toReal_nonneg), ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (f := fun (_ : Fin m) (a : Y) ↦ (p a).toReal * (q a).toReal ^ α),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ext y
  have heq : (mismatchedTilt (pmfPi_apply_ne_zero m hp) (pmfPi_apply_ne_zero m hq) α y).toReal =
      (pmfPi m (mismatchedTilt hp hq α) y).toReal := by
    rw [mismatchedTilt_apply, pmfPi_apply_toReal, pmfPi_apply_toReal, pmfPi_apply_toReal, hZ_prod,
      Finset.prod_congr rfl fun i _ ↦ mismatchedTilt_apply hp hq α (y i),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finset_prod_rpow_nonneg _ _ (fun i _ ↦ ENNReal.toReal_nonneg), ← Finset.prod_mul_distrib]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((mismatchedTilt (pmfPi_apply_ne_zero m hp) (pmfPi_apply_ne_zero m hq) α).apply_ne_top y)
    ((pmfPi m (mismatchedTilt hp hq α)).apply_ne_top y)).mp heq

/-- Lemma 4 (`lemma:solution_to_KL_RL_iid`, `main.tex:529-556`): under Assumptions 1 and 2, for
$m \in \mathbb{N}$ and $0 \le \delta < -\log p(k_{\max})$, the unique optimal KL-aligned model of
$p^{\otimes m}$ towards $q^{\otimes m}$ at KL budget $\Delta = m \delta$ is the memoryless
product distribution $\phi_\delta^{\otimes m}$ where $\phi_\delta = T(q, p, \alpha(\delta))$
has strictly positive coordinates ($\phi_\delta(k) > 0$ for all $k$). -/
theorem solution_to_KL_RL_iid {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal) (m : ℕ) :
    ∃! α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
      (∀ k : Fin K, 0 < (ϕδ k).toReal) ∧
      IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
      ∀ ψ : PMF (Fin m → Fin K),
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
    existsUnique_tiltParameter hp.apply_ne_zero hq.apply_ne_zero kmax hkmax hδ0 hδmax
  set ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
  have hϕ_pos : ∀ k : Fin K, 0 < (ϕδ k).toReal := fun k ↦
    ENNReal.toReal_pos (mismatchedTilt_apply_ne_zero hp.apply_ne_zero hq.apply_ne_zero α k)
      (ϕδ.apply_ne_top k)
  have h_prod_opt : IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
      ∀ ψ : PMF (Fin m → Fin K),
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have hϕ_eq_p : ϕδ = p := mismatchedTilt_zero hp.apply_ne_zero hq.apply_ne_zero
      rw [hϕ_eq_p, realKL_self] at hα_eq
      subst hα_eq
      rw [hϕ_eq_p, mul_zero]
      exact ref_isOptimalKLAligned_zero (pmfPi m p) (pmfPi m q)
    · have h_tilt_eq : mismatchedTilt (pmfPi_apply_ne_zero m hp.apply_ne_zero)
          (pmfPi_apply_ne_zero m hq.apply_ne_zero) α = pmfPi m ϕδ :=
        mismatchedTilt_pmfPi m hp.apply_ne_zero hq.apply_ne_zero α
      have h_kl_prod : realKL (pmfPi m ϕδ) (pmfPi m p) = (m : ℝ) * δ := by
        rw [realKL_pmfPi m ϕδ hp.apply_ne_zero, hα_eq]
      have hopt := mismatchedTilt_isOptimalKLAligned
        (pmfPi_apply_ne_zero m hp.apply_ne_zero) (pmfPi_apply_ne_zero m hq.apply_ne_zero) hα_pos
      rw [h_tilt_eq, h_kl_prod] at hopt
      exact hopt
  exact ⟨α, ⟨hα0, hα_eq, hϕ_pos, h_prod_opt.1, h_prod_opt.2⟩,
    fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩

/-- Saturated-regime Lemma 4 (`lemma:solution_to_KL_RL_iid`, `main.tex:529-556`): when
$\delta \ge -\log p(k_{\max})$, the unique optimal KL-aligned model of $p^{\otimes m}$ towards
$q^{\otimes m}$ at budget $\Delta = m\delta$ is still the memoryless product distribution
$(\delta_{k_{\max}})^{\otimes m}$. -/
theorem pure_kmax_isOptimalKLAligned_iid_of_ge {K : ℕ} {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ : -Real.log (p kmax).toReal ≤ δ) (m : ℕ) :
    IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m (PMF.pure kmax)) ((m : ℝ) * δ) ∧
      ∀ ψ : PMF (Fin m → Fin K),
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) →
          ψ = pmfPi m (PMF.pure kmax) := by
  let y0 : Fin m → Fin K := fun _ ↦ kmax
  have hpi_pure : pmfPi m (PMF.pure kmax) = PMF.pure y0 := by
    ext y
    have heq : (pmfPi m (PMF.pure kmax) y).toReal = (PMF.pure y0 y).toReal := by
      rw [pmfPi_apply_toReal]
      by_cases hy : y = y0
      · subst hy; simp [y0]
      · have hex : ∃ i : Fin m, y i ≠ kmax := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        have hprod0 : ∏ i : Fin m, (PMF.pure kmax (y i)).toReal = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [PMF.pure_apply, hi0])
        rw [hprod0]; simp [PMF.pure_apply, hy]
    exact (ENNReal.toReal_eq_toReal_iff'
      ((pmfPi m (PMF.pure kmax)).apply_ne_top y) ((PMF.pure y0).apply_ne_top y)).mp heq
  have hpi_argmax : ∀ y : Fin m → Fin K, y ≠ y0 →
      (pmfPi m q y).toReal < (pmfPi m q y0).toReal := by
    intro y hy
    rw [pmfPi_apply_toReal, pmfPi_apply_toReal]
    have hex : ∃ i : Fin m, y i ≠ kmax := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ (q (y i)).toReal)
        (Finset.mem_univ i0),
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ (q (y0 i)).toReal)
        (Finset.mem_univ i0)]
    have h0_lt : (q (y i0)).toReal < (q (y0 i0)).toReal := hkmax (y i0) hi0
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i0, (q (y i)).toReal :=
      Finset.prod_pos fun i _ ↦ hq.apply_toReal_pos (y i)
    have hrest_le : ∏ i ∈ Finset.univ.erase i0, (q (y i)).toReal ≤
        ∏ i ∈ Finset.univ.erase i0, (q (y0 i)).toReal := by
      induction Finset.univ.erase i0 using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have hj_le : (q (y j)).toReal ≤ (q (y0 j)).toReal := by
          rcases eq_or_ne (y j) kmax with h0 | hne
          · simp [y0, h0]
          · exact (hkmax (y j) hne).le
        exact mul_le_mul hj_le ih (Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    have hy0_nn : 0 ≤ (q (y i0)).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hpi_budget : -Real.log (pmfPi m p y0).toReal ≤ (m : ℝ) * δ := by
    rw [pmfPi_apply_toReal]
    simp only [y0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.log_pow]
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  rw [hpi_pure]
  exact pure_ymax_isOptimalKLAligned_of_ge (pmfPi_apply_ne_zero m hp.apply_ne_zero)
    (pmfPi_apply_ne_zero m hq.apply_ne_zero) y0 hpi_argmax hpi_budget

/-- Complete two-regime Lemma 4 (`lemma:solution_to_KL_RL_iid`, `main.tex:529-556`): under
Assumptions 1 and 2, for **every** $\delta \ge 0$ (in particular $\delta \in [0, \log(1/\zeta)]$),
there is a unique single-letter distribution $\phi_\delta$ whose product $\phi_\delta^{\otimes m}$
is the unique optimal KL-aligned model of $p^{\otimes m}$ towards $q^{\otimes m}$ at budget
$\Delta = m\delta$ for all $m \ge 1$. When $\delta < -\log p(k_{\max})$, $\phi_\delta =
T(q, p, \alpha(\delta))$ has strictly positive coordinates; when $\delta \ge -\log p(k_{\max})$,
$\phi_\delta = \delta_{k_{\max}}$. -/
theorem solution_to_KL_RL_iid_all_budgets {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃! ϕδ : PMF (Fin K),
      (∀ m : ℕ, 1 ≤ m →
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
        ∀ ψ : PMF (Fin m → Fin K),
          IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ) ∧
      (δ < -Real.log (p kmax).toReal →
        ∃ α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
          ϕδ = mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α ∧
          ∀ k : Fin K, 0 < (ϕδ k).toReal) ∧
      (-Real.log (p kmax).toReal ≤ δ → ϕδ = PMF.pure kmax) := by
  have hp0 := hp.apply_ne_zero
  have hq0 := hq.apply_ne_zero
  have hpi_inj : ∀ ϕ₁ ϕ₂ : PMF (Fin K), pmfPi 1 ϕ₁ = pmfPi 1 ϕ₂ → ϕ₁ = ϕ₂ := fun ϕ₁ ϕ₂ h ↦ by
    ext k
    have hk := congrArg (fun μ : PMF (Fin 1 → Fin K) ↦ μ (fun _ ↦ k)) h
    simpa [pmfPi_apply] using hk
  by_cases hlt : δ < -Real.log (p kmax).toReal
  · obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ := existsUnique_tiltParameter hp0 hq0 kmax hkmax hδ0 hlt
    set ϕδ := mismatchedTilt hp0 hq0 α
    refine ⟨ϕδ, ⟨fun m _ ↦ ?_, fun _ ↦ ⟨α, hα0, hα_eq, rfl, fun k ↦
        ENNReal.toReal_pos (mismatchedTilt_apply_ne_zero hp0 hq0 α k) (ϕδ.apply_ne_top k)⟩,
      fun hge ↦ absurd hlt (not_lt.mpr hge)⟩, fun ψ ⟨hψ_opt, _⟩ ↦ ?_⟩
    · obtain ⟨β, ⟨hβ0, hβ_eq, _, hopt, huniq⟩, _⟩ :=
        solution_to_KL_RL_iid hp hq kmax hkmax hδ0 hlt m
      have hba : β = α := hα_uniq β ⟨hβ0, hβ_eq⟩
      rw [hba] at hopt huniq
      exact ⟨hopt, huniq⟩
    · obtain ⟨β, ⟨hβ0, hβ_eq, _, _, huniq⟩, _⟩ :=
        solution_to_KL_RL_iid hp hq kmax hkmax hδ0 hlt 1
      have hba : β = α := hα_uniq β ⟨hβ0, hβ_eq⟩
      rw [hba] at huniq
      exact hpi_inj ψ ϕδ (huniq (pmfPi 1 ψ) (hψ_opt 1 le_rfl).1)
  · have hge : -Real.log (p kmax).toReal ≤ δ := le_of_not_gt hlt
    refine ⟨PMF.pure kmax, ⟨fun m _ ↦ pure_kmax_isOptimalKLAligned_iid_of_ge hp hq kmax hkmax hge m,
      fun hlt' ↦ absurd hlt' hlt, fun _ ↦ rfl⟩, fun ψ ⟨hψ_opt, _⟩ ↦ ?_⟩
    exact hpi_inj ψ (PMF.pure kmax)
      ((pure_kmax_isOptimalKLAligned_iid_of_ge hp hq kmax hkmax hge 1).2
        (pmfPi 1 ψ) (hψ_opt 1 le_rfl).1)

end ProductDistribution

/-! ### 3. Empirical types (Definition 6) and $m$-grained distributions (Definition 8) -/

section EmpiricalTypesAndMGrained

/-- Definition 6 (`def:type`, `main.tex:488-495`): empirical type
$t(y^m) \in \mathcal{P}(\mathrm{Fin}\,K)$ of a sequence $y^m : \mathrm{Fin}\,m \to \mathrm{Fin}\,K$
($m \ge 1$), assigning probability $\frac{1}{m} \sum_{i \in [m]} \mathbf{1}\{y_i = k\}$ to each
symbol $k \in \mathrm{Fin}\,K$. -/
noncomputable def seqType {K m : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin K) : PMF (Fin K) :=
  PMF.ofFintype
    (fun k : Fin K ↦ ENNReal.ofReal
      (((Finset.univ.filter fun i : Fin m ↦ y i = k).card : ℝ) / (m : ℝ))) <| by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      ← Finset.sum_div]
    have hcard : ∑ k : Fin K, ((Finset.univ.filter fun i : Fin m ↦ y i = k).card : ℝ) =
        (m : ℝ) := by
      exact_mod_cast (by
        rw [← Finset.card_biUnion (fun a _ b _ hab ↦
          Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hab (h1.symm.trans h2))]
        have huniv : (Finset.univ : Finset (Fin K)).biUnion
            (fun k : Fin K ↦ Finset.univ.filter fun i : Fin m ↦ y i = k) = Finset.univ := by
          ext i; simp
        rw [huniv, Finset.card_univ, Fintype.card_fin])
    rw [hcard, div_self hm_pos.ne', ENNReal.ofReal_one]

/-- Pointwise evaluation of `seqType hm y`. -/
@[simp, grind =]
lemma seqType_apply {K m : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin K) (k : Fin K) :
    (seqType hm y k).toReal =
      ((Finset.univ.filter fun i : Fin m ↦ y i = k).card : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold seqType
  rw [PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hm_pos.le)]

/-- Normalized log-likelihood identity (`main.tex:1007-1009`, `1215-1217`):
for any sequence $y^m$ ($m \ge 1$) and full-support $q$,
$-\frac{1}{m} \log q^{\otimes m}(y^m) = H(t(y^m) \Vert q)$. -/
theorem neg_log_pmfPi_div_eq_crossEntropy_seqType {K m : ℕ} (hm : 1 ≤ m) {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (y : Fin m → Fin K) :
    -Real.log (pmfPi m q y).toReal / (m : ℝ) = realCrossEntropy (seqType hm y) q := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [pmfPi_apply_toReal, Real.log_prod fun i _ ↦
    (ENNReal.toReal_pos (hq (y i)) (q.apply_ne_top (y i))).ne', realCrossEntropy_def]
  have hfiber : ∑ i : Fin m, Real.log (q (y i)).toReal =
      ∑ k : Fin K, ((Finset.univ.filter fun i : Fin m ↦ y i = k).card : ℝ) *
        Real.log (q k).toReal := by
    have hpart : (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin K)).biUnion
          (fun k : Fin K ↦ Finset.univ.filter fun i : Fin m ↦ y i = k) := by
      ext i; simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion (fun a _ b _ hab ↦
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hab (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ y i = k), Real.log (q (y i)).toReal =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ y i = k), Real.log (q k).toReal :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, neg_div, Finset.sum_div]
  simp_rw [seqType_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Definition 8 (`main.tex:1437-1439`): a discrete distribution $\lambda$ on $\mathrm{Fin}\,K$ is
$m$-grained ($m \ge 1$) if for every $k \in \mathrm{Fin}\,K$ there exists $c \in \mathbb{N}$ such
that $\lambda(k) = c / m$. -/
def IsMGrained {K : ℕ} (m : ℕ) (lam : PMF (Fin K)) : Prop :=
  1 ≤ m ∧ ∀ k : Fin K, ∃ c : ℕ, (lam k).toReal = (c : ℝ) / (m : ℝ)

/-- Every empirical type $t(y^m)$ is $m$-grained. -/
lemma seqType_isMGrained {K m : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin K) :
    IsMGrained m (seqType hm y) :=
  ⟨hm, fun k ↦ ⟨(Finset.univ.filter fun i : Fin m ↦ y i = k).card, seqType_apply hm y k⟩⟩

/-- Finite subtype of $m$-grained distributions on $\mathrm{Fin}\,K$, bounded in cardinality by
$(m + 1)^K$ (`main.tex:1449`). -/
theorem exists_finset_isMGrained_card_le (K m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset (PMF (Fin K)), (∀ lam : PMF (Fin K), IsMGrained m lam → lam ∈ S) ∧
      S.card ≤ (m + 1) ^ K := by
  classical
  let f : (Fin K → Fin (m + 1)) → Option (PMF (Fin K)) := fun c ↦
    if hsum : ∑ k : Fin K, (c k : ℕ) = m then
      some (PMF.ofFintype (fun k : Fin K ↦ ENNReal.ofReal (((c k : ℕ) : ℝ) / (m : ℝ))) (by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le,
          ← Finset.sum_div]
        have hsum_r : ∑ k : Fin K, ((c k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hsum
        rw [hsum_r, div_self hm_pos.ne', ENNReal.ofReal_one]))
    else none
  let S : Finset (PMF (Fin K)) := (Finset.univ : Finset (Fin K → Fin (m + 1))).biUnion
    fun c ↦ (f c).toFinset
  refine ⟨S, fun lam hlam ↦ ?_, ?_⟩
  · choose c hc using hlam.2
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hsum_c : ∑ k : Fin K, c k = m := by
      have h1 := lam.sum_toReal_eq_one
      simp_rw [hc, ← Finset.sum_div] at h1
      rw [div_eq_one_iff_eq hm_pos.ne'] at h1
      exact_mod_cast h1
    have hle_m : ∀ k : Fin K, c k < m + 1 := fun k ↦ by
      have hle : c k ≤ ∑ j : Fin K, c j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
    let c' : Fin K → Fin (m + 1) := fun k ↦ ⟨c k, hle_m k⟩
    have hsum_c' : ∑ k : Fin K, (c' k : ℕ) = m := hsum_c
    have hweights_c' : ∑ k : Fin K, ENNReal.ofReal (((c' k : ℕ) : ℝ) / (m : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        ← Finset.sum_div]
      have hsum_r : ∑ k : Fin K, ((c' k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hsum_c'
      rw [hsum_r, div_self hm_pos.ne', ENNReal.ofReal_one]
    have hfc : f c' = some lam := by
      simp only [f, hsum_c', ↓reduceDIte, Option.some.injEq]
      ext k
      have heq : (PMF.ofFintype
          (fun j : Fin K ↦ ENNReal.ofReal (((c' j : ℕ) : ℝ) / (m : ℝ))) hweights_c' k).toReal =
          (lam k).toReal := by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hm_pos.le),
          hc k]
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ k) (lam.apply_ne_top k)).mp heq
    rw [Finset.mem_biUnion]
    exact ⟨c', Finset.mem_univ c', by simp [hfc]⟩
  · calc S.card
        ≤ ∑ c : Fin K → Fin (m + 1), (f c).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin K → Fin (m + 1), 1 := Finset.sum_le_sum fun c _ ↦ by
          cases f c <;> simp
      _ = (m + 1) ^ K := by
          simp

end EmpiricalTypesAndMGrained

/-! ### 4. Example 1: Ternary memoryless source on the simplex (`main.tex:569-571`, Fig. 1) -/

section TernaryExample

/-- Reference ternary distribution $p = (1/5, 3/10, 1/2)$ on $\mathrm{Fin}\,3$ (Example 1,
`main.tex:569-571` and Figure 1). -/
noncomputable def ternaryRefPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun k : Fin 3 ↦ ENNReal.ofReal (![(1 / 5 : ℝ), 3 / 10, 1 / 2] k)) <| by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Alignment ternary distribution $q = (2/3, 1/9, 2/9)$ on $\mathrm{Fin}\,3$ (Example 1,
`main.tex:569-571` and Figure 1). -/
noncomputable def ternaryAlignPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun k : Fin 3 ↦ ENNReal.ofReal (![(2 / 3 : ℝ), 1 / 9, 2 / 9] k)) <| by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Coordinate evaluation of `ternaryRefPMF`. -/
@[simp]
lemma ternaryRefPMF_apply_toReal (k : Fin 3) :
    (ternaryRefPMF k).toReal = ![(1 / 5 : ℝ), 3 / 10, 1 / 2] k := by
  unfold ternaryRefPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases k <;> norm_num

/-- Coordinate evaluation of `ternaryAlignPMF`. -/
@[simp]
lemma ternaryAlignPMF_apply_toReal (k : Fin 3) :
    (ternaryAlignPMF k).toReal = ![(2 / 3 : ℝ), 1 / 9, 2 / 9] k := by
  unfold ternaryAlignPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases k <;> norm_num

/-- `ternaryRefPMF` lies in $\mathcal{S}^3_{1/10}$. -/
theorem ternaryRefPMF_inSimplexInterior : InSimplexInterior (1 / 10) ternaryRefPMF where
  zeta_pos := by norm_num
  prob_gt k := by fin_cases k <;> simp <;> norm_num
  pairwise_ne k₁ k₂ hne h_eq := by
    have h_real : (ternaryRefPMF k₁).toReal = (ternaryRefPMF k₂).toReal :=
      congrArg ENNReal.toReal h_eq
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hne h_real <;> norm_num at h_real

/-- `ternaryAlignPMF` lies in $\mathcal{S}^3_{1/10}$. -/
theorem ternaryAlignPMF_inSimplexInterior : InSimplexInterior (1 / 10) ternaryAlignPMF where
  zeta_pos := by norm_num
  prob_gt k := by fin_cases k <;> simp <;> norm_num
  pairwise_ne k₁ k₂ hne h_eq := by
    have h_real : (ternaryAlignPMF k₁).toReal = (ternaryAlignPMF k₂).toReal :=
      congrArg ENNReal.toReal h_eq
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hne h_real <;> norm_num at h_real

end TernaryExample

/-! ### 5. Tilted weakly typical sets $\mathcal{D}, \mathcal{E}, \mathcal{B}$ (Lemma 9, App. B) -/

section TiltedTypicalSets

/-- Uniform distribution $u = (1/K, \dots, 1/K)$ on $\mathrm{Fin}\,K$ ($K \ge 1$). -/
noncomputable def uniformPMF (K : ℕ) [NeZero K] : PMF (Fin K) :=
  PMF.uniformFintype (Fin K)

/-- `uniformPMF K` coincides with the canonical `PaperLib` carrier `PMF.uniformFintype`. -/
lemma uniformPMF_eq_uniformFintype (K : ℕ) [NeZero K] :
    uniformPMF K = PMF.uniformFintype (Fin K) := by
  unfold uniformPMF; rfl

/-- Every symbol has non-zero probability under `uniformPMF K`. -/
lemma uniformPMF_apply_ne_zero (K : ℕ) [NeZero K] (k : Fin K) :
    uniformPMF K k ≠ 0 := by
  rw [uniformPMF_eq_uniformFintype, PMF.uniformFintype_apply, Fintype.card_fin]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top K)

/-- Uniformly-referenced tilted distribution $T(q, \alpha) := T(q, u, \alpha)$ (`main.tex:1206`). -/
noncomputable def uniformTilt {K : ℕ} [NeZero K] {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (α : ℝ) : PMF (Fin K) :=
  mismatchedTilt (uniformPMF_apply_ne_zero K) hq α

/-- Upper tilted typical set
$\mathcal{D}(q, \alpha, \varepsilon) = \{\varphi \mid H(\varphi \Vert q) -
H(T(q, \alpha) \Vert q) \le \varepsilon\}$ (`eq:D_set`, `main.tex:1200`). -/
def tiltedUpperSet {K : ℕ} [NeZero K] {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (α ε : ℝ) : Set (PMF (Fin K)) :=
  {φ | realCrossEntropy φ q - realCrossEntropy (uniformTilt hq α) q ≤ ε}

/-- Lower tilted typical set
$\mathcal{E}(q, \alpha, \varepsilon) = \{\varphi \mid H(\varphi \Vert q) -
H(T(q, \alpha) \Vert q) \ge -\varepsilon\}$ (`eq:E_set`, `main.tex:1201`). -/
def tiltedLowerSet {K : ℕ} [NeZero K] {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (α ε : ℝ) : Set (PMF (Fin K)) :=
  {φ | -ε ≤ realCrossEntropy φ q - realCrossEntropy (uniformTilt hq α) q}

/-- Band tilted typical set
$\mathcal{B}(q, \alpha, \varepsilon) = \{\varphi \mid H(T(q, \alpha) \Vert q) -
H(\varphi \Vert q) \in [0, \varepsilon]\}$ (`eq:B_set`, `main.tex:1202`). -/
def tiltedBandSet {K : ℕ} [NeZero K] {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (α ε : ℝ) : Set (PMF (Fin K)) :=
  {φ | realCrossEntropy (uniformTilt hq α) q - realCrossEntropy φ q ∈ Set.Icc 0 ε}

/-- Lemma 9 (`eq:D_set`, `eq:E_set`, `eq:B_set`, `main.tex:1212-1219`): inclusion relations
between normalized log-likelihood shells and tilted typical sets of the empirical type $t(y^m)$. -/
theorem tiltedTypical_inclusions {K m : ℕ} [NeZero K] (hm : 1 ≤ m) {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (y : Fin m → Fin K) :
    (|-Real.log (pmfPi m q y).toReal / (m : ℝ) - realCrossEntropy (uniformTilt hq α) q| ≤ ε →
      seqType hm y ∈ tiltedUpperSet hq α (2 * ε)) ∧
    (|-Real.log (pmfPi m q y).toReal / (m : ℝ) - realCrossEntropy (uniformTilt hq α) q| ≤ ε →
      seqType hm y ∈ tiltedLowerSet hq α (2 * ε)) ∧
    (seqType hm y ∈ tiltedBandSet hq α ε →
      |-Real.log (pmfPi m q y).toReal / (m : ℝ) - realCrossEntropy (uniformTilt hq α) q| ≤ ε) := by
  have hid := neg_log_pmfPi_div_eq_crossEntropy_seqType hm hq y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hid, abs_le] at h
    change realCrossEntropy (seqType hm y) q - realCrossEntropy (uniformTilt hq α) q ≤ 2 * ε
    linarith
  · rw [hid, abs_le] at h
    change -(2 * ε) ≤ realCrossEntropy (seqType hm y) q - realCrossEntropy (uniformTilt hq α) q
    linarith
  · rw [hid, abs_le]
    rcases h with ⟨h0, hε'⟩
    constructor <;> linarith

end TiltedTypicalSets

end Papers.arxiv_2404_01730
