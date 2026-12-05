module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.SpecificDivergences
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Section V.B: Discrete Alphabet Equivalence and Categorical Distribution Example

Formalization of Section V.B of Yu–Wei–Zhang (`arXiv:2406.00939v1`) under standard Lean axioms,
specializing the local quasi-$\varepsilon$-neighborhood theory and KL reverse Pinsker bounds from
`NeighborhoodBounds.lean` and `SpecificDivergences.lean` to finite alphabets and the paper's
categorical distribution family:

* Discrete probability measures (`discreteProbMeasure`), bridge to
  `TauCeti.Probability.categoricalMeasure`, equivalence between local
  quasi-$\varepsilon_{(m,M)}$-neighborhood membership and pointwise likelihood-ratio bounds
  `1 - m * ε ≤ p i / q i ≤ 1 + M * ε`, and finite-sum formulas/bounds for `deltaCoeff`.
* Categorical distribution family (`catUniformPMF`, `catPerturbedPMF`, `catUniformSimplex`,
  `catPerturbedSimplex`) on `Fin n` (`n > 2`, `m > max 10 n`), exact evaluations of total
  variation distance and Pearson $\chi^2$-divergence, both `(k / m, k / m)` and `(1, 1)`
  neighborhood memberships at `ε = 1 / k` (`10 < k < m`), comparison against Sason–Verdú's
  finite-alphabet logarithmic bound (including failure at `c = 1` when `k < m`), and verification
  of the concrete witness `(n = 3, m = 100, k = 90)` with tight cubic remainder parameter `c`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Section V.B: Discrete Alphabet Equivalence and Categorical Distribution Example -/

section DiscreteAndCategorical

/-- Discrete measure associated to a finite probability mass function `p : α → ℝ`. -/
noncomputable def discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : α → ℝ) : Measure α :=
  ∑ i : α, ENNReal.ofReal (p i) • Measure.dirac i

/-- Definitional unfolding of `discreteProbMeasure`. -/
theorem discreteProbMeasure_def {α : Type*} [Fintype α] [MeasurableSpace α] (p : α → ℝ) :
    discreteProbMeasure p = ∑ i : α, ENNReal.ofReal (p i) • Measure.dirac i := rfl

/-- Any nonnegative finite vector summing to `1` induces a probability measure via
`discreteProbMeasure`. -/
theorem isProbabilityMeasure_discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    {p : α → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) :
    IsProbabilityMeasure (discreteProbMeasure p) := by
  refine ⟨?_⟩
  rw [discreteProbMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), hp_sum, ENNReal.ofReal_one]

/-- Real singleton mass of `discreteProbMeasure p` when `0 ≤ p i`. -/
@[simp, grind =]
theorem discreteProbMeasure_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (i : α) :
    (discreteProbMeasure p).real {i} = p i := by
  classical
  rw [measureReal_def, discreteProbMeasure_def, sum_apply,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton i), smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (hp_nn i)]

/-- Bridge identifying `TauCeti.Probability.categoricalMeasure` on `StdSimplex NNReal α` with
`discreteProbMeasure`. -/
theorem categoricalMeasure_eq_discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : Convexity.StdSimplex NNReal α) :
    TauCeti.Probability.categoricalMeasure p =
      discreteProbMeasure (fun i ↦ (p.weights i : ℝ)) := by
  rw [TauCeti.Probability.categoricalMeasure_def, discreteProbMeasure_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_coe_nnreal]

/-- Equivalence between local quasi-$\varepsilon_{(m,M)}$-neighborhood membership of discrete
probability measures and pointwise likelihood-ratio bounds `1 - m * ε ≤ p i / q i ≤ 1 + M * ε`. -/
theorem isInLocalQuasiEps_iff_ratio_bounds {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    {p q : α → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : α, q i = 1) :
    IsInLocalQuasiEps ε m M (discreteProbMeasure p) (discreteProbMeasure q) ↔
      ∀ i : α, 1 - m * ε ≤ p i / q i ∧ p i / q i ≤ 1 + M * ε := by
  have := isProbabilityMeasure_discreteProbMeasure hp_nn hp_sum
  have := isProbabilityMeasure_discreteProbMeasure (fun i ↦ (hq_pos i).le) hq_sum
  have hQ_pos (i : α) : discreteProbMeasure q {i} ≠ 0 := fun h0 ↦ by
    have hr : (discreteProbMeasure q).real {i} = 0 := by simp [measureReal_def, h0]
    rw [discreteProbMeasure_real_singleton (fun j ↦ (hq_pos j).le)] at hr
    exact (hq_pos i).ne' hr
  obtain ⟨hPQ, hchi⟩ := ac_and_chiSq_ne_top_of_finite
    (discreteProbMeasure p) (discreteProbMeasure q) hQ_pos
  have hrn (i : α) :
      ((discreteProbMeasure p).rnDeriv (discreteProbMeasure q) i).toReal = p i / q i := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos i) (measure_ne_top _ {i}),
      ENNReal.toReal_div]
    change (discreteProbMeasure p).real {i} / (discreteProbMeasure q).real {i} = p i / q i
    rw [discreteProbMeasure_real_singleton hp_nn,
      discreteProbMeasure_real_singleton (fun j ↦ (hq_pos j).le)]
  have hpt (i : α) :
      (-m ≤ relPerturb ε (discreteProbMeasure p) (discreteProbMeasure q) i ∧
          relPerturb ε (discreteProbMeasure p) (discreteProbMeasure q) i ≤ M) ↔
        (1 - m * ε ≤ p i / q i ∧ p i / q i ≤ 1 + M * ε) := by
    rw [relPerturb_def, hrn i, inv_mul_eq_div, le_div_iff₀ hε, div_le_iff₀ hε]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨fun h i ↦ (hpt i).mp ?_, fun hr ↦ ⟨hε, hm, hM, hPQ, hchi, ae_of_all _ fun i ↦
    (hpt i).mpr (hr i)⟩⟩
  have hae' := h.ae_bounded; rw [ae_iff] at hae'; by_contra hi
  have hle : discreteProbMeasure q {i} ≤ discreteProbMeasure q {x |
      ¬(-m ≤ relPerturb ε (discreteProbMeasure p) (discreteProbMeasure q) x ∧
        relPerturb ε (discreteProbMeasure p) (discreteProbMeasure q) x ≤ M)} :=
    measure_mono (fun x hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ hi)
  rw [hae', nonpos_iff_eq_zero] at hle; exact hQ_pos i hle

/-- Exact formula for `deltaCoeff` on discrete probability distributions. -/
theorem deltaCoeff_discreteProbMeasure_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ε : ℝ} (hε : ε ≠ 0) {p q : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : α, q i = 1) :
    deltaCoeff ε (discreteProbMeasure p) (discreteProbMeasure q) =
      ε⁻¹ ^ 2 * ∑ i : α, (p i - q i) ^ 2 / q i := by
  have := isProbabilityMeasure_discreteProbMeasure hp_nn hp_sum
  have := isProbabilityMeasure_discreteProbMeasure (fun i ↦ (hq_pos i).le) hq_sum
  obtain ⟨hPQ, hchi⟩ := ac_and_chiSq_ne_top_of_finite
    (discreteProbMeasure p) (discreteProbMeasure q) fun i h0 ↦ by
      have hr : (discreteProbMeasure q).real {i} = 0 := by simp [measureReal_def, h0]
      rw [discreteProbMeasure_real_singleton (fun j ↦ (hq_pos j).le)] at hr
      exact (hq_pos i).ne' hr
  rw [deltaCoeff_eq_chiSqDivReal_div hε hchi, chiSqDivReal_fintype_eq hPQ, div_eq_inv_mul, inv_pow]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [discreteProbMeasure_real_singleton hp_nn,
      discreteProbMeasure_real_singleton (fun j ↦ (hq_pos j).le)])

/-- Normalized second moment bound `deltaCoeff ≤ (max m M) ^ 2` for discrete distributions in
the `(m, M)` local quasi-$\varepsilon$-neighborhood. -/
theorem deltaCoeff_le_sq_max_discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    {p q : α → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : α, q i = 1)
    (hratios : ∀ i : α, 1 - m * ε ≤ p i / q i ∧ p i / q i ≤ 1 + M * ε) :
    deltaCoeff ε (discreteProbMeasure p) (discreteProbMeasure q) ≤ (max m M) ^ 2 := by
  have := isProbabilityMeasure_discreteProbMeasure hp_nn hp_sum
  have := isProbabilityMeasure_discreteProbMeasure (fun i ↦ (hq_pos i).le) hq_sum
  have hdiv := deltaCoeff_div_sq_max_le_one
    ((isInLocalQuasiEps_iff_ratio_bounds hε hm hM hp_nn hp_sum hq_pos hq_sum).mpr hratios)
  rwa [div_le_one (sq_pos_of_pos (lt_of_lt_of_le hm (le_max_left m M)))] at hdiv

/-- Uniform categorical probability mass function on `Fin n`. -/
noncomputable def catUniformPMF (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)

/-- Definitional unfolding of `catUniformPMF`. -/
theorem catUniformPMF_def (n : ℕ) (i : Fin n) : catUniformPMF n i = 1 / (n : ℝ) := rfl

/-- Perturbed categorical probability mass function on `Fin n`: `1/n ± 1/(m n)` at `0, 1` and
`1/n` on `i ≥ 2`. -/
noncomputable def catPerturbedPMF (n m : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then 1 / (n : ℝ) + 1 / ((m : ℝ) * n)
    else if i.1 = 1 then 1 / (n : ℝ) - 1 / ((m : ℝ) * n)
    else 1 / (n : ℝ)

/-- Definitional unfolding of `catPerturbedPMF`. -/
theorem catPerturbedPMF_def (n m : ℕ) (i : Fin n) :
    catPerturbedPMF n m i =
      if i.1 = 0 then 1 / (n : ℝ) + 1 / ((m : ℝ) * n)
      else if i.1 = 1 then 1 / (n : ℝ) - 1 / ((m : ℝ) * n)
      else 1 / (n : ℝ) := rfl

private lemma nat_pos_of_two_lt {n : ℕ} (hn : 2 < n) : (0 : ℝ) < n := by
  exact_mod_cast lt_trans zero_lt_two hn

private lemma nat_pos_of_ten_lt {k : ℕ} (hk : 10 < k) : (0 : ℝ) < k := by
  exact_mod_cast lt_trans (by norm_num : 0 < 10) hk

private lemma sum_fin_eq_zero_one {n : ℕ} (hn : 2 < n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ 1 → f i = 0) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let f₀ : Fin n := ⟨0, by omega⟩; let f₁ : Fin n := ⟨1, by omega⟩
  have hne : f₀ ≠ f₁ := by simp [f₀, f₁, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀),
    ← Finset.add_sum_erase (Finset.univ.erase f₀) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ f₁⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase f₀).erase f₁, f x = 0 := Finset.sum_eq_zero fun x hx ↦
    hf x (fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h0))
      (fun h1 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h1))
  rw [hrest, add_zero]

/-- Positivity of `catUniformPMF n` for `n > 2`. -/
theorem catUniformPMF_pos {n : ℕ} (hn : 2 < n) (i : Fin n) : 0 < catUniformPMF n i := by
  have := nat_pos_of_two_lt hn; dsimp [catUniformPMF]; positivity

/-- Total mass `1` of `catUniformPMF n` for `n > 2`. -/
theorem catUniformPMF_sum {n : ℕ} (hn : 2 < n) : ∑ i : Fin n, catUniformPMF n i = 1 := by
  simp [catUniformPMF, (nat_pos_of_two_lt hn).ne']

/-- Nonnegativity of `catPerturbedPMF n m` for `n > 2` and `m > max 10 n`. -/
theorem catPerturbedPMF_nonneg {n m : ℕ} (hn : 2 < n) (hm : max 10 n < m) (i : Fin n) :
    0 ≤ catPerturbedPMF n m i := by
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos : (1 : ℝ) ≤ m := by
    have : 10 < m := lt_of_le_of_lt (le_max_left 10 n) hm
    exact_mod_cast (by omega : 1 ≤ m)
  dsimp [catPerturbedPMF]; split_ifs
  · positivity
  · rw [sub_nonneg]; exact div_le_div_of_nonneg_left zero_le_one hn_pos (by nlinarith)
  · positivity

/-- Total mass `1` of `catPerturbedPMF n m` for `n > 2`. -/
theorem catPerturbedPMF_sum {n m : ℕ} (hn : 2 < n) :
    ∑ i : Fin n, catPerturbedPMF n m i = 1 := by
  have hsplit (i : Fin n) : catPerturbedPMF n m i = catUniformPMF n i +
      (if i.1 = 0 then 1 / ((m : ℝ) * n) else if i.1 = 1 then -(1 / ((m : ℝ) * n)) else 0) := by
    dsimp [catPerturbedPMF, catUniformPMF]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, catUniformPMF_sum hn]
  rw [sum_fin_eq_zero_one hn _ fun i h0 h1 ↦ by simp [h0, h1]]; simp

/-- Uniform categorical simplex `q₀` on `Fin n` (`n > 2`). -/
noncomputable def catUniformSimplex (n : ℕ) (hn : 2 < n) : Convexity.StdSimplex NNReal (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (catUniformPMF n i).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective; push_cast
    simp_rw [Finsupp.coe_equivFunOnFinite_symm,
      Real.coe_toNNReal _ (catUniformPMF_pos hn _).le]
    exact catUniformPMF_sum hn

/-- Perturbed categorical simplex `p₁` on `Fin n` (`n > 2`, `m > max 10 n`). -/
noncomputable def catPerturbedSimplex (n m : ℕ) (hn : 2 < n) (hm : max 10 n < m) :
    Convexity.StdSimplex NNReal (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (catPerturbedPMF n m i).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective; push_cast
    simp_rw [Finsupp.coe_equivFunOnFinite_symm,
      Real.coe_toNNReal _ (catPerturbedPMF_nonneg hn hm _)]
    exact catPerturbedPMF_sum hn

private lemma catUniformSimplex_real (n : ℕ) (hn : 2 < n) (i : Fin n) :
    (TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)).real {i} =
      catUniformPMF n i := by
  simp [catUniformSimplex, Real.coe_toNNReal _ (catUniformPMF_pos hn i).le]

private lemma catPerturbedSimplex_real (n m : ℕ) (hn : 2 < n) (hm : max 10 n < m) (i : Fin n) :
    (TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm)).real {i} =
      catPerturbedPMF n m i := by
  simp [catPerturbedSimplex, Real.coe_toNNReal _ (catPerturbedPMF_nonneg hn hm i)]

private lemma categoricalMeasure_catUniformSimplex_eq (n : ℕ) (hn : 2 < n) :
    TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn) =
      discreteProbMeasure (catUniformPMF n) := by
  rw [categoricalMeasure_eq_discreteProbMeasure]
  exact congrArg discreteProbMeasure (funext fun i ↦ by
    simp [catUniformSimplex, Real.coe_toNNReal _ (catUniformPMF_pos hn i).le])

private lemma categoricalMeasure_catPerturbedSimplex_eq (n m : ℕ) (hn : 2 < n)
    (hm : max 10 n < m) :
    TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm) =
      discreteProbMeasure (catPerturbedPMF n m) := by
  rw [categoricalMeasure_eq_discreteProbMeasure]
  exact congrArg discreteProbMeasure (funext fun i ↦ by
    simp [catPerturbedSimplex, Real.coe_toNNReal _ (catPerturbedPMF_nonneg hn hm i)])

/-- Exact total-variation distance `probTvDist = 1 / (m * n)` and Pearson $\chi^2$-divergence
`chiSqDivReal = 2 / (n * m ^ 2)` for the categorical example. -/
theorem categorical_probTvDist_and_chiSqDivReal (n m : ℕ) (hn : 2 < n) (hm : max 10 n < m) :
    let P₁ := TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm)
    let Q₀ := TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)
    ProbabilityTheory.probTvDist P₁ Q₀ = 1 / ((m : ℝ) * n) ∧
      chiSqDivReal P₁ Q₀ = 2 / ((n : ℝ) * (m : ℝ) ^ 2) := by
  intro P₁ Q₀
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos := nat_pos_of_ten_lt (lt_of_le_of_lt (le_max_left 10 n) hm)
  have hdiff (i : Fin n) : P₁.real {i} - Q₀.real {i} =
      if i.1 = 0 then 1 / ((m : ℝ) * n) else if i.1 = 1 then -(1 / ((m : ℝ) * n)) else 0 := by
    rw [catPerturbedSimplex_real, catUniformSimplex_real]
    dsimp [catPerturbedPMF, catUniformPMF]; split_ifs <;> ring
  have htv : ProbabilityTheory.probTvDist P₁ Q₀ = 1 / ((m : ℝ) * n) := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs,
      sum_fin_eq_zero_one hn _ fun i h0 h1 ↦ by simp [hdiff i, h0, h1], hdiff, hdiff]
    simp only [↓reduceIte, one_ne_zero, abs_neg]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) * n))]; ring
  have hPQ := (ac_and_chiSq_ne_top_of_finite P₁ Q₀ fun i h0 ↦ by
    have hr : Q₀.real {i} = 0 := by simp [measureReal_def, h0]
    rw [catUniformSimplex_real] at hr; exact (catUniformPMF_pos hn i).ne' hr).1
  have hchi : chiSqDivReal P₁ Q₀ = 2 / ((n : ℝ) * (m : ℝ) ^ 2) := by
    rw [chiSqDivReal_fintype_eq hPQ,
      sum_fin_eq_zero_one hn _ fun i h0 h1 ↦ by simp [hdiff i, h0, h1],
      hdiff, hdiff, catUniformSimplex_real, catUniformSimplex_real]
    simp [catUniformPMF]; field_simp [hn_pos.ne', hm_pos.ne']; ring
  exact ⟨htv, hchi⟩

private lemma categorical_kl_ub_of_local {n m k : ℕ} (hn : 2 < n) (hm : max 10 n < m)
    (hk_lo : 10 < k) {mParam MParam c : ℝ}
    (hloc : IsInLocalQuasiEps (1 / (k : ℝ)) mParam MParam
      (TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm))
      (TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)))
    (hmε : 0 < 1 - mParam * (1 / (k : ℝ)))
    (hc : (1 / (k : ℝ)) * mParam / (3 * (1 - mParam * (1 / (k : ℝ))) ^ 2) ≤ c)
    (hmax : max mParam MParam = mParam) :
    klDivBase2 (TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm))
      (TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)) ≤
      (1 + c) * mParam ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) := by
  set P₁ := TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm)
  set Q₀ := TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos := nat_pos_of_ten_lt (lt_of_le_of_lt (le_max_left 10 n) hm)
  have hk_pos := nat_pos_of_ten_lt hk_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨htv, hchi⟩ := categorical_probTvDist_and_chiSqDivReal n m hn hm
  have hchi_ne_top := (ac_and_chiSq_ne_top_of_finite P₁ Q₀ fun i h0 ↦ by
    have hr : Q₀.real {i} = 0 := by simp [measureReal_def, h0]
    rw [catUniformSimplex_real] at hr; exact (catUniformPMF_pos hn i).ne' hr).2
  have hdelta : deltaCoeff (1 / (k : ℝ)) P₁ Q₀ = 2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) := by
    rw [deltaCoeff_eq_chiSqDivReal_div (by positivity) hchi_ne_top, hchi]
    field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
  have hc_nn : 0 ≤ c :=
    (div_nonneg (mul_nonneg (by positivity) hloc.pos_m.le) (by positivity)).trans hc
  have hden_pos : 0 < 2 * (1 + c) * (max mParam MParam) ^ 2 := by
    have : 0 < max mParam MParam := lt_of_lt_of_le hloc.pos_m (le_max_left _ _); positivity
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (kl_reverse_pinsker_sandwich hloc hmε hc).1 2
  have hrad_nn : 0 ≤ deltaCoeff (1 / (k : ℝ)) P₁ Q₀ * klDivBase2 P₁ Q₀ * Real.log 2 /
      (2 * (1 + c) * (max mParam MParam) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (deltaCoeff_nonneg _ _ _) (klDivBase2_nonneg _ _))
      hlog2.le) hden_pos.le
  rw [Real.sq_sqrt hrad_nn, div_le_iff₀ hden_pos, hmax, hdelta, htv] at hsq
  have hfac : 0 < (2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2)) * Real.log 2 := by positivity
  exact le_of_mul_le_mul_left (calc
    (2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) * Real.log 2) * klDivBase2 P₁ Q₀
        = 2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) * klDivBase2 P₁ Q₀ * Real.log 2 := by ring
    _ ≤ (1 / ((m : ℝ) * n)) ^ 2 * (2 * (1 + c) * mParam ^ 2) := hsq
    _ = (2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) * Real.log 2) *
          ((1 + c) * mParam ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2)) := by
        field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne', hlog2.ne']) hfac

/-- Neighborhood membership, exact `deltaCoeff`, `c = 1` reverse Pinsker specialization, and
tight `(k/m, k/m)` KL upper bound for the categorical example at `ε = 1 / k` (`10 < k < m`). -/
theorem categorical_neighborhood_and_delta (n m k : ℕ) (hn : 2 < n) (hm : max 10 n < m)
    (hk_lo : 10 < k) (hk_hi : k < m) :
    let P₁ := TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm)
    let Q₀ := TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)
    let ε : ℝ := 1 / (k : ℝ)
    let cTight : ℝ := (1 / (m : ℝ)) / (3 * (1 - 1 / (m : ℝ)) ^ 2)
    deltaCoeff ε P₁ Q₀ = 2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) ∧
      IsInLocalQuasiEps ε ((k : ℝ) / m) ((k : ℝ) / m) P₁ Q₀ ∧
      IsInLocalQuasiEps ε 1 1 P₁ Q₀ ∧
      (1 / 2 : ℝ) * Real.sqrt (klDivBase2 P₁ Q₀ * deltaCoeff ε P₁ Q₀ * Real.log 2) ≤
        ProbabilityTheory.probTvDist P₁ Q₀ ∧
      klDivBase2 P₁ Q₀ ≤ (1 + cTight) / ((n : ℝ) * (m : ℝ) ^ 2 * Real.log 2) := by
  intro P₁ Q₀ ε cTight
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos := nat_pos_of_ten_lt (lt_of_le_of_lt (le_max_left 10 n) hm)
  have hk_pos := nat_pos_of_ten_lt hk_lo
  have hk_gt : (10 : ℝ) < k := by exact_mod_cast hk_lo
  have hm_gt : (10 : ℝ) < m := by exact_mod_cast lt_of_le_of_lt (le_max_left 10 n) hm
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨_, hchi⟩ := categorical_probTvDist_and_chiSqDivReal n m hn hm
  have hchi_ne_top := (ac_and_chiSq_ne_top_of_finite P₁ Q₀ fun i h0 ↦ by
    have hr : Q₀.real {i} = 0 := by simp [measureReal_def, h0]
    rw [catUniformSimplex_real] at hr; exact (catUniformPMF_pos hn i).ne' hr).2
  have hdelta : deltaCoeff ε P₁ Q₀ = 2 * (k : ℝ) ^ 2 / ((n : ℝ) * (m : ℝ) ^ 2) := by
    rw [deltaCoeff_eq_chiSqDivReal_div hε_pos.ne' hchi_ne_top, hchi]
    dsimp [ε]; field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
  have hratios_tight (i : Fin n) :
      1 - ((k : ℝ) / m) * ε ≤ catPerturbedPMF n m i / catUniformPMF n i ∧
        catPerturbedPMF n m i / catUniformPMF n i ≤ 1 + ((k : ℝ) / m) * ε := by
    dsimp [ε, catPerturbedPMF, catUniformPMF]
    rw [show ((k : ℝ) / m) * (1 / (k : ℝ)) = 1 / (m : ℝ) by field_simp [hk_pos.ne']]
    split_ifs
    · rw [show (1 / (n : ℝ) + 1 / ((m : ℝ) * n)) / (1 / (n : ℝ)) = 1 + 1 / (m : ℝ) by
        field_simp [hn_pos.ne', hm_pos.ne']]
      exact ⟨by linarith [show 0 ≤ (1 : ℝ) / m by positivity], le_rfl⟩
    · rw [show (1 / (n : ℝ) - 1 / ((m : ℝ) * n)) / (1 / (n : ℝ)) = 1 - 1 / (m : ℝ) by
        field_simp [hn_pos.ne', hm_pos.ne']]
      exact ⟨le_rfl, by linarith [show 0 ≤ (1 : ℝ) / m by positivity]⟩
    · rw [div_self (by positivity)]
      exact ⟨by linarith [show 0 ≤ (1 : ℝ) / m by positivity],
        by linarith [show 0 ≤ (1 : ℝ) / m by positivity]⟩
  have hkm_le : (k : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hk_hi.le)
  have hloc_tight : IsInLocalQuasiEps ε ((k : ℝ) / m) ((k : ℝ) / m) P₁ Q₀ := by
    dsimp only [P₁, Q₀]
    rw [categoricalMeasure_catPerturbedSimplex_eq, categoricalMeasure_catUniformSimplex_eq]
    exact (isInLocalQuasiEps_iff_ratio_bounds hε_pos (div_pos hk_pos hm_pos)
      (div_pos hk_pos hm_pos) (catPerturbedPMF_nonneg hn hm) (catPerturbedPMF_sum hn)
      (catUniformPMF_pos hn) (catUniformPMF_sum hn)).mpr hratios_tight
  have hloc_one : IsInLocalQuasiEps ε 1 1 P₁ Q₀ := by
    dsimp only [P₁, Q₀]
    rw [categoricalMeasure_catPerturbedSimplex_eq, categoricalMeasure_catUniformSimplex_eq]
    exact (isInLocalQuasiEps_iff_ratio_bounds hε_pos one_pos one_pos
      (catPerturbedPMF_nonneg hn hm) (catPerturbedPMF_sum hn)
      (catUniformPMF_pos hn) (catUniformPMF_sum hn)).mpr fun i ↦ by
        have := hratios_tight i; have := mul_le_mul_of_nonneg_right hkm_le hε_pos.le
        exact ⟨by linarith, by linarith⟩
  have hmε : 0 < 1 - (1 : ℝ) * ε := by
    dsimp [ε]; rw [one_mul, sub_pos, div_lt_one hk_pos]; linarith
  have hc1 : ε * 1 / (3 * (1 - 1 * ε) ^ 2) ≤ 1 := by
    dsimp [ε]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hk_gt.le] :
        9 / 10 ≤ 1 - 1 * (1 / (k : ℝ))) 2
    rw [div_le_one (mul_pos three_pos (sq_pos_of_pos hmε))]; nlinarith
  have hrev := (kl_reverse_pinsker_sandwich hloc_one hmε hc1).1
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (klDivBase2 P₁ Q₀ * deltaCoeff ε P₁ Q₀ * Real.log 2) =
      Real.sqrt (deltaCoeff ε P₁ Q₀ * klDivBase2 P₁ Q₀ * Real.log 2 /
        (2 * (1 + 1) * (max (1 : ℝ) 1) ^ 2)) := by
    rw [max_self, one_pow, mul_one, hhalf, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hme_tight : ((k : ℝ) / m) * ε = 1 / (m : ℝ) := by dsimp [ε]; field_simp [hk_pos.ne']
  have hmε_tight : 0 < 1 - ((k : ℝ) / m) * ε := by
    rw [hme_tight, sub_pos, div_lt_one hm_pos]; linarith
  have hc_tight : (1 / (k : ℝ)) * ((k : ℝ) / m) /
      (3 * (1 - ((k : ℝ) / m) * (1 / (k : ℝ))) ^ 2) ≤ cTight := by
    rw [show (1 / (k : ℝ)) * ((k : ℝ) / m) = ((k : ℝ) / m) * ε by dsimp [ε]; ring, hme_tight]
  have hkl_tight :=
    categorical_kl_ub_of_local hn hm hk_lo hloc_tight hmε_tight hc_tight (max_self _)
  rw [show (1 + cTight) * ((k : ℝ) / m) ^ 2 / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) =
    (1 + cTight) / ((n : ℝ) * (m : ℝ) ^ 2 * Real.log 2) by
    field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne', hlog2.ne']] at hkl_tight
  exact ⟨hdelta, hloc_tight, hloc_one, hsqrt ▸ hrev, hkl_tight⟩

/-- In the categorical example (`γ = 1` neighborhood at `ε = 1 / k`), reverse Pinsker gives
`klDivBase2 P₁ Q₀ ≤ (1 + c) / (n * k ^ 2 * Real.log 2)`, and Sason–Verdú's finite-alphabet
bound satisfies `2 / ((2 + m ^ 2 * n) * Real.log 2) ≤ Real.logb 2 (1 + 2 / (m ^ 2 * n))`.
Whenever `2 * k ^ 2 > (1 + c) * m ^ 2 + 2 * (1 + c) / n`, the reverse Pinsker upper bound is
strictly tighter. -/
theorem categorical_reverse_pinsker_lt_verdu_logb (n m k : ℕ) (hn : 2 < n) (hm : max 10 n < m)
    (hk_lo : 10 < k) (hk_hi : k < m) {c : ℝ}
    (hc : (1 / (k : ℝ)) / (3 * (1 - 1 / (k : ℝ)) ^ 2) ≤ c) :
    let P₁ := TauCeti.Probability.categoricalMeasure (catPerturbedSimplex n m hn hm)
    let Q₀ := TauCeti.Probability.categoricalMeasure (catUniformSimplex n hn)
    klDivBase2 P₁ Q₀ ≤ (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) ∧
      klDivBase2 P₁ Q₀ ≤ Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) ∧
      2 / ((2 + (m : ℝ) ^ 2 * n) * Real.log 2) ≤ Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) ∧
      ((2 : ℝ) * (k : ℝ) ^ 2 > (1 + c) * (m : ℝ) ^ 2 + 2 * (1 + c) / n →
        (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) <
          Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n))) := by
  intro P₁ Q₀
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos := nat_pos_of_ten_lt (lt_of_le_of_lt (le_max_left 10 n) hm)
  have hk_pos := nat_pos_of_ten_lt hk_lo
  have hk_gt : (10 : ℝ) < k := by exact_mod_cast hk_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmε : 0 < 1 - (1 : ℝ) * (1 / (k : ℝ)) := by
    rw [one_mul]; exact sub_pos.mpr ((div_lt_one hk_pos).mpr (by linarith))
  obtain ⟨htv, _⟩ := categorical_probTvDist_and_chiSqDivReal n m hn hm
  obtain ⟨_, _, hloc_one, _, _⟩ := categorical_neighborhood_and_delta n m k hn hm hk_lo hk_hi
  have hkl_ub : klDivBase2 P₁ Q₀ ≤ (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) := by
    simpa using categorical_kl_ub_of_local hn hm hk_lo hloc_one hmε
      (by simpa using hc) (max_self 1)
  have hQ_le : ∀ i : Fin n, 1 / (n : ℝ) ≤ Q₀.real {i} := fun i ↦ by
    rw [catUniformSimplex_real]; dsimp [catUniformPMF]; exact le_rfl
  have hlogb_ub := klDivBase2_le_logb_two_one_add_tv_sq_div
    (P₁ := P₁) (P₀ := Q₀) (qMin := 1 / (n : ℝ)) (by positivity) hQ_le
  rw [htv, show 2 * (1 / ((m : ℝ) * n)) ^ 2 / (1 / (n : ℝ)) = 2 / ((m : ℝ) ^ 2 * n) by
    field_simp [hn_pos.ne', hm_pos.ne']] at hlogb_ub
  have hlog_ineq : 2 / ((2 + (m : ℝ) ^ 2 * n) * Real.log 2) ≤
      Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) := by
    set x : ℝ := 2 / ((m : ℝ) ^ 2 * n)
    have h1x : 0 < 1 + x := by positivity
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at hlog_inv
    have hx_le : x / (1 + x) ≤ Real.log (1 + x) := by
      have : -((1 + x)⁻¹ - 1) = x / (1 + x) := by field_simp [h1x.ne']; ring
      linarith
    rw [Real.logb, ← show x / (1 + x) / Real.log 2 = 2 / ((2 + (m : ℝ) ^ 2 * n) * Real.log 2) by
      dsimp [x]; field_simp [hn_pos.ne', hm_pos.ne', hlog2.ne']; ring]
    exact div_le_div_of_nonneg_right hx_le hlog2.le
  refine ⟨hkl_ub, hlogb_ub, hlog_ineq, fun hcond ↦ ?_⟩
  have hc_nn : 0 ≤ c := (div_nonneg (by positivity) (by positivity)).trans hc
  have hlt : (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) <
      2 / ((2 + (m : ℝ) ^ 2 * n) * Real.log 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : (1 + c) * (2 + (m : ℝ) ^ 2 * n) < 2 * n * (k : ℝ) ^ 2 := by
      have hmul_n := mul_lt_mul_of_pos_right hcond hn_pos
      have hl : ((1 + c) * (m : ℝ) ^ 2 + 2 * (1 + c) / n) * n =
          (1 + c) * (2 + (m : ℝ) ^ 2 * n) := by field_simp [hn_pos.ne']; ring
      linarith
    linarith [mul_lt_mul_of_pos_right hmul hlog2]
  exact hlt.trans_le hlog_ineq

/-- For `c = 1`, the comparison threshold fails whenever `k < m`, and Sason–Verdú's
logarithmic bound is strictly tighter than the `c = 1` reverse Pinsker upper bound. -/
theorem categorical_c_one_fails_of_lt (n m k : ℕ) (hn : 2 < n) (hm : max 10 n < m)
    (hk_lo : 10 < k) (hk_hi : k < m) :
    ¬ ((2 : ℝ) * (k : ℝ) ^ 2 > (1 + (1 : ℝ)) * (m : ℝ) ^ 2 + 2 * (1 + (1 : ℝ)) / n) ∧
      Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) <
        (1 + (1 : ℝ)) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) := by
  have hn_pos := nat_pos_of_two_lt hn
  have hm_pos := nat_pos_of_ten_lt (lt_of_le_of_lt (le_max_left 10 n) hm)
  have hk_pos := nat_pos_of_ten_lt hk_lo
  have hk_lt_m : (k : ℝ) < m := by exact_mod_cast hk_hi
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun hgt ↦ ?_, ?_⟩
  · have hk2 : (k : ℝ) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
    have : (0 : ℝ) < 4 / n := by positivity
    linarith
  · have hx_pos : 0 < 2 / ((m : ℝ) ^ 2 * n) := by positivity
    have hlog_lt : Real.log (1 + 2 / ((m : ℝ) ^ 2 * n)) < 2 / ((m : ℝ) ^ 2 * n) := by
      linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 2 / ((m : ℝ) ^ 2 * n))
        (by linarith)]
    have h1 : Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) <
        (1 + (1 : ℝ)) / ((n : ℝ) * (m : ℝ) ^ 2 * Real.log 2) := by
      rw [Real.logb]
      exact (div_lt_div_of_pos_right hlog_lt hlog2).trans_eq
        (by field_simp [hn_pos.ne', hm_pos.ne', hlog2.ne']; ring)
    have h2 : (1 + (1 : ℝ)) / ((n : ℝ) * (m : ℝ) ^ 2 * Real.log 2) <
        (1 + (1 : ℝ)) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) := by
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
      have hk2 : (k : ℝ) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_pos hn_pos hlog2]
    exact h1.trans h2

/-- Concrete categorical witness `(n = 3, m = 100, k = 90)` with tight
`c = (1 / 90) / (3 * (1 - 1 / 90) ^ 2)` where every assumption holds and the local reverse
Pinsker upper bound is strictly tighter than Sason–Verdú's finite-alphabet logarithmic bound. -/
theorem exists_categorical_reverse_pinsker_tighter_witness :
    let n : ℕ := 3
    let m : ℕ := 100
    let k : ℕ := 90
    let c : ℝ := (1 / (k : ℝ)) / (3 * (1 - 1 / (k : ℝ)) ^ 2)
    2 < n ∧ max 10 n < m ∧ 10 < k ∧ k < m ∧
      let P₁ := TauCeti.Probability.categoricalMeasure
        (catPerturbedSimplex n m (by decide) (by decide))
      let Q₀ := TauCeti.Probability.categoricalMeasure (catUniformSimplex n (by decide))
      klDivBase2 P₁ Q₀ ≤ (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) ∧
        (1 + c) / ((n : ℝ) * (k : ℝ) ^ 2 * Real.log 2) <
          Real.logb 2 (1 + 2 / ((m : ℝ) ^ 2 * n)) := by
  intro n m k c
  have hcomp := categorical_reverse_pinsker_lt_verdu_logb n m k (by decide) (by decide)
    (by decide) (by decide) (c := c) le_rfl
  refine ⟨by decide, by decide, by decide, by decide, hcomp.1, hcomp.2.2.2 ?_⟩
  norm_num [n, m, k, c]

end DiscreteAndCategorical

end Papers.arxiv_2406_00939
