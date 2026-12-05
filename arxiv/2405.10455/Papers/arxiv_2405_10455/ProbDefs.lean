module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.ChainDefs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import PaperLib.Probability.Tightness

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Probabilistic delay statistics, consistency predicates, and moment bridges

Delay probabilities `q_i`, `p_i`, `p_i^*`, renewal return probabilities `r_n` and `v_n`,
aperiodicity, preference configurations (i)-(ii), strong and weak consistency criteria, and
tail-sum / moment equivalences for subtractive random forests.

## Main declarations

* `qProb`, `pProb`, `pStarProb`, `rProb`, `minLaw`, `vProb`, `IsAperiodicDist`:
  delay distribution statistics and canonical product-space hitting probabilities.
* `IsConfigOne`, `IsConfigTwo`, `IsWeaklyConsistentConfigOne`,
  `IsStronglyConsistentConfigOne`, `IsWeaklyConsistentConfigTwo`,
  `IsStronglyConsistentConfigTwo`, `IsWeaklyConsistentConfigThree`,
  `IsStronglyConsistentConfigThree`: configurations and consistency definitions.
* `measureReal_min_ge_eq_pow`, `integrable_natCast_iff_summable_tail`,
  `integrable_min_iff_summable_tail_pow`, `integrable_min_two_iff`:
  moment-tail-sum equivalences and minimum-tail identities.

## Source correspondence

* Section 1.1 (`Surf2arXiv.tex:280-365`): `q_i`, `p_i`, `r_n`, configurations (i)-(iii).
* Section 1.3 (`Surf2arXiv.tex:426-434`): strong and weak consistency definitions.
* Section 4.1 (`Surf2arXiv.tex:744,793`): `v_n` and `p_n^*`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Delay probabilities and renewal quantities -/

/-- Point mass probability `q_i = P(Z = i)` for a delay law `μ` on `ℕ`. -/
def qProb (μ : Measure ℕ) (i : ℕ) : ℝ :=
  μ.real {i}

lemma qProb_def (μ : Measure ℕ) (i : ℕ) : qProb μ i = μ.real {i} := by
  unfold qProb
  rfl

/-- Tail probability `p_i = P(Z ≥ i)` for a delay law `μ` on `ℕ`. -/
def pProb (μ : Measure ℕ) (i : ℕ) : ℝ :=
  μ.real (Set.Ici i)

lemma pProb_def (μ : Measure ℕ) (i : ℕ) : pProb μ i = μ.real (Set.Ici i) := by
  unfold pProb
  rfl

/-- Maximum-delay tail probability `p_i^* = P(max_{1 ≤ j ≤ c} Z^(j) ≥ i) = 1 - (1 - p_i)^c`. -/
def pStarProb (c : ℕ) (μ : Measure ℕ) (i : ℕ) : ℝ :=
  1 - (1 - pProb μ i) ^ c

lemma pStarProb_def (c : ℕ) (μ : Measure ℕ) (i : ℕ) :
    pStarProb c μ i = 1 - (1 - pProb μ i) ^ c := by
  unfold pStarProb
  rfl

lemma pStarProb_two (μ : Measure ℕ) (i : ℕ) :
    pStarProb 2 μ i = 2 * pProb μ i - (pProb μ i) ^ 2 := by
  rw [pStarProb_def]
  ring

lemma qProb_nonneg (μ : Measure ℕ) (i : ℕ) : 0 ≤ qProb μ i :=
  measureReal_nonneg

lemma pProb_nonneg (μ : Measure ℕ) (i : ℕ) : 0 ≤ pProb μ i :=
  measureReal_nonneg

lemma pProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) : pProb μ i ≤ 1 :=
  measureReal_le_one

lemma pProb_anti (μ : Measure ℕ) [IsFiniteMeasure μ] {i j : ℕ} (hij : i ≤ j) :
    pProb μ j ≤ pProb μ i :=
  measureReal_mono (Set.Ici_subset_Ici.2 hij)

lemma pProb_sub_succ (μ : Measure ℕ) [IsFiniteMeasure μ] (i : ℕ) :
    pProb μ i - pProb μ (i + 1) = qProb μ i := by
  rw [pProb_def, pProb_def, qProb_def]
  have hunion : Set.Ici i = {i} ∪ Set.Ici (i + 1) := by
    ext k
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint ({i} : Set ℕ) (Set.Ici (i + 1)) := by
    simp
  rw [hunion, measureReal_union hdisj measurableSet_Ici]
  ring

lemma pProb_le_pStarProb {c : ℕ} (hc : 1 ≤ c) (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    pProb μ i ≤ pStarProb c μ i := by
  rw [pStarProb_def]
  have hp0 : 0 ≤ 1 - pProb μ i := sub_nonneg.2 (pProb_le_one μ i)
  have hp1 : 1 - pProb μ i ≤ 1 := sub_le_self 1 (pProb_nonneg μ i)
  have hpow : (1 - pProb μ i) ^ c ≤ 1 - pProb μ i := by
    calc (1 - pProb μ i) ^ c ≤ (1 - pProb μ i) ^ 1 := pow_le_pow_of_le_one hp0 hp1 hc
      _ = 1 - pProb μ i := pow_one _
  linarith

lemma pStarProb_le_mul_pProb (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    pStarProb c μ i ≤ (c : ℝ) * pProb μ i := by
  rw [pStarProb_def]
  have hp0 : 0 ≤ pProb μ i := pProb_nonneg μ i
  have hp1 : pProb μ i ≤ 1 := pProb_le_one μ i
  have hber : 1 - (c : ℝ) * pProb μ i ≤ (1 - pProb μ i) ^ c := by
    induction c with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, Nat.cast_succ]
      have h1m : 0 ≤ 1 - pProb μ i := sub_nonneg.2 hp1
      nlinarith [sq_nonneg (pProb μ i)]
  linarith

lemma pStarProb_nonneg (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    0 ≤ pStarProb c μ i := by
  rw [pStarProb_def]
  have h0 : 0 ≤ 1 - pProb μ i := sub_nonneg.2 (pProb_le_one μ i)
  have h1 : 1 - pProb μ i ≤ 1 := sub_le_self 1 (pProb_nonneg μ i)
  exact sub_nonneg.2 (pow_le_one₀ h0 h1)

lemma pStarProb_le_one (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    pStarProb c μ i ≤ 1 := by
  rw [pStarProb_def]
  have h0 : 0 ≤ 1 - pProb μ i := sub_nonneg.2 (pProb_le_one μ i)
  exact sub_le_self 1 (pow_nonneg h0 c)

/-- Aperiodicity of a delay distribution on `ℕ`: the gcd of its support `{n | 0 < μ {n}}` is `1`. -/
def IsAperiodicDist (μ : Measure ℕ) : Prop :=
  Nat.setGcd {n : ℕ | 0 < μ {n}} = 1

lemma isAperiodicDist_def (μ : Measure ℕ) :
    IsAperiodicDist μ = (Nat.setGcd {n : ℕ | 0 < μ {n}} = 1) := by
  unfold IsAperiodicDist
  rfl

/-- One-choice hitting probability `r_n = P(0 ∈ T_n^Z)` defined canonically from the marginal
law `μ` on the i.i.d. product measure `Measure.infinitePi (fun _ : ℕ => μ)`. -/
def rProb (μ : Measure ℕ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n}

lemma rProb_def (μ : Measure ℕ) (n : ℕ) :
    rProb μ n = (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n} := by
  unfold rProb
  rfl

@[simp]
lemma rProb_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] : rProb μ 0 = 1 := by
  rw [rProb_def]
  have hset : {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x (0 : ℕ)} = Set.univ := by
    ext x
    simp
  rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]

lemma rProb_nonneg (μ : Measure ℕ) (n : ℕ) : 0 ≤ rProb μ n :=
  measureReal_nonneg

lemma rProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) : rProb μ n ≤ 1 :=
  measureReal_le_one

/-- Distribution of `min_{1 ≤ i ≤ c} Z^(i)` for `c` i.i.d. draws from `μ`. -/
def minLaw (c : ℕ) (μ : Measure ℕ) : Measure ℕ :=
  (Measure.pi fun _ : Fin c => μ).map fun x =>
    if h : (Finset.univ : Finset (Fin c)).Nonempty then Finset.univ.inf' h x else 0

lemma minLaw_def (c : ℕ) (μ : Measure ℕ) :
    minLaw c μ = (Measure.pi fun _ : Fin c => μ).map fun x =>
      if h : (Finset.univ : Finset (Fin c)).Nonempty then Finset.univ.inf' h x else 0 := by
  unfold minLaw
  rfl

instance instIsProbabilityMeasureMinLaw (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (minLaw c μ) := by
  rw [minLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; simp⟩

/-- Shortest-edge chain hitting probability `v_n = P(0 ∈ S_n)` in the `c`-choice model. -/
def vProb (c : ℕ) (μ : Measure ℕ) (n : ℕ) : ℝ :=
  rProb (minLaw c μ) n

lemma vProb_def (c : ℕ) (μ : Measure ℕ) (n : ℕ) :
    vProb c μ n = rProb (minLaw c μ) n := by
  unfold vProb
  rfl

@[simp]
lemma vProb_zero (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] : vProb c μ 0 = 1 :=
  rProb_zero (minLaw c μ)

/-! ### Configurations and consistency criteria -/

/-- Configuration (i) (`Surf2arXiv.tex:312`): `U_0 < U_{-1} < U_{-2} < ...`, so `U` is strictly
antitone on `{i : ℤ | i ≤ 0}`. -/
def IsConfigOne (u : ℤ → ℝ) : Prop :=
  StrictAntiOn u (Set.Iic 0)

lemma isConfigOne_iff {u : ℤ → ℝ} :
    IsConfigOne u ↔ ∀ i ≤ 0, ∀ j ≤ 0, i < j → u j < u i := by
  unfold IsConfigOne
  rfl

/-- Configuration (ii) (`Surf2arXiv.tex:313`): `U_0 > U_{-1} > U_{-2} > ...`, so `U` is strictly
monotone on `{i : ℤ | i ≤ 0}`. -/
def IsConfigTwo (u : ℤ → ℝ) : Prop :=
  StrictMonoOn u (Set.Iic 0)

lemma isConfigTwo_iff {u : ℤ → ℝ} :
    IsConfigTwo u ↔ ∀ i ≤ 0, ∀ j ≤ 0, i < j → u i < u j := by
  unfold IsConfigTwo
  rfl

/-- Weak consistency in configuration (i): `(R_n)_{n ≥ 1}` is tight (`Surf2arXiv.tex:431-432`). -/
def IsWeaklyConsistentConfigOne {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : ℕ → Ω → ℤ) : Prop :=
  IsTightFamily P atTop (fun n ω => (R (n + 1) ω : ℝ))

lemma isWeaklyConsistentConfigOne_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : ℕ → Ω → ℤ) :
    IsWeaklyConsistentConfigOne P R =
      IsTightFamily P atTop (fun n ω => (R (n + 1) ω : ℝ)) := by
  unfold IsWeaklyConsistentConfigOne
  rfl

/-- Strong consistency in configuration (i): `(R_n)_{n ≥ 1}` is almost surely bounded. -/
def IsStronglyConsistentConfigOne {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : ℕ → Ω → ℤ) : Prop :=
  ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(R n ω : ℝ)| ≤ C

lemma isStronglyConsistentConfigOne_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : ℕ → Ω → ℤ) :
    IsStronglyConsistentConfigOne P R =
      (∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(R n ω : ℝ)| ≤ C) := by
  unfold IsStronglyConsistentConfigOne
  rfl

/-- Weak consistency in configuration (ii): `L_n → -∞` in probability. -/
def IsWeaklyConsistentConfigTwo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℤ) : Prop :=
  ∀ M : ℤ, Tendsto (fun n : ℕ => P.real {ω | M ≤ L n ω}) atTop (𝓝 0)

lemma isWeaklyConsistentConfigTwo_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℤ) :
    IsWeaklyConsistentConfigTwo P L =
      (∀ M : ℤ, Tendsto (fun n : ℕ => P.real {ω | M ≤ L n ω}) atTop (𝓝 0)) := by
  unfold IsWeaklyConsistentConfigTwo
  rfl

/-- Strong consistency in configuration (ii): `L_n → -∞` almost surely. -/
def IsStronglyConsistentConfigTwo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℤ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => L n ω) atTop atBot

lemma isStronglyConsistentConfigTwo_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℤ) :
    IsStronglyConsistentConfigTwo P L =
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => L n ω) atTop atBot) := by
  unfold IsStronglyConsistentConfigTwo
  rfl

/-- Weak consistency in configuration (iii): `Λ_n → ∞` in probability. -/
def IsWeaklyConsistentConfigThree {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Λ : ℕ → Ω → ℕ) : Prop :=
  ∀ M : ℕ, Tendsto (fun n : ℕ => P.real {ω | Λ n ω ≤ M}) atTop (𝓝 0)

lemma isWeaklyConsistentConfigThree_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Λ : ℕ → Ω → ℕ) :
    IsWeaklyConsistentConfigThree P Λ =
      (∀ M : ℕ, Tendsto (fun n : ℕ => P.real {ω | Λ n ω ≤ M}) atTop (𝓝 0)) := by
  unfold IsWeaklyConsistentConfigThree
  rfl

/-- Strong consistency in configuration (iii): `Λ_n → ∞` almost surely. -/
def IsStronglyConsistentConfigThree {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Λ : ℕ → Ω → ℕ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Λ n ω) atTop atTop

lemma isStronglyConsistentConfigThree_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Λ : ℕ → Ω → ℕ) :
    IsStronglyConsistentConfigThree P Λ =
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Λ n ω) atTop atTop) := by
  unfold IsStronglyConsistentConfigThree
  rfl

lemma isStronglyConsistentConfigThree.weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℕ → Ω → ℕ}
    (hΛ : ∀ n, Measurable (Λ n))
    (hstrong : IsStronglyConsistentConfigThree P Λ) :
    IsWeaklyConsistentConfigThree P Λ := by
  rw [isWeaklyConsistentConfigThree_def]
  rw [isStronglyConsistentConfigThree_def] at hstrong
  intro M
  have hzero : P (⋂ N : ℕ, ⋃ n ≥ N, {ω | Λ n ω ≤ M}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hstrong] with ω hω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_exists, not_le]
    rw [tendsto_atTop_atTop] at hω
    obtain ⟨N, hN⟩ := hω (M + 1)
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  have hm : ∀ N : ℕ, MeasurableSet (⋃ n ≥ N, {ω | Λ n ω ≤ M}) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (hΛ n) measurableSet_Iic
  have hlim : Tendsto (fun N : ℕ => P (⋃ n ≥ N, {ω | Λ n ω ≤ M})) atTop
      (𝓝 (P (⋂ N : ℕ, ⋃ n ≥ N, {ω | Λ n ω ≤ M}))) := by
    refine tendsto_measure_iInter_atTop (fun N => (hm N).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro N₁ N₂ hN ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨n, hn, h⟩
    exact ⟨n, hN.trans hn, h⟩
  rw [hzero] at hlim
  have hlim_real :
      Tendsto (fun N : ℕ => (P (⋃ n ≥ N, {ω | Λ n ω ≤ M})).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) hlim_real
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨N, le_rfl, hω⟩

lemma isStronglyConsistentConfigTwo.weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → Ω → ℤ}
    (hL : ∀ n, Measurable (L n))
    (hstrong : IsStronglyConsistentConfigTwo P L) :
    IsWeaklyConsistentConfigTwo P L := by
  rw [isWeaklyConsistentConfigTwo_def]
  rw [isStronglyConsistentConfigTwo_def] at hstrong
  intro M
  have hzero : P (⋂ N : ℕ, ⋃ n ≥ N, {ω | M ≤ L n ω}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hstrong] with ω hω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_exists, not_le]
    rw [tendsto_atTop_atBot] at hω
    obtain ⟨N, hN⟩ := hω (M - 1)
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  have hm : ∀ N : ℕ, MeasurableSet (⋃ n ≥ N, {ω | M ≤ L n ω}) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (hL n) measurableSet_Ici
  have hlim : Tendsto (fun N : ℕ => P (⋃ n ≥ N, {ω | M ≤ L n ω})) atTop
      (𝓝 (P (⋂ N : ℕ, ⋃ n ≥ N, {ω | M ≤ L n ω}))) := by
    refine tendsto_measure_iInter_atTop (fun N => (hm N).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro N₁ N₂ hN ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨n, hn, h⟩
    exact ⟨n, hN.trans hn, h⟩
  rw [hzero] at hlim
  have hlim_real :
      Tendsto (fun N : ℕ => (P (⋃ n ≥ N, {ω | M ≤ L n ω})).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) hlim_real
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨N, le_rfl, hω⟩

lemma isStronglyConsistentConfigOne.weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ → Ω → ℤ}
    (hR : ∀ n, Measurable (R n))
    (hstrong : IsStronglyConsistentConfigOne P R) :
    IsWeaklyConsistentConfigOne P R := by
  rw [isWeaklyConsistentConfigOne_def, isTightFamily_def]
  rw [isStronglyConsistentConfigOne_def] at hstrong
  intro ε hε
  have hbound : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ, |(R (n + 1) ω : ℝ)| ≤ N := by
    filter_upwards [hstrong] with ω ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact ⟨N, fun n => (hC (n + 1) (by omega)).trans hN⟩
  have h_ae : P (⋂ N : ℕ, ⋃ n : ℕ, {ω | (N : ℝ) < |(R (n + 1) ω : ℝ)|}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hbound] with ω ⟨N, hN⟩
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_exists]
    exact ⟨N, fun n => not_lt.2 (hN n)⟩
  have hm : ∀ N : ℕ, MeasurableSet (⋃ n : ℕ, {ω | (N : ℝ) < |(R (n + 1) ω : ℝ)|}) := fun N =>
    MeasurableSet.iUnion fun n => by
      have hmeas : Measurable fun ω => |(R (n + 1) ω : ℝ)| :=
        (measurable_from_top : Measurable fun z : ℤ => |(z : ℝ)|).comp (hR (n + 1))
      exact hmeas measurableSet_Ioi
  have hlim : Tendsto (fun N : ℕ => P (⋃ n : ℕ, {ω | (N : ℝ) < |(R (n + 1) ω : ℝ)|})) atTop
      (𝓝 0) := by
    rw [← h_ae]
    refine tendsto_measure_iInter_atTop (fun N => (hm N).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro N₁ N₂ hN ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨n, hn⟩ := hω
    exact ⟨n, (Nat.cast_le (α := ℝ).2 hN).trans_lt hn⟩
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hlim) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨N, Nat.cast_nonneg N, Eventually.of_forall fun n => ?_⟩
  refine le_trans (measure_mono fun ω hω => ?_) (hN N le_rfl)
  simp only [Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  exact ⟨n, hω⟩

/-! ### Tail-sum and moment equivalence lemmas -/

lemma lintegral_id_eq_tsum_tail (μ : Measure ℕ) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ (Set.Ici (k + 1)) := by
  have heq : (fun n : ℕ => (n : ℝ≥0∞)) =
      fun n => ∑' k : ℕ, (Set.Ici (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) n := by
    ext n
    have hfin : ∑' k : ℕ, (Set.Ici (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) n =
        ∑ k ∈ Finset.range n, (Set.Ici (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) n := by
      refine tsum_eq_sum fun k hk => ?_
      have hkn : n ≤ k := by simpa using hk
      rw [Set.indicator_of_notMem (by simp; omega)]
    rw [hfin]
    have hsum : ∑ k ∈ Finset.range n, (Set.Ici (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) n =
        ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.1 hk
      simp [hkn]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  conv_lhs => rw [heq]
  rw [lintegral_tsum (f := fun k n => (Set.Ici (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) n)
    (fun k => (measurable_const.indicator measurableSet_Ici).aemeasurable)]
  refine tsum_congr fun k => ?_
  rw [lintegral_indicator measurableSet_Ici]
  simp

lemma lintegral_natCast_eq_tsum_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = ∑' k : ℕ, P {ω | k + 1 ≤ X ω} := by
  have h1 : ∫⁻ ω, (X ω : ℝ≥0∞) ∂P = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(P.map X) := by
    rw [lintegral_map measurable_from_top hX]
  rw [h1, lintegral_id_eq_tsum_tail]
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply hX measurableSet_Ici]
  rfl

lemma integrable_natCast_iff_summable_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    Integrable (fun ω => (X ω : ℝ)) P ↔ Summable (fun k : ℕ => P.real {ω | k + 1 ≤ X ω}) := by
  have hmeas : AEStronglyMeasurable (fun ω => (X ω : ℝ)) P :=
    (measurable_from_top.comp hX).aestronglyMeasurable
  have heq : (fun ω => ‖(X ω : ℝ)‖ₑ) = fun ω => (X ω : ℝ≥0∞) := by
    ext ω
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [Integrable, HasFiniteIntegral, heq, lintegral_natCast_eq_tsum_tail hX]
  simp only [hmeas, true_and]
  constructor
  · intro hlt
    have hne : (∑' k : ℕ, P {ω | k + 1 ≤ X ω}) ≠ ⊤ := hlt.ne
    have hsum := ENNReal.summable_toReal hne
    simpa only [measureReal_def] using hsum
  · intro hsum
    have hne : ∀ k : ℕ, P {ω | k + 1 ≤ X ω} ≠ ⊤ := fun _ => measure_ne_top _ _
    have hle : (∑' k : ℕ, P {ω | k + 1 ≤ X ω}) =
        ∑' k : ℕ, ENNReal.ofReal (P.real {ω | k + 1 ≤ X ω}) := by
      refine tsum_congr fun k => ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (hne k)]
    rw [hle, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum]
    exact ENNReal.ofReal_lt_top

lemma measure_min_ge_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (k : ℕ) :
    P {ω | k ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω)} =
      (P {ω | k ≤ Z 0 ω}) ^ c := by
  have hset : {ω | k ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω)} =
      ⋂ i : Fin c, (Z i) ⁻¹' Set.Ici k := by
    ext ω
    simp [Finset.le_inf'_iff]
  rw [hset]
  have hind : iIndep (fun i => MeasurableSpace.comap (Z i) inferInstance) P :=
    hindep.iIndep
  rw [hind.meas_iInter (fun i => ⟨Set.Ici k, measurableSet_Ici, rfl⟩)]
  have heq : ∀ i : Fin c, P (Z i ⁻¹' Set.Ici k) = P {ω | k ≤ Z 0 ω} := fun i => by
    have hmap := (hid i).map_eq
    have : P (Z i ⁻¹' Set.Ici k) = (P.map (Z i)) (Set.Ici k) :=
      (Measure.map_apply (hZ i) measurableSet_Ici).symm
    rw [this, hmap, Measure.map_apply (hZ 0) measurableSet_Ici]
    rfl
  simp [heq]

lemma measureReal_min_ge_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (k : ℕ) :
    P.real {ω | k ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω)} =
      (P.real {ω | k ≤ Z 0 ω}) ^ c := by
  simp only [measureReal_def, measure_min_ge_eq_pow hZ hindep hid k, ENNReal.toReal_pow]

lemma integrable_min_iff_summable_tail_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    Integrable (fun ω => ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω) : ℕ) : ℝ)) P ↔
      Summable (fun k : ℕ => (P.real {ω | k + 1 ≤ Z 0 ω}) ^ c) := by
  have hm : Measurable fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω) :=
    (measurable_of_countable (f := fun x : Fin c → ℕ =>
      Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 hZ)
  rw [integrable_natCast_iff_summable_tail hm]
  simp_rw [measureReal_min_ge_eq_pow hZ hindep hid]

lemma measureReal_min_two_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : Ω → ℕ} (hZ : Measurable Z) (hW : Measurable W)
    (hindep : IndepFun Z W P) (hid : IdentDistrib W Z P P) (k : ℕ) :
    P.real {ω | k ≤ min (Z ω) (W ω)} = (P.real {ω | k ≤ Z ω}) ^ 2 := by
  have hset : {ω | k ≤ min (Z ω) (W ω)} = (Z ⁻¹' Set.Ici k) ∩ (W ⁻¹' Set.Ici k) := by
    ext ω
    simp [le_min_iff]
  rw [hset, measureReal_def,
    hindep.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici,
    ENNReal.toReal_mul]
  have hw : P (W ⁻¹' Set.Ici k) = P (Z ⁻¹' Set.Ici k) := by
    rw [← Measure.map_apply hW measurableSet_Ici, hid.map_eq,
      Measure.map_apply hZ measurableSet_Ici]
  rw [hw, sq]
  rfl

lemma integrable_min_two_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z W : Ω → ℕ} (hZ : Measurable Z) (hW : Measurable W)
    (hindep : IndepFun Z W P) (hid : IdentDistrib W Z P P) :
    Integrable (fun ω => ((min (Z ω) (W ω) : ℕ) : ℝ)) P ↔
      Summable (fun k : ℕ => (P.real {ω | k + 1 ≤ Z ω}) ^ 2) := by
  rw [integrable_natCast_iff_summable_tail (hZ.min hW)]
  simp_rw [measureReal_min_two_ge hZ hW hindep hid]

lemma minLaw_apply_singleton_pos_iff {c : ℕ} [NeZero c] {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (k : ℕ) :
    0 < minLaw c μ {k} ↔ 0 < μ {k} := by
  rw [minLaw_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  have hpi : ∀ i : Fin c, (Measure.pi fun _ : Fin c => μ) {x | x i = k} = μ {k} := by
    intro i
    have heq : {x : Fin c → ℕ | x i = k} =
        Set.univ.pi (Function.update (fun _ : Fin c => (Set.univ : Set ℕ)) i ({k} : Set ℕ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx j
        by_cases hji : j = i
        · subst hji; simpa using hx
        · simp [Function.update_of_ne hji]
      · intro hx
        simpa using hx i
    rw [heq, Measure.pi_pi]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj, measure_univ]) (by simp)]
    simp
  constructor
  · intro hpos
    by_contra h0
    have hmu0 : μ {k} = 0 := le_antisymm (not_lt.1 h0) (by simp)
    have hsub : (fun x : Fin c → ℕ =>
        if h : (Finset.univ : Finset (Fin c)).Nonempty then Finset.univ.inf' h x else 0) ⁻¹'
        {k} ⊆ ⋃ i : Fin c, {x : Fin c → ℕ | x i = k} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.univ_nonempty,
        ↓reduceDIte] at hx
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
      exact Set.mem_iUnion.2 ⟨i, by simp [← hi, hx]⟩
    have hzero : (Measure.pi fun _ : Fin c => μ) (⋃ i : Fin c, {x : Fin c → ℕ | x i = k}) = 0 :=
      measure_iUnion_null fun i => by rw [hpi i, hmu0]
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) (by simp))
  · intro hpos
    have hsub : Set.univ.pi (fun _ : Fin c => ({k} : Set ℕ)) ⊆
        (fun x : Fin c → ℕ =>
          if h : (Finset.univ : Finset (Fin c)).Nonempty then Finset.univ.inf' h x else 0) ⁻¹'
          {k} := by
      intro x hx
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_true_left] at hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.univ_nonempty, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le x (Finset.mem_univ 0)).trans (by simp [hx 0])
      · exact Finset.le_inf' _ _ fun i _ => by simp [hx i]
    have hmeas : (Measure.pi fun _ : Fin c => μ)
        (Set.univ.pi (fun _ : Fin c => ({k} : Set ℕ))) = (μ {k}) ^ c := by
      rw [Measure.pi_pi]
      simp
    have hpow : 0 < (μ {k}) ^ c := ENNReal.pow_pos hpos c
    exact hpow.trans_le (hmeas ▸ measure_mono hsub)

lemma minLaw_zero_eq_zero {c : ℕ} [NeZero c] {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) :
    minLaw c μ {0} = 0 := by
  by_contra hne
  exact (lt_irrefl 0) (((minLaw_apply_singleton_pos_iff 0).mp (pos_iff_ne_zero.2 hne)).trans_eq h0)

lemma isAperiodicDist_minLaw_iff {c : ℕ} [NeZero c] {μ : Measure ℕ} [IsProbabilityMeasure μ] :
    IsAperiodicDist (minLaw c μ) ↔ IsAperiodicDist μ := by
  simp only [isAperiodicDist_def]
  have hset : {n : ℕ | 0 < minLaw c μ {n}} = {n : ℕ | 0 < μ {n}} := by
    ext n
    exact minLaw_apply_singleton_pos_iff n
  rw [hset]

lemma rProb_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (n : ℕ) :
    P.real {ω | (0 : ℤ) ∈ zChain (fun k => Z k ω) n} = rProb (P.map (Z 0)) n := by
  rw [rProb_def]
  let Φ : Ω → (ℕ → ℕ) := fun ω k => Z k ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 hZ
  have hfun : (fun k => P.map (Z k)) = fun _ => P.map (Z 0) :=
    funext fun k => (hid k).map_eq
  have hmap : P.map Φ = Measure.infinitePi (fun _ : ℕ => P.map (Z 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hZ, hfun]
  have hmset : MeasurableSet {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n} := by
    have h := measurable_zChain_mem (fun k => measurable_pi_apply (X := fun _ : ℕ => ℕ) k) 0 n
    have h' := h (measurableSet_singleton true)
    convert h' using 1
    ext x
    simp
  change (P (Φ ⁻¹' {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n})).toReal =
    ((Measure.infinitePi fun _ : ℕ => P.map (Z 0)) {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n}).toReal
  rw [← hmap, Measure.map_apply hΦ hmset]

lemma minLaw_eq_map_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    P.map (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω)) =
      minLaw c (P.map (Z 0)) := by
  rw [minLaw_def]
  let g : (Fin c → ℕ) → ℕ := fun x =>
    if h : (Finset.univ : Finset (Fin c)).Nonempty then Finset.univ.inf' h x else 0
  have heq : (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i ω)) =
      g ∘ (fun ω i => Z i ω) := by
    ext ω
    simp [g]
  rw [heq, ← Measure.map_map (measurable_of_countable _) (measurable_pi_iff.2 hZ)]
  have hfun : (fun i => P.map (Z i)) = fun _ => P.map (Z 0) :=
    funext fun i => (hid i).map_eq
  rw [hindep.map_fun_eq_pi_map fun i => (hZ i).aemeasurable, hfun]

lemma minLaw_two_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℕ} (hZ : Measurable Z) (hW : Measurable W)
    (hindep : IndepFun Z W P) (hid : IdentDistrib W Z P P) :
    P.map (fun ω => min (Z ω) (W ω)) = minLaw 2 (P.map Z) := by
  rw [minLaw_def]
  have hmin1 :
      (fun ω => min (Z ω) (W ω)) = (fun p : ℕ × ℕ => min p.1 p.2) ∘ (fun ω => (Z ω, W ω)) :=
    rfl
  rw [hmin1, ← Measure.map_map (measurable_of_countable _) (hZ.prodMk hW)]
  rw [hindep.map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable, hid.map_eq]
  have hpi2 := (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => P.map Z)).map_eq
  rw [← hpi2, Measure.map_map (measurable_of_countable (f := fun p : ℕ × ℕ => min p.1 p.2))
    (MeasurableEquiv.piFinTwo _).measurable]
  congr 1

lemma measurableSet_zChain_mem (m n : ℤ) :
    MeasurableSet {x : ℕ → ℕ | m ∈ zChain x n} := by
  have h := measurable_zChain_mem (fun k => measurable_pi_apply (X := fun _ : ℕ => ℕ) k) m n
  have h' := h (measurableSet_singleton true)
  convert h' using 1
  ext x
  simp

lemma rProb_succ (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0) (n : ℕ) :
    rProb μ (n + 1) = ∑ i ∈ Finset.Icc 1 (n + 1), qProb μ i * rProb μ (n + 1 - i) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have heval0 : P₀ {x : ℕ → ℕ | x (n + 1) = 0} = 0 := by
    have hmap : P₀.map (fun x : ℕ → ℕ => x (n + 1)) = μ :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (n + 1)
    change P₀ ((fun x : ℕ → ℕ => x (n + 1)) ⁻¹' {0}) = 0
    rw [← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton 0), hmap, h0]
  let A : ℕ → Set (ℕ → ℕ) := fun i =>
    {x : ℕ → ℕ | x (n + 1) = i} ∩ {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x ((n + 1 - i : ℕ) : ℤ)}
  have hS_eq : ({x : ℕ → ℕ | (0 : ℤ) ∈ zChain x ((n + 1 : ℕ) : ℤ)} : Set (ℕ → ℕ)) =ᵐ[P₀]
      ⋃ i ∈ Finset.Icc 1 (n + 1), A i := by
    have hpos : ∀ᵐ x ∂P₀, 1 ≤ x (n + 1) := by
      rw [ae_iff]
      have hset : {a : ℕ → ℕ | ¬1 ≤ a (n + 1)} = {x : ℕ → ℕ | x (n + 1) = 0} := by
        ext x
        simp [Nat.one_le_iff_ne_zero]
      rw [hset]
      exact heval0
    filter_upwards [hpos] with x hx
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, A]
    rw [zChain_pos x (by omega), Finset.mem_insert]
    have hneq : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ) := by omega
    simp only [hneq, false_or]
    have hmax : max (1 : ℤ) ((x ((n + 1 : ℕ) : ℤ).toNat : ℕ) : ℤ) = (x (n + 1) : ℤ) := by
      rw [Int.toNat_natCast]
      omega
    rw [hmax]
    constructor
    · intro hmem
      by_cases hlt : n + 1 < x (n + 1)
      · exfalso
        have hneg : ((n + 1 : ℕ) : ℤ) - (x (n + 1) : ℤ) ≤ 0 := by omega
        rw [zChain_le_zero x hneg, Finset.mem_singleton] at hmem
        omega
      · refine ⟨x (n + 1), Finset.mem_Icc.2 ⟨hx, not_lt.1 hlt⟩, rfl, ?_⟩
        convert hmem using 2
        omega
    · rintro ⟨i, hi, hxi, hmem⟩
      rw [Finset.mem_Icc] at hi
      rw [hxi]
      convert hmem using 2
      omega
  have hmeasA : ∀ i, MeasurableSet (A i) := fun i => by
    change MeasurableSet (((fun x : ℕ → ℕ => x (n + 1)) ⁻¹' {i}) ∩
      {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x ((n + 1 - i : ℕ) : ℤ)})
    exact ((measurable_pi_apply (X := fun _ : ℕ => ℕ) (n + 1)) (measurableSet_singleton i)).inter
      (measurableSet_zChain_mem 0 _)
  have hdisj : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x hxi hxj => hij (hxi.1.symm.trans hxj.1)
  have hind : IndepFun (fun x : ℕ → ℕ => (Set.Iic n).domRestrict x)
      (fun x : ℕ → ℕ => ({n + 1} : Set ℕ).domRestrict x) P₀ :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ => μ)
      (by simp [Set.disjoint_left]; omega)
  have hprobA : ∀ i ∈ Finset.Icc 1 (n + 1), P₀.real (A i) = qProb μ i * rProb μ (n + 1 - i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    let S₁ : Set (Set.Iic n → ℕ) :=
      {y | (0 : ℤ) ∈ zChain (fun k => if hk : k ≤ n then y ⟨k, hk⟩ else 0) ((n + 1 - i : ℕ) : ℤ)}
    let S₂ : Set (({n + 1} : Set ℕ) → ℕ) :=
      (fun y : ({n + 1} : Set ℕ) → ℕ => y ⟨n + 1, Set.mem_singleton _⟩) ⁻¹' {i}
    have hS₁ : MeasurableSet S₁ := by
      have hm : Measurable (fun y : Set.Iic n → ℕ =>
          decide ((0 : ℤ) ∈ zChain (fun k => if hk : k ≤ n then y ⟨k, hk⟩ else 0)
            ((n + 1 - i : ℕ) : ℤ))) :=
        measurable_zChain_mem (fun k => by
          by_cases hk : k ≤ n
          · simp only [hk, ↓reduceDIte]
            exact measurable_pi_apply (X := fun _ : Set.Iic n => ℕ) (⟨k, hk⟩ : Set.Iic n)
          · simp only [hk, ↓reduceDIte]
            exact measurable_const) 0 _
      have h' := hm (measurableSet_singleton true)
      convert h' using 1
      ext y
      simp [S₁]
    have hS₂ : MeasurableSet S₂ :=
      (measurable_pi_apply (X := fun _ : ({n + 1} : Set ℕ) => ℕ)
        (⟨n + 1, Set.mem_singleton _⟩ : ({n + 1} : Set ℕ))) (measurableSet_singleton i)
    have hpre1 : (fun x : ℕ → ℕ => (Set.Iic n).domRestrict x) ⁻¹' S₁ =
        {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x ((n + 1 - i : ℕ) : ℤ)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.domRestrict_apply, S₁]
      rw [zChain_congr]
      intro k hk1 hk2
      rw [Int.toNat_natCast] at hk2
      have hk : k ≤ n := by omega
      simp [hk]
    have hpre2 : (fun x : ℕ → ℕ => ({n + 1} : Set ℕ).domRestrict x) ⁻¹' S₂ =
        {x : ℕ → ℕ | x (n + 1) = i} := by
      ext x
      simp [S₂]
    have hA_eq : A i = ((fun x : ℕ → ℕ => ({n + 1} : Set ℕ).domRestrict x) ⁻¹' S₂) ∩
        ((fun x : ℕ → ℕ => (Set.Iic n).domRestrict x) ⁻¹' S₁) := by
      rw [hpre1, hpre2]
    have hmul := hind.symm.measure_inter_preimage_eq_mul S₂ S₁ hS₂ hS₁
    rw [← hA_eq] at hmul
    have hmap_eval : P₀ {x : ℕ → ℕ | x (n + 1) = i} = μ {i} := by
      have hmap : P₀.map (fun x : ℕ → ℕ => x (n + 1)) = μ :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (n + 1)
      change P₀ ((fun x : ℕ → ℕ => x (n + 1)) ⁻¹' {i}) = μ {i}
      rw [← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton i), hmap]
    rw [measureReal_def, hmul, ENNReal.toReal_mul, hpre2, hpre1, hmap_eval]
    rfl
  rw [rProb_def]
  change P₀.real {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x ((n + 1 : ℕ) : ℤ)} = _
  rw [measureReal_congr hS_eq, measureReal_def, measure_biUnion_finset hdisj (fun i _ => hmeasA i),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← measureReal_def]
  exact hprobA i hi

lemma rProb_succ_eq_sum_range (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (n : ℕ) :
    rProb μ (n + 1) = ∑ j ∈ Finset.range (n + 1), qProb μ (j + 1) * rProb μ (n - j) := by
  rw [rProb_succ μ h0 n]
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : i - 1 + 1 = i := by omega
    have h2 : n - (i - 1) = n + 1 - i := by omega
    rw [h1, h2]

end Papers.arxiv_2405_10455

end

end
