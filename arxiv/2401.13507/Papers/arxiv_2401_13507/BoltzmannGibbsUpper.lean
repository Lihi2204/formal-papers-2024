module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_13507.Defs

import PaperLib.Probability.LargeDeviations.Basic
import PaperLib.Probability.LargeDeviations.Sanov
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2401_13507.KullbackLeiblerTools
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# GREM Counting, Marginals, and Upper Bound of the Boltzmann–Gibbs Principle

First half of Section 3 (`\ref{section_proof_gibbs}`) of Sebastiani and Schmidt,
*On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`): counting random variables,
marginal laws, branch cardinality asymptotics, exponential tightness, Sanov/Markov upper bounds,
and the almost-sure upper bound of Theorem 2.1 (`\eqref{upper_grem_cav}`).

## Main declarations

* `gremCount`: counting random variable `M_N(U) = #{α | L_{N, α} ∈ U}`.
* `hasLaw_gremVec_pi`, `hasLaw_gremEmpirical`: marginal product and empirical laws in the GREM tree.
* `card_gremIndex_le`, `le_card_gremIndex`, `tendsto_inv_mul_log_card_gremIndex`: cardinality
  bounds and exponential growth rate `Θ * Real.log 2` for `GremIndex γ Θ N`.
* `ae_eventually_mem_compact_gremEmpirical`, `exists_open_nhds_gremCount_le`,
  `exists_open_nhds_gremCount_eq_zero`, `exists_maximizer_entropicSet`,
  `ae_eventually_gremFreeEnergy_le`: exponential tightness, Sanov/Markov first-moment bounds,
  variational attainment on `entropicSet`, and the almost-sure upper bound.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equation `\eqref{counting_GREM_tap_cav}`: `gremCount`.
  - Equations `\eqref{Markov}`–`\eqref{marginal_cond}`: `exists_open_nhds_gremCount_le`,
    `exists_open_nhds_gremCount_eq_zero`.
  - Equations `\eqref{upper_bound_GREM_TAP}`–`\eqref{upper_grem_cav}`:
    `ae_eventually_gremFreeEnergy_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Counting Variable, Marginals, and Branch Cardinality -/

section CountingAndMarginals

/-- Counting random variable `M_N(U) = #{α ∈ GremIndex γ Θ N | L_{N, α} ∈ U}`
(`main.tex:394`, `\eqref{counting_GREM_tap_cav}`). -/
def gremCount {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ) (X : GremNode n → Ω → ℝ)
    (N : ℕ) [NeZero N] (U : Set (ProbabilityMeasure (Fin n → ℝ))) (ω : Ω) : ℕ :=
  {α : GremIndex γ Θ N | gremEmpirical γ Θ X N α ω ∈ U}.ncard

/-- Definitional unfolding of `gremCount`. -/
theorem gremCount_def {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ) (X : GremNode n → Ω → ℝ)
    (N : ℕ) [NeZero N] (U : Set (ProbabilityMeasure (Fin n → ℝ))) (ω : Ω) :
    gremCount γ Θ X N U ω =
      {α : GremIndex γ Θ N | gremEmpirical γ Θ X N α ω ∈ U}.ncard := by rfl

/-- Sum-of-indicators identity for `(gremCount γ Θ X N U ω : ℝ)`. -/
theorem gremCount_eq_sum_indicator {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) [NeZero N]
    (U : Set (ProbabilityMeasure (Fin n → ℝ))) (ω : Ω) :
    (gremCount γ Θ X N U ω : ℝ) =
      ∑ α : GremIndex γ Θ N, U.indicator (1 : ProbabilityMeasure (Fin n → ℝ) → ℝ)
        (gremEmpirical γ Θ X N α ω) := by
  classical
  rw [gremCount_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    show (Set.toFinite {α : GremIndex γ Θ N | gremEmpirical γ Θ X N α ω ∈ U}).toFinset =
      Finset.univ.filter (fun α ↦ gremEmpirical γ Θ X N α ω ∈ U) from Finset.ext fun _ ↦ by simp,
    Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases h : gremEmpirical γ Θ X N α ω ∈ U <;> simp [h]

/-- Monotonicity of `gremCount` in the target set `U`. -/
theorem gremCount_mono {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ} {X : GremNode n → Ω → ℝ}
    {N : ℕ} [NeZero N] {U V : Set (ProbabilityMeasure (Fin n → ℝ))} (hUV : U ⊆ V) (ω : Ω) :
    gremCount γ Θ X N U ω ≤ gremCount γ Θ X N V ω :=
  Set.ncard_le_ncard (fun _ h ↦ hUV h) (Set.toFinite _)

/-- `gremCount ... U ω = 0` iff no index `α` satisfies `gremEmpirical γ Θ X N α ω ∈ U`. -/
theorem gremCount_eq_zero_iff {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ}
    {X : GremNode n → Ω → ℝ} {N : ℕ} [NeZero N] {U : Set (ProbabilityMeasure (Fin n → ℝ))}
    {ω : Ω} :
    gremCount γ Θ X N U ω = 0 ↔ ∀ α : GremIndex γ Θ N, gremEmpirical γ Θ X N α ω ∉ U := by
  rw [gremCount_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]; rfl

/-- `0 < gremCount ... U ω` iff some `α` satisfies `gremEmpirical γ Θ X N α ω ∈ U`. -/
theorem gremCount_pos_iff {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ}
    {X : GremNode n → Ω → ℝ} {N : ℕ} [NeZero N] {U : Set (ProbabilityMeasure (Fin n → ℝ))}
    {ω : Ω} :
    0 < gremCount γ Θ X N U ω ↔ ∃ α : GremIndex γ Θ N, gremEmpirical γ Θ X N α ω ∈ U := by
  rw [Nat.pos_iff_ne_zero, ne_eq, gremCount_eq_zero_iff]; push Not; rfl

/-- `gremCount` is bounded by `Fintype.card (GremIndex γ Θ N)`. -/
theorem gremCount_le_card {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ) (X : GremNode n → Ω → ℝ)
    (N : ℕ) [NeZero N] (U : Set (ProbabilityMeasure (Fin n → ℝ))) (ω : Ω) :
    gremCount γ Θ X N U ω ≤ Fintype.card (GremIndex γ Θ N) := by
  rw [gremCount_def]
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
    (by simp [Set.ncard_univ])

/-- For nonnegative `Θ` and `γ`, `GremIndex γ Θ N` is nonempty. -/
theorem nonempty_gremIndex {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hγ : ∀ k : Fin n, 0 ≤ γ k) (N : ℕ) : Nonempty (GremIndex γ Θ N) :=
  ⟨fun k ↦ ⟨0, branchCount_pos hΘ hγ N k⟩⟩

/-- Upper bound on GREM configuration cardinality:
`card (GremIndex γ Θ N) ≤ 2 ^ (Θ * N)` (`main.tex:309`). -/
theorem card_gremIndex_le {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (N : ℕ) :
    (Fintype.card (GremIndex γ Θ N) : ℝ) ≤ (2 : ℝ) ^ (Θ * (N : ℝ)) := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]; push_cast
  have hprod : ∏ k : Fin n, (branchCount γ Θ N k : ℝ) ≤
      ∏ k : Fin n, (2 : ℝ) ^ (γ k * Θ * (N : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ by
      rw [branchCount_def]; exact Nat.floor_le (by positivity)
  refine hprod.trans_eq ?_
  rw [← Real.rpow_sum_of_pos (by norm_num)]
  congr 1; simp_rw [mul_assoc, ← Finset.sum_mul, hγ_sum, one_mul]

/-- Lower bound on GREM configuration cardinality:
`2⁻¹ ^ n * 2 ^ (Θ * N) ≤ card (GremIndex γ Θ N)` (`main.tex:309`). -/
theorem le_card_gremIndex {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, 0 ≤ γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 ≤ Θ) (N : ℕ) :
    (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ (Θ * (N : ℝ)) ≤ (Fintype.card (GremIndex γ Θ N) : ℝ) := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]; push_cast
  have hpow : (2 : ℝ) ^ (Θ * (N : ℝ)) = ∏ k : Fin n, (2 : ℝ) ^ (γ k * Θ * (N : ℝ)) := by
    rw [← Real.rpow_sum_of_pos (by norm_num)]; congr 1
    simp_rw [mul_assoc, ← Finset.sum_mul, hγ_sum, one_mul]
  rw [hpow, show (2⁻¹ : ℝ) ^ n = ∏ _k : Fin n, (2⁻¹ : ℝ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (branchCount γ Θ N k : ℝ) := by exact_mod_cast branchCount_pos hΘ hγ N k
  have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (γ k * Θ * (N : ℝ)))
  rw [← branchCount_def] at hlt; linarith

/-- Exponential growth rate `(N : ℝ)⁻¹ * Real.log (card (GremIndex γ Θ N)) → Θ * Real.log 2`
(`main.tex:309`). -/
theorem tendsto_inv_mul_log_card_gremIndex {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ k : Fin n, 0 ≤ γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (Fintype.card (GremIndex γ Θ N) : ℝ))
      atTop (𝓝 (Θ * Real.log 2)) := by
  have hpow : ∀ N : ℕ, Real.log ((2 : ℝ) ^ (Θ * (N : ℝ))) = (N : ℝ) * (Θ * Real.log 2) :=
    fun N ↦ by rw [Real.log_rpow (by norm_num)]; ring
  have hlim : Tendsto (fun N : ℕ ↦ Θ * Real.log 2 + (N : ℝ)⁻¹ * Real.log ((2⁻¹ : ℝ) ^ n))
      atTop (𝓝 (Θ * Real.log 2)) := by
    simpa [zero_mul, add_zero] using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ((2⁻¹ : ℝ) ^ n)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (eventually_atTop.2 ⟨1, fun N hN ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hlog := Real.log_le_log (by positivity) (le_card_gremIndex hγ hγ_sum hΘ N)
      rw [Real.log_mul (by positivity) (by positivity), hpow] at hlog
      exact (show Θ * Real.log 2 + (N : ℝ)⁻¹ * Real.log ((2⁻¹ : ℝ) ^ n) = (N : ℝ)⁻¹ *
        (Real.log ((2⁻¹ : ℝ) ^ n) + (N : ℝ) * (Θ * Real.log 2)) by field_simp; ring).trans_le
        (mul_le_mul_of_nonneg_left hlog (by positivity))⟩)
    (eventually_atTop.2 ⟨1, fun N hN ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hne := nonempty_gremIndex hΘ hγ N
      have hlog := Real.log_le_log (Nat.cast_pos.2 (@Fintype.card_pos _ _ hne))
        (card_gremIndex_le hγ_sum N)
      rw [hpow] at hlog
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by field_simp)⟩)

/-- Joint i.i.d. product law of `(gremVec γ Θ X N α i.1)_{i : Fin N}` (`main.tex:314,339`). -/
theorem hasLaw_gremVec_pi {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : GremNode n → Ω → ℝ}
    (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    (N : ℕ) (α : GremIndex γ Θ N) :
    HasLaw (fun ω (i : Fin N) ↦ gremVec γ Θ X N α i.1 ω)
      (Measure.pi fun _ : Fin N ↦ (prodMeasure μ : Measure (Fin n → ℝ))) P := by
  let ψ : ((_ : Fin N) × Fin n) → GremNode n := fun p ↦ ⟨p.2, gremPrefix p.2 α, p.1.1⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h; obtain rfl : k₁ = k₂ := congrArg Sigma.fst h
    exact Sigma.ext (Fin.ext (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
      (heq_of_eq rfl)
  have hmp : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin N) (_ : Fin n) ↦ ℝ)
      (Measure.pi fun p : (_ : Fin N) × Fin n ↦ (μ p.2 : Measure ℝ))
      (Measure.pi fun _ : Fin N ↦ (prodMeasure μ : Measure (Fin n → ℝ))) := by
    simpa [prodMeasure_toMeasure] using
      TauCeti.measurePreserving_piCurry (fun (_ : Fin N) (k : Fin n) ↦ (μ k : Measure ℝ))
  convert hmp.comp_hasLaw ((hX_ind.precomp hψ_inj).hasLaw_pi fun p ↦ hX_law (ψ p)) using 1
  ext ω i k; simp [MeasurableEquiv.piCurry, Sigma.curry, ψ]

/-- Marginal law of the empirical measure `gremEmpirical γ Θ X N α` (`main.tex:311,339`). -/
theorem hasLaw_gremEmpirical {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : GremNode n → Ω → ℝ}
    (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    (N : ℕ) [NeZero N] (α : GremIndex γ Θ N) :
    HasLaw (gremEmpirical γ Θ X N α)
      ((Measure.pi fun _ : Fin N ↦ (prodMeasure μ : Measure (Fin n → ℝ))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  rw [show gremEmpirical γ Θ X N α =
      TauCeti.Probability.empiricalMeasureOfFintype ∘
        fun ω (i : Fin N) ↦ gremVec γ Θ X N α i.1 ω from
    funext fun ω ↦ gremEmpirical_def γ Θ X N α ω]
  exact (hasLaw_map TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable).comp
    (hasLaw_gremVec_pi μ hX_ind hX_law N α)

end CountingAndMarginals

/-! ### 2. Exponential Tightness, Sanov Upper Bounds, and Upper Bound of Theorem 2.1 -/

section UpperBound

private lemma exists_isOpen_closure_subset {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x : X} {G : Set X} (hG : IsOpen G) (hx : x ∈ G) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ G := by
  obtain ⟨F, hFx, hFc, hFG⟩ := exists_mem_nhds_isClosed_subset (hG.mem_nhds hx)
  exact ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.2 hFx,
    (closure_minimal interior_subset hFc).trans hFG⟩

private lemma summable_ofReal_exp_neg_mul {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∑' N : ℕ, ENNReal.ofReal (C * Real.exp (-(N : ℝ) * δ)) ≠ ∞ := by
  rcases le_or_gt C 0 with hC | hC
  · simp [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le)]
  · have hnn : ∀ N : ℕ, 0 ≤ C * Real.exp (-(N : ℝ) * δ) := fun _ ↦ by positivity
    let f : ℕ → ℝ≥0 := fun N ↦ ⟨C * Real.exp (-(N : ℝ) * δ), hnn N⟩
    have hf : Summable (fun N : ℕ ↦ (f N : ℝ)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ))).mul_left C).congr fun N ↦ by
        change C * (Real.exp (-δ)) ^ N = C * Real.exp (-(N : ℝ) * δ)
        rw [← Real.exp_nat_mul]; congr 2; ring
    rw [show (fun N : ℕ ↦ ENNReal.ofReal (C * Real.exp (-(N : ℝ) * δ))) = fun N ↦ (f N : ℝ≥0∞)
      from funext fun N ↦ ENNReal.ofReal_eq_coe_nnreal (hnn N)]
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2 hf

/-- First Borel–Cantelli tail lemma: exponentially decaying event probabilities `≤ C * exp (-N * δ)`
imply `ω ∉ E N` eventually almost surely. -/
theorem ae_eventually_notMem_of_exp_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E : ℕ → Set Ω) {C δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ᶠ N : ℕ in atTop, P (E N) ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) * δ))) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ E N := by
  refine ae_eventually_notMem ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbd
  let head : ℕ → ℝ≥0∞ := fun N ↦ if N < N₀ then 1 else 0
  have hle : ∀ N : ℕ, P (E N) ≤ head N + ENNReal.ofReal (C * Real.exp (-(N : ℝ) * δ)) := fun N ↦ by
    by_cases hlt : N < N₀
    · simp only [head, hlt, ↓reduceIte]; exact (prob_le_one (μ := P)).trans le_self_add
    · simp only [head, hlt, ↓reduceIte, zero_add]; exact hN₀ N (not_lt.1 hlt)
  have hhead : ∑' N : ℕ, head N ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range N₀) fun N hN ↦ by simp [head, Finset.mem_range.not.1 hN]]
    exact (ENNReal.sum_lt_top.2 fun _ _ ↦ by dsimp only [head]; split_ifs <;> simp).ne
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hhead, summable_ofReal_exp_neg_mul hδ C⟩)
    ((CompleteLattice.summable.tsum_le_tsum hle CompleteLattice.summable).trans_eq
      (CompleteLattice.summable.tsum_add CompleteLattice.summable))

private lemma prob_le_of_inv_mul_log_lt {p : ℝ≥0∞} {m : ℕ} {r : ℝ}
    (h : (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log p < -(r : EReal)) :
    p ≤ ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * r))) := by
  rw [← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]
  induction hlog : ENNReal.log p with
  | bot => exact bot_le
  | top =>
    rw [hlog, EReal.mul_top_of_pos (EReal.coe_pos.2 (by positivity))] at h
    exact absurd h (not_lt_of_ge le_top)
  | coe x =>
    rw [hlog, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at h
    rw [EReal.coe_le_coe_iff]
    have h1 : (m + 1 : ℝ)⁻¹ * x < -r := by simpa using h
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < m + 1)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2; linarith

private lemma sanov_isCompact_eventually_le {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ProbabilityMeasure E)
    {K : Set (ProbabilityMeasure E)} (hK : IsCompact K) {a : ℝ}
    (ha : ENNReal.ofReal a < ⨅ ν ∈ K, TauCeti.Probability.sanovRate μ ν) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ((Measure.pi fun _ : Fin N ↦ (μ : Measure E)).map
        TauCeti.Probability.empiricalMeasureOfFintype) K ≤
          ENNReal.ofReal (Real.exp (-((N : ℝ) * a))) := by
  have hlt_inf : -((⨅ ν ∈ K, TauCeti.Probability.sanovRate μ ν : ℝ≥0∞) : EReal) < -(a : EReal) :=
    EReal.neg_lt_neg_iff.2 <| lt_of_le_of_lt
      (by rw [EReal.coe_ennreal_ofReal]; exact le_max_left (a : EReal) 0)
      (EReal.coe_ennreal_lt_coe_ennreal_iff.2 ha)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_lt_of_limsup_lt
      ((TauCeti.Probability.limsup_empiricalMeasure_isCompact_le μ hK).trans_lt hlt_inf)).mono
      fun m hm ↦ prob_le_of_inv_mul_log_lt hm)
  exact eventually_atTop.2 ⟨M + 1, fun N hN ⟨hNz⟩ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNz
    simpa [Nat.succ_eq_add_one] using hM m (by omega)⟩

private lemma exp_tight_eventually_le {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ProbabilityMeasure E) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : Set (ProbabilityMeasure E), IsCompact C ∧
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        ((Measure.pi fun _ : Fin N ↦ (μ : Measure E)).map
          TauCeti.Probability.empiricalMeasureOfFintype) Cᶜ ≤
            ENNReal.ofReal (Real.exp (-((N : ℝ) * r))) := by
  obtain ⟨C, hC_comp, hC_lim⟩ := (TauCeti.Probability.isExponentiallyTight_def _ _ _).1
    (TauCeti.Probability.isExponentiallyTight_empiricalMeasure_polish μ) ⟨r + 1, by linarith⟩
  have hlt : _ < -(r : EReal) := hC_lim.trans (by
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    change -(r + 1) < -r; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_lt_of_limsup_lt hlt).mono fun m hm ↦ prob_le_of_inv_mul_log_lt hm)
  exact ⟨C, hC_comp, eventually_atTop.2 ⟨N₀ + 1, fun N hN ⟨hNz⟩ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNz
    simpa [Nat.succ_eq_add_one] using hN₀ m (by omega)⟩⟩

private lemma card_gremIndex_ofReal_le {n : ℕ} {γ : Fin n → ℝ}
    (hγ_sum : ∑ k : Fin n, γ k = 1) (Θ : ℝ) (N : ℕ) :
    (Fintype.card (GremIndex γ Θ N) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * (Θ * Real.log 2))) := by
  have hc := card_gremIndex_le hγ_sum (Θ := Θ) N
  rw [Real.rpow_def_of_pos (by norm_num)] at hc; rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm, mul_assoc, mul_left_comm] using hc)

/-- Exponential tightness Borel–Cantelli lemma: there exists a compact set `C` of probability
measures on `Fin n → ℝ` such that almost surely, for all sufficiently large `N`, every
empirical measure `gremEmpirical γ Θ X N α ω` lies in `C` (`main.tex:410`). -/
theorem ae_eventually_mem_compact_gremEmpirical {n : ℕ} {γ : Fin n → ℝ}
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) :
    ∃ C : Set (ProbabilityMeasure (Fin n → ℝ)), IsCompact C ∧
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        ∀ α : GremIndex γ Θ N, gremEmpirical γ Θ X N α ω ∈ C := by
  classical
  obtain ⟨C, hC_comp, hC_tail⟩ :=
    exp_tight_eventually_le (prodMeasure μ) (Θ * Real.log 2 + 1) (by positivity)
  have hC_meas : MeasurableSet Cᶜ := hC_comp.isClosed.isOpen_compl.measurableSet
  let E_bad : ℕ → Set Ω := fun N ↦
    if hN : NeZero N then {ω | ∃ α : GremIndex γ Θ N, gremEmpirical γ Θ X N α ω ∉ C} else ∅
  have hE_bound : ∀ᶠ N : ℕ in atTop,
      P (E_bad N) ≤ ENNReal.ofReal (1 * Real.exp (-(N : ℝ) * 1)) := by
    refine hC_tail.mono fun N hN ↦ ?_
    by_cases hN0 : NeZero N
    · have hsub : E_bad N = ⋃ α : GremIndex γ Θ N, {ω | gremEmpirical γ Θ X N α ω ∈ Cᶜ} := by
        ext ω; simp [E_bad, hN0]
      have hterm : ∀ α, P {ω | gremEmpirical γ Θ X N α ω ∈ Cᶜ} = _ := fun α ↦
        (hasLaw_gremEmpirical μ hX_ind hX_law N α).measure_eq hC_meas
      refine (hsub ▸ (measure_iUnion_le _).trans_eq (tsum_fintype _)).trans ?_
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul' (card_gremIndex_ofReal_le hγ_sum Θ N) hN).trans_eq ?_
      rw [one_mul, mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    · simp [E_bad, hN0]
  refine ⟨C, hC_comp, (ae_eventually_notMem_of_exp_decay E_bad one_pos hE_bound).mono fun ω hω ↦
    hω.mono fun N hN_not hN0 α ↦ by
      by_contra hnot
      exact hN_not (by simp only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq]; exact ⟨α, hnot⟩)⟩

/-- Markov / Sanov first-moment upper bound on an open neighborhood of a finite-entropy measure
`ν` (`main.tex:397-398`, `\eqref{Markov}`). -/
theorem exists_open_nhds_gremCount_le {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ)
    {C : Set (ProbabilityMeasure (Fin n → ℝ))} (hC : IsCompact C)
    (hC_ae : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ α : GremIndex γ Θ N, gremEmpirical γ Θ X N α ω ∈ C)
    {ν : ProbabilityMeasure (Fin n → ℝ)}
    (hν_fin : klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ProbabilityMeasure (Fin n → ℝ)), IsOpen U ∧ ν ∈ U ∧
      (∀ τ ∈ U, Φ τ < Φ ν + ε) ∧
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        (gremCount γ Θ X N U ω : ℝ) ≤
          Real.exp ((N : ℝ) * (Θ * Real.log 2 -
            (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal +
            2 * ε)) := by
  classical
  let D : ℝ := (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
  let UΦ : Set (ProbabilityMeasure (Fin n → ℝ)) := Φ ⁻¹' Set.Iio (Φ ν + ε)
  have hUΦ_open : IsOpen UΦ := isOpen_Iio.preimage hΦ
  rcases le_or_gt D (ε / 2) with hD_small | hD_large
  · refine ⟨UΦ, hUΦ_open, by simp [UΦ, hε], fun _ h ↦ h, Eventually.of_forall fun ω ↦
      eventually_atTop.2 ⟨1, fun N _ _ ↦ ?_⟩⟩
    have hc : (gremCount γ Θ X N UΦ ω : ℝ) ≤ (Fintype.card (GremIndex γ Θ N) : ℝ) := by
      exact_mod_cast gremCount_le_card γ Θ X N UΦ ω
    refine (hc.trans (card_gremIndex_le hγ_sum N)).trans (by
      rw [Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.2 (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith))
  · have hlsc := (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
      (prodMeasure μ)).lowerSemicontinuous
    have hD_pos : 0 < D - ε / 2 := sub_pos.2 hD_large
    have hsanov_gt : ENNReal.ofReal (D - ε / 2) <
        TauCeti.Probability.sanovRate (prodMeasure μ) ν := by
      rw [TauCeti.Probability.sanovRate_def, ENNReal.ofReal_lt_iff_lt_toReal hD_pos.le hν_fin]
      linarith
    obtain ⟨U₁, hU₁_open, hν_U₁, hU₁_cl⟩ :=
      exists_isOpen_closure_subset (hlsc.isOpen_preimage _) hsanov_gt
    let U : Set (ProbabilityMeasure (Fin n → ℝ)) := UΦ ∩ U₁
    let K_U : Set (ProbabilityMeasure (Fin n → ℝ)) := C ∩ closure U
    have hinf_gt : ENNReal.ofReal (D - 3 * ε / 4) <
        ⨅ τ ∈ K_U, TauCeti.Probability.sanovRate (prodMeasure μ) τ :=
      (ENNReal.ofReal_lt_ofReal_iff hD_pos).2 (by linarith) |>.trans_le <|
        le_iInf fun τ ↦ le_iInf fun hτ ↦ (hU₁_cl (closure_mono Set.inter_subset_right hτ.2)).le
    have hsanov := sanov_isCompact_eventually_le (prodMeasure μ)
      (hC.inter_right isClosed_closure) hinf_gt
    let E_bad : ℕ → Set Ω := fun N ↦ if hN : NeZero N then
      {ω | Real.exp ((N : ℝ) * (Θ * Real.log 2 - D + 2 * ε)) ≤
        (gremCount γ Θ X N (C ∩ U) ω : ℝ)} else ∅
    have hCU_meas : MeasurableSet (C ∩ U) :=
      hC.isClosed.measurableSet.inter (hUΦ_open.inter hU₁_open).measurableSet
    let f : ProbabilityMeasure (Fin n → ℝ) → ℝ≥0∞ := (C ∩ U).indicator 1
    have hf_meas : Measurable f := measurable_const.indicator hCU_meas
    have hE_bound : ∀ᶠ N : ℕ in atTop,
        P (E_bad N) ≤ ENNReal.ofReal (1 * Real.exp (-(N : ℝ) * (5 * ε / 4))) := by
      refine hsanov.mono fun N hN ↦ ?_
      by_cases hN0 : NeZero N
      · let M_fun : Ω → ℝ≥0∞ := fun ω ↦ ∑ α : GremIndex γ Θ N, f (gremEmpirical γ Θ X N α ω)
        have hM_eq : ∀ ω, M_fun ω = (gremCount γ Θ X N (C ∩ U) ω : ℝ≥0∞) := fun ω ↦ by
          rw [← ENNReal.ofReal_natCast, gremCount_eq_sum_indicator, ENNReal.ofReal_sum_of_nonneg
            (fun α _ ↦ by by_cases hα : gremEmpirical γ Θ X N α ω ∈ C ∩ U <;> simp [hα])]
          exact Finset.sum_congr rfl fun α _ ↦ by
            by_cases hα : gremEmpirical γ Θ X N α ω ∈ C ∩ U <;> simp [f, hα]
        have hM_meas : AEMeasurable M_fun P := Finset.aemeasurable_fun_sum _ fun α _ ↦
          hf_meas.comp_aemeasurable (hasLaw_gremEmpirical μ hX_ind hX_law N α).aemeasurable
        have hterm : ∀ α : GremIndex γ Θ N, ∫⁻ ω, f (gremEmpirical γ Θ X N α ω) ∂P ≤
            ((Measure.pi fun _ : Fin N ↦ (prodMeasure μ : Measure (Fin n → ℝ))).map
              TauCeti.Probability.empiricalMeasureOfFintype) K_U := fun α ↦ by
          rw [(hasLaw_gremEmpirical μ hX_ind hX_law N α).lintegral_comp hf_meas.aemeasurable]
          simp only [f, lintegral_indicator hCU_meas, Pi.one_apply, setLIntegral_const, one_mul]
          exact measure_mono fun _ hτ ↦ ⟨hτ.1, subset_closure hτ.2⟩
        have hM_lint : ∫⁻ ω, M_fun ω ∂P ≤
            ENNReal.ofReal (Real.exp ((N : ℝ) * (Θ * Real.log 2 - D + 3 * ε / 4))) := by
          dsimp only [M_fun]
          rw [lintegral_finsetSum' Finset.univ (f := fun α ω ↦ f (gremEmpirical γ Θ X N α ω))
            fun α _ ↦ hf_meas.comp_aemeasurable
              (hasLaw_gremEmpirical μ hX_ind hX_law N α).aemeasurable]
          refine ((Finset.sum_le_sum fun α _ ↦ hterm α).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans ?_
          refine (mul_le_mul' (card_gremIndex_ofReal_le hγ_sum Θ N) hN).trans_eq ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((N : ℝ) * (Θ * Real.log 2 - D + 2 * ε)))
        have hmarkov := (mul_le_mul_of_nonneg_left (measure_mono fun ω (hω : ω ∈ E_bad N) ↦ by
          have hω' : Real.exp ((N : ℝ) * (Θ * Real.log 2 - D + 2 * ε)) ≤
              (gremCount γ Θ X N (C ∩ U) ω : ℝ) := by
            simpa only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq] using hω
          simpa [c, hM_eq] using ENNReal.ofReal_le_ofReal hω') bot_le).trans
            ((mul_meas_ge_le_lintegral₀ hM_meas c).trans hM_lint)
        let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((N : ℝ) * (Θ * Real.log 2 - D + 2 * ε))))
        calc P (E_bad N) = w * (c * P (E_bad N)) := by
              dsimp only [w, c]
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
          _ ≤ w * ENNReal.ofReal (Real.exp ((N : ℝ) * (Θ * Real.log 2 - D + 3 * ε / 4))) :=
              mul_le_mul_of_nonneg_left hmarkov bot_le
          _ = ENNReal.ofReal (1 * Real.exp (-(N : ℝ) * (5 * ε / 4))) := by
              rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      · simp [E_bad, hN0]
    refine ⟨U, hUΦ_open.inter hU₁_open, ⟨by simp [UΦ, hε], hν_U₁⟩, fun _ h ↦ h.1, ?_⟩
    filter_upwards [hC_ae,
      ae_eventually_notMem_of_exp_decay E_bad (by linarith : 0 < 5 * ε / 4) hE_bound] with
      ω hωC hω_not
    filter_upwards [hωC, hω_not] with N hNC hN_not hN0
    rw [show gremCount γ Θ X N U ω = gremCount γ Θ X N (C ∩ U) ω from
      congrArg Set.ncard (Set.ext fun α ↦ by simp [hNC α])]
    by_contra! hgt
    exact hN_not (by simp only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq]; exact hgt.le)

private abbrev GremPrefixIndex {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ) (N m : ℕ) (hm : m ≤ n) :
    Type :=
  Π j : Fin m, Fin (branchCount γ Θ N (Fin.castLE hm j))

private def gremPrefixEmpirical {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) (N : ℕ) [NeZero N] (m : ℕ) (hm : m ≤ n)
    (β : GremPrefixIndex γ Θ N m hm) (ω : Ω) : ProbabilityMeasure (Fin m → ℝ) :=
  TauCeti.Probability.empiricalMeasureOfFintype fun (i : Fin N) (j : Fin m) ↦
    X ⟨Fin.castLE hm j, fun l ↦ (β ⟨l.1, lt_of_lt_of_le l.isLt (Nat.succ_le_of_lt j.isLt)⟩).val,
      i.1⟩ ω

private lemma prefixMarginal_gremEmpirical {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ}
    {X : GremNode n → Ω → ℝ} {N : ℕ} [NeZero N] (m : ℕ) (hm : m ≤ n)
    (α : GremIndex γ Θ N) (ω : Ω) :
    prefixMarginal m hm (gremEmpirical γ Θ X N α ω) =
      gremPrefixEmpirical γ Θ X N m hm (fun j ↦ α (Fin.castLE hm j)) ω := by
  rw [prefixMarginal_def, gremEmpirical_def,
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_prefixProj m hm)]
  congr 1; ext i j
  simp only [Function.comp_apply, prefixProj_apply, gremVec_apply]
  refine congrArg (fun p ↦ X p ω) (congrArg (fun fn ↦ (⟨Fin.castLE hm j, (fn, i.1)⟩ : GremNode n))
    (funext fun l ↦ gremPrefix_apply _ _ _))

private lemma hasLaw_gremPrefixEmpirical {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    (μ : Fin n → ProbabilityMeasure ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    (N : ℕ) [NeZero N] (m : ℕ) (hm : m ≤ n) (β : GremPrefixIndex γ Θ N m hm) :
    HasLaw (gremPrefixEmpirical γ Θ X N m hm β)
      ((Measure.pi fun _ : Fin N ↦ (prefixMarginal m hm (prodMeasure μ) : Measure (Fin m → ℝ))).map
        TauCeti.Probability.empiricalMeasureOfFintype) P := by
  let ψ : ((_ : Fin N) × Fin m) → GremNode n := fun p ↦
    ⟨Fin.castLE hm p.2,
      fun l ↦ (β ⟨l.1, lt_of_lt_of_le l.isLt (Nat.succ_le_of_lt p.2.isLt)⟩).val, p.1.1⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    obtain rfl : j₁ = j₂ := Fin.castLE_injective hm (congrArg Sigma.fst h)
    have hi : i₁.1 = i₂.1 := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact Sigma.ext (Fin.ext hi) (heq_of_eq rfl)
  have hpi := (hX_ind.precomp hψ_inj).hasLaw_pi fun p : (_ : Fin N) × Fin m ↦ hX_law (ψ p)
  have hmp : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin N) (_ : Fin m) ↦ ℝ)
      (Measure.pi fun p : (_ : Fin N) × Fin m ↦ (μ (Fin.castLE hm p.2) : Measure ℝ))
      (Measure.pi fun _ : Fin N ↦
        (prefixMarginal m hm (prodMeasure μ) : Measure (Fin m → ℝ))) := by
    simpa [prefixMarginal_prodMeasure, prodMeasure_toMeasure] using
      TauCeti.measurePreserving_piCurry
        (fun (_ : Fin N) (j : Fin m) ↦ (μ (Fin.castLE hm j) : Measure ℝ))
  have hvec : HasLaw (fun ω (i : Fin N) (j : Fin m) ↦ X (ψ ⟨i, j⟩) ω)
      (Measure.pi fun _ : Fin N ↦
        (prefixMarginal m hm (prodMeasure μ) : Measure (Fin m → ℝ))) P := by
    convert hmp.comp_hasLaw hpi using 1; ext ω i j; simp [MeasurableEquiv.piCurry, Sigma.curry, ψ]
  exact (hasLaw_map TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable).comp
    hvec

private lemma card_gremPrefixIndex_ofReal_le {n : ℕ} {γ : Fin n → ℝ} (Θ : ℝ)
    (N m : ℕ) (hm : m ≤ n) :
    (Fintype.card (GremPrefixIndex γ Θ N m hm) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * entropicBound γ Θ m hm)) := by
  have hc : (Fintype.card (GremPrefixIndex γ Θ N m hm) : ℝ) ≤
      Real.exp ((N : ℝ) * entropicBound γ Θ m hm) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]; push_cast
    have hprod : ∏ j : Fin m, (branchCount γ Θ N (Fin.castLE hm j) : ℝ) ≤
        ∏ j : Fin m, (2 : ℝ) ^ (γ (Fin.castLE hm j) * Θ * (N : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ by
        rw [branchCount_def]; exact Nat.floor_le (by positivity)
    refine hprod.trans_eq ?_
    rw [← Real.rpow_sum_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
      entropicBound_def]
    congr 1; simp_rw [mul_assoc, ← Finset.sum_mul]; ring
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hc

/-- Sanov / Borel–Cantelli zero-count neighborhood for any `ν ∉ entropicSet γ Θ μ`
(`main.tex:399-409`, `\eqref{marginal_cond}`). -/
theorem exists_open_nhds_gremCount_eq_zero {n : ℕ} {γ : Fin n → ℝ}
    (hγ_pos : ∀ k : Fin n, 0 < γ k) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∉ entropicSet γ Θ μ) :
    ∃ U : Set (ProbabilityMeasure (Fin n → ℝ)), IsOpen U ∧ ν ∈ U ∧
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], gremCount γ Θ X N U ω = 0 := by
  classical
  rw [mem_entropicSet_iff_fin] at hν; push Not at hν
  obtain ⟨k, hk_gt⟩ := hν
  let m : ℕ := k.1 + 1; have hm : m ≤ n := k.isLt
  let μ_m := prefixMarginal m hm (prodMeasure μ); let ν_m := prefixMarginal m hm ν
  let B : ℝ := entropicBound γ Θ m hm
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]; rw [entropicBound_def]
    exact mul_nonneg (mul_nonneg hΘ.le (Real.log_pos (by norm_num)).le)
      (Finset.sum_nonneg fun j _ ↦ (hγ_pos _).le)
  have hsanov_gt : ENNReal.ofReal B < TauCeti.Probability.sanovRate μ_m ν_m := by
    simpa [TauCeti.Probability.sanovRate_def, μ_m, ν_m, B] using hk_gt
  obtain ⟨η, hη_pos, hη_lt⟩ :
      ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (B + 2 * η) < TauCeti.Probability.sanovRate μ_m ν_m := by
    by_cases htop : TauCeti.Probability.sanovRate μ_m ν_m = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hlt_real := (ENNReal.ofReal_lt_iff_lt_toReal hB_nonneg htop).1 hsanov_gt
      exact ⟨((TauCeti.Probability.sanovRate μ_m ν_m).toReal - B) / 4, by linarith,
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).2 (by linarith)⟩
  have hlsc := (TauCeti.Probability.isGoodRateFunction_sanovRate_polish μ_m).lowerSemicontinuous
  obtain ⟨U_m, hU_m_open, hν_m_U, hU_m_cl⟩ :=
    exists_isOpen_closure_subset (hlsc.isOpen_preimage _) hη_lt
  obtain ⟨C_m, hC_m_comp, hC_m_tail⟩ := exp_tight_eventually_le μ_m (B + 1) (by linarith)
  let K_m := C_m ∩ closure U_m
  have hinf_gt : ENNReal.ofReal (B + η) < ⨅ τ ∈ K_m, TauCeti.Probability.sanovRate μ_m τ :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith) |>.trans_le <|
      le_iInf fun τ ↦ le_iInf fun hτ ↦ (hU_m_cl hτ.2).le
  have hsanov_m :=
    sanov_isCompact_eventually_le μ_m (hC_m_comp.inter_right isClosed_closure) hinf_gt
  let U : Set (ProbabilityMeasure (Fin n → ℝ)) := prefixMarginal m hm ⁻¹' U_m
  let δ : ℝ := min η 1; have hδ : 0 < δ := lt_min hη_pos one_pos
  let E_bad : ℕ → Set Ω := fun N ↦ if hN : NeZero N then {ω | 0 < gremCount γ Θ X N U ω} else ∅
  have hE_bound : ∀ᶠ N : ℕ in atTop,
      P (E_bad N) ≤ ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * δ)) := by
    filter_upwards [hsanov_m, hC_m_tail] with N hN_sanov hN_tight
    by_cases hN0 : NeZero N
    · have hsub : E_bad N ⊆ ⋃ β : GremPrefixIndex γ Θ N m hm,
          {ω | gremPrefixEmpirical γ Θ X N m hm β ω ∈ U_m} := fun ω hω ↦ by
        simp only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq, gremCount_pos_iff] at hω
        obtain ⟨α, hα⟩ := hω
        exact Set.mem_iUnion.2 ⟨fun j ↦ α (Fin.castLE hm j),
          by simpa [U, prefixMarginal_gremEmpirical] using hα⟩
      have hlaw_U : ((Measure.pi fun _ : Fin N ↦ (μ_m : Measure (Fin m → ℝ))).map
            TauCeti.Probability.empiricalMeasureOfFintype) U_m ≤
          2 * ENNReal.ofReal (Real.exp (-((N : ℝ) * (B + δ)))) :=
        (measure_mono (show U_m ⊆ K_m ∪ C_mᶜ from fun τ hτ ↦
          if hC : τ ∈ C_m then Or.inl ⟨hC, subset_closure hτ⟩ else Or.inr hC)).trans
            ((measure_union_le _ _).trans ((add_le_add
              (hN_sanov.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
                nlinarith [min_le_left η 1, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))))
              (hN_tight.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
                nlinarith [min_le_right η 1, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))))).trans_eq
              (two_mul _).symm))
      have hterm_m : ∀ β : GremPrefixIndex γ Θ N m hm,
          P {ω | gremPrefixEmpirical γ Θ X N m hm β ω ∈ U_m} = _ := fun β ↦
        (hasLaw_gremPrefixEmpirical μ hX_ind hX_law N m hm β).measure_eq hU_m_open.measurableSet
      refine ((measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))).trans ?_
      simp_rw [hterm_m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul' (card_gremPrefixIndex_ofReal_le Θ N m hm) hlaw_U).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      congr 3; ring
    · simp [E_bad, hN0]
  refine ⟨U, hU_m_open.preimage (continuous_prefixMarginal m hm), hν_m_U, ?_⟩
  filter_upwards [ae_eventually_notMem_of_exp_decay E_bad hδ hE_bound] with ω hω
  exact hω.mono fun N hN_not hN0 ↦ by
    by_contra hne
    exact hN_not (by simp only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq]
                     exact Nat.pos_of_ne_zero hne)

/-- Variational attainment on `entropicSet γ Θ μ` (`main.tex:427`): the upper semicontinuous
objective `ν ↦ Φ ν - (klDiv ν (prodMeasure μ)).toReal` attains its supremum at some
`ν_star ∈ entropicSet γ Θ μ`. -/
theorem exists_maximizer_entropicSet {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ) :
    ∃ ν_star ∈ entropicSet γ Θ μ,
      IsMaxOn (fun ν ↦ Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
        (prodMeasure μ : Measure (Fin n → ℝ))).toReal) (entropicSet γ Θ μ) ν_star := by
  let F : ProbabilityMeasure (Fin n → ℝ) → ℝ := fun ν ↦
    Φ ν - (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
  have husc : UpperSemicontinuousOn F (entropicSet γ Θ μ) := fun x hx b hxb ↦ by
    have hx_ne := klDiv_ne_top_of_mem_entropicSet hγ_sum hx
    let D_x : ℝ := (klDiv (x : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
    let δ : ℝ := (b - (Φ x - D_x)) / 3
    have hδ : 0 < δ := by dsimp only [δ, D_x]; linarith
    have hΦ_ev := (hΦ.continuousWithinAt (s := entropicSet γ Θ μ)).eventually
      (Iio_mem_nhds (by linarith : Φ x < Φ x + δ))
    have hkl_ev : ∀ᶠ y : ProbabilityMeasure (Fin n → ℝ) in 𝓝[entropicSet γ Θ μ] x, D_x - δ <
        (klDiv (y : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal := by
      rcases lt_or_ge (D_x - δ) 0 with hr | hr
      · exact eventually_nhdsWithin_of_forall fun _ _ ↦ hr.trans_le ENNReal.toReal_nonneg
      · have hlsc : LowerSemicontinuous (fun τ : ProbabilityMeasure (Fin n → ℝ) ↦
            klDiv (τ : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))) :=
          TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
            (continuous_id.prodMk continuous_const)
        have hlt_x : ENNReal.ofReal (D_x - δ) <
            klDiv (x : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal hr hx_ne]; dsimp only [D_x]; linarith
        filter_upwards [nhdsWithin_le_nhds (hlsc x _ hlt_x), self_mem_nhdsWithin] with y hy hym
        exact (ENNReal.ofReal_lt_iff_lt_toReal hr
          (klDiv_ne_top_of_mem_entropicSet hγ_sum hym)).1 hy
    filter_upwards [hΦ_ev, hkl_ev] with y hyΦ hykl
    dsimp only [F, δ, D_x] at hyΦ hykl ⊢; linarith
  exact husc.exists_isMaxOn (entropicSet_nonempty γ Θ μ) (isCompact_entropicSet hγ_sum Θ μ)

/-- Almost-sure upper bound in the Boltzmann–Gibbs principle (`main.tex:411-418`,
`\eqref{upper_grem_cav}`). -/
theorem ae_eventually_gremFreeEnergy_le {n : ℕ} {γ : Fin n → ℝ}
    (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      gremFreeEnergy γ Θ Φ X N ω ≤
        sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
          Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
            (prodMeasure μ : Measure (Fin n → ℝ))).toReal) '' entropicSet γ Θ μ) +
          Θ * Real.log 2 + ε := by
  classical
  let F : ProbabilityMeasure (Fin n → ℝ) → ℝ := fun ν ↦
    Φ ν - (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
  obtain ⟨ν_star, _, hν_star_max⟩ := exists_maximizer_entropicSet hγ_sum Θ μ hΦ
  have hS_le : ∀ ν ∈ entropicSet γ Θ μ, F ν ≤ sSup (F '' entropicSet γ Θ μ) :=
    fun ν hν ↦ le_csSup ⟨F ν_star, fun _ ⟨_, hτ, hEq⟩ ↦ hEq ▸ hν_star_max hτ⟩ ⟨ν, hν, rfl⟩
  let η : ℝ := ε / 4; have hη : 0 < η := by positivity
  obtain ⟨C, hC_comp, hC_ae⟩ := ae_eventually_mem_compact_gremEmpirical hγ_sum hΘ μ hX_ind hX_law
  have hcov_ex : ∀ ν : C, ∃ U : Set (ProbabilityMeasure (Fin n → ℝ)), IsOpen U ∧ ν.1 ∈ U ∧
      ((ν.1 ∈ entropicSet γ Θ μ ∧ (∀ τ ∈ U, Φ τ < Φ ν.1 + η) ∧
        ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], (gremCount γ Θ X N U ω : ℝ) ≤
          Real.exp ((N : ℝ) * (Θ * Real.log 2 - (klDiv (ν.1 : Measure (Fin n → ℝ))
            (prodMeasure μ : Measure (Fin n → ℝ))).toReal + 2 * η))) ∨
       (ν.1 ∉ entropicSet γ Θ μ ∧
        ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], gremCount γ Θ X N U ω = 0)) := fun ν ↦ by
    by_cases hmem : ν.1 ∈ entropicSet γ Θ μ
    · obtain ⟨U, hU_open, hν_U, hU_Φ, hU_ae⟩ := exists_open_nhds_gremCount_le hγ_sum Θ μ hX_ind
        hX_law hΦ hC_comp hC_ae (klDiv_ne_top_of_mem_entropicSet hγ_sum hmem) hη
      exact ⟨U, hU_open, hν_U, Or.inl ⟨hmem, hU_Φ, hU_ae⟩⟩
    · obtain ⟨U, hU_open, hν_U, hU_ae⟩ :=
        exists_open_nhds_gremCount_eq_zero hγ_pos hΘ μ hX_ind hX_law hmem
      exact ⟨U, hU_open, hν_U, Or.inr ⟨hmem, hU_ae⟩⟩
  choose U hU_open hν_U hU_spec using hcov_ex
  obtain ⟨t, ht_cov⟩ := hC_comp.elim_finite_subcover U hU_open
    fun ν hν ↦ Set.mem_iUnion.2 ⟨⟨ν, hν⟩, hν_U ⟨ν, hν⟩⟩
  have ht_ae : ∀ᵐ ω ∂P, ∀ l ∈ (t : Set C), ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (l.1 ∈ entropicSet γ Θ μ → (gremCount γ Θ X N (U l) ω : ℝ) ≤
        Real.exp ((N : ℝ) * (Θ * Real.log 2 - (klDiv (l.1 : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal + 2 * η))) ∧
      (l.1 ∉ entropicSet γ Θ μ → gremCount γ Θ X N (U l) ω = 0) := by
    rw [ae_ball_iff t.countable_toSet]; intro l _
    rcases hU_spec l with ⟨hmem, _, hU_ae⟩ | ⟨hnmem, hU_ae⟩
    · exact hU_ae.mono fun ω hω ↦ hω.mono fun N hN _ ↦ ⟨fun _ ↦ hN, fun h ↦ absurd hmem h⟩
    · exact hU_ae.mono fun ω hω ↦ hω.mono fun N hN _ ↦ ⟨fun h ↦ absurd h hnmem, fun _ ↦ hN⟩
  have hlog_card : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * Real.log (t.card : ℝ) ≤ η := by
    rcases eq_or_ne t.card 0 with h0 | _
    · exact eventually_atTop.2 ⟨1, fun _ _ ↦ by simp [h0, hη.le]⟩
    · exact (by simpa [zero_mul] using (tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).mul_const (Real.log (t.card : ℝ)) :
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (t.card : ℝ)) atTop (𝓝 0)).eventually
        (Iic_mem_nhds hη)
  filter_upwards [hC_ae, ht_ae] with ω hωC hωt
  filter_upwards [hωC, t.eventually_all.2 hωt, hlog_card, eventually_ge_atTop 1] with
    N hNC hNt hNcard hN1
  have hN0 : 0 < N := hN1; let _ : NeZero N := ⟨hN0.ne'⟩
  rw [gremFreeEnergy_pos γ Θ Φ X hN0 ω]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hne_idx : Nonempty (GremIndex γ Θ N) := nonempty_gremIndex hΘ.le (fun k ↦ (hγ_pos k).le) N
  let S : ℝ := sSup (F '' entropicSet γ Θ μ)
  have hterm_cov : ∀ α : GremIndex γ Θ N,
      Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) ≤
        ∑ l ∈ t, if gremEmpirical γ Θ X N α ω ∈ U l then
          Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) else 0 := fun α ↦ by
    have hmem := ht_cov (hNC α); simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨l₀, hl₀_t, hl₀_U⟩ := hmem
    simpa [hl₀_U] using Finset.single_le_sum (f := fun l ↦
      if gremEmpirical γ Θ X N α ω ∈ U l then
        Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) else 0)
      (fun l _ ↦ by split_ifs <;> positivity) hl₀_t
  have hsum_exp : ∑ α : GremIndex γ Θ N, Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) ≤
      (t.card : ℝ) * Real.exp ((N : ℝ) * (S + Θ * Real.log 2 + 3 * η)) := by
    refine ((Finset.sum_le_sum fun α _ ↦ hterm_cov α).trans_eq Finset.sum_comm).trans
      ((Finset.sum_le_sum fun l hl ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    by_cases hmem : l.1 ∈ entropicSet γ Θ μ
    · have hΦ_l := (hU_spec l).elim (fun h ↦ h.2.1) (fun h ↦ absurd hmem h.1)
      have hsub_l : ∑ α : GremIndex γ Θ N, (if gremEmpirical γ Θ X N α ω ∈ U l then
            Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) else 0) ≤
          (gremCount γ Θ X N (U l) ω : ℝ) * Real.exp ((N : ℝ) * (Φ l.1 + η)) := by
        rw [gremCount_eq_sum_indicator, Finset.sum_mul]
        refine Finset.sum_le_sum fun α _ ↦ ?_
        by_cases hα : gremEmpirical γ Θ X N α ω ∈ U l
        · simp only [hα, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, one_mul]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hΦ_l _ hα).le hN_pos.le)
        · simp [hα]
      refine hsub_l.trans
        ((mul_le_mul_of_nonneg_right ((hNt l hl).1 hmem) (Real.exp_pos _).le).trans ?_)
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
        have := hS_le l.1 hmem; dsimp only [F] at this; linarith) hN_pos.le)
    · simpa [gremCount_eq_zero_iff.1 ((hNt l hl).2 hmem)] using (Real.exp_pos _).le
  have hsum_pos : 0 < ∑ α : GremIndex γ Θ N, Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (@Finset.univ_nonempty _ _ hne_idx)
  have ht_pos : (0 : ℝ) < t.card := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · obtain ⟨α₀⟩ := hne_idx; have hmem := ht_cov (hNC α₀); simp at hmem
    · exact Nat.cast_pos.2 hne.card_pos
  have hlog := Real.log_le_log hsum_pos hsum_exp
  rw [Real.log_mul ht_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  dsimp only [η] at hNcard ⊢; linarith

end UpperBound

end Papers.arxiv_2401_13507
