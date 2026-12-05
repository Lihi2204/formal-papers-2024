module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2404_03472.QueryModel

/-!
# Randomized Reconstruction Probability and Yao's Averaging Principle

This module formalizes the randomized reconstruction probability framework and Yao's averaging
principle from Section 4 of Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction
with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`):

1. **Reconstruction probability and success predicates
   (`reconstructProb`, `ReconstructsWithProb`)**:
   `PMF`-measured reconstruction probability, nonnegativity, unit upper bound, monotonicity in
   maximum degree, and uniform distributions over finite nonempty finsets (`uniformFinsetPMF`).
2. **Yao's averaging principle (`lem:strattoalg`)**:
   - Arbitrary threshold forms (`exists_reconstructProb_le_of_forall_pair`,
     `exists_reconstructProb_le_of_forall`).
   - Support-supremum forms (`exists_reconstructProb_le_iSup_support_pair`,
     `exists_reconstructProb_le_iSup_support`, `exists_reconstructProb_le_iSup_mem_pair`,
     `ReconstructsWithProb.le_iSup_support_pair`) matching `sup_{S ∈ 𝒮} Pr[S reconstructs G]`.
   - Full-type supremum forms (`exists_reconstructProb_le_iSup_pair`,
     `exists_reconstructProb_le_iSup`, `ReconstructsWithProb.le_iSup_pair`).
3. **Concrete finite check**: explicit verification on `Fin 2`.

## Main declarations

- `reconstructProb`, `reconstructProb_def`, `reconstructProb_nonneg`, `reconstructProb_le_one`,
  `reconstructProb_pure_of_eq`, `reconstructProb_pure_of_ne`, `ReconstructsWithProb`,
  `reconstructsWithProb_def`, `ReconstructsWithProb.mono`.
- `uniformFinsetPMF`, `uniformFinsetPMF_apply_of_mem`, `uniformFinsetPMF_apply_of_notMem`,
  `mem_support_uniformFinsetPMF_iff`, `toReal_toOuterMeasure_uniformFinsetPMF`.
- `exists_reconstructProb_le_of_forall_pair`, `exists_reconstructProb_le_of_forall`,
  `exists_reconstructProb_le_iSup_support_pair`, `exists_reconstructProb_le_iSup_support`,
  `exists_reconstructProb_le_iSup_mem_pair`, `exists_reconstructProb_le_iSup_pair`,
  `exists_reconstructProb_le_iSup`, `ReconstructsWithProb.le_iSup_support_pair`,
  `ReconstructsWithProb.le_iSup_pair`.
- `exists_reconstructProb_le_iSup_support_fin_two`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 4 (`\label{lem:strattoalg}`, L401–423): `reconstructProb`, `ReconstructsWithProb`,
  `exists_reconstructProb_le_iSup_support_pair`, `exists_reconstructProb_le_iSup_support`,
  `exists_reconstructProb_le_iSup_mem_pair`, `exists_reconstructProb_le_iSup_pair`,
  `exists_reconstructProb_le_iSup`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Reconstruction Probability and Uniform Finite Distributions -/

section ProbabilitySetup

variable {V : Type*}

/-- Probability that a randomized strategy distribution `𝒜` (with evaluator `eval`) reconstructs
`G` when executed against `oracle`. -/
noncomputable def reconstructProb {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (𝒜 : PMF σ)
    (G : SimpleGraph V) (oracle : Finset V → Finset V) : ℝ :=
  (𝒜.toOuterMeasure {S : σ | eval S oracle = G}).toReal

/-- Definitional unfolding of `reconstructProb`. -/
theorem reconstructProb_def {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (𝒜 : PMF σ)
    (G : SimpleGraph V) (oracle : Finset V → Finset V) :
    reconstructProb eval 𝒜 G oracle =
      (𝒜.toOuterMeasure {S : σ | eval S oracle = G}).toReal := by
  dsimp only [reconstructProb]

private lemma pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
    ((p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))

/-- `reconstructProb` is always nonnegative. -/
theorem reconstructProb_nonneg {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (𝒜 : PMF σ)
    (G : SimpleGraph V) (oracle : Finset V → Finset V) :
    0 ≤ reconstructProb eval 𝒜 G oracle :=
  ENNReal.toReal_nonneg

/-- `reconstructProb` is always at most `1`. -/
theorem reconstructProb_le_one {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (𝒜 : PMF σ)
    (G : SimpleGraph V) (oracle : Finset V → Finset V) :
    reconstructProb eval 𝒜 G oracle ≤ 1 := by
  simpa [reconstructProb_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one 𝒜 _)

/-- Pure deterministic strategy reconstruction probability when `eval S oracle = G`. -/
@[simp]
theorem reconstructProb_pure_of_eq {σ : Type*}
    {eval : σ → (Finset V → Finset V) → SimpleGraph V} {S : σ}
    {G : SimpleGraph V} {oracle : Finset V → Finset V} (h : eval S oracle = G) :
    reconstructProb eval (PMF.pure S) G oracle = 1 := by
  rw [reconstructProb_def, PMF.toOuterMeasure_pure_apply]
  simp [h]

/-- Pure deterministic strategy reconstruction probability when `eval S oracle ≠ G`. -/
@[simp]
theorem reconstructProb_pure_of_ne {σ : Type*}
    {eval : σ → (Finset V → Finset V) → SimpleGraph V} {S : σ}
    {G : SimpleGraph V} {oracle : Finset V → Finset V} (h : eval S oracle ≠ G) :
    reconstructProb eval (PMF.pure S) G oracle = 0 := by
  rw [reconstructProb_def, PMF.toOuterMeasure_pure_apply]
  simp [h]

/-- A randomized algorithm `(eval, 𝒜)` reconstructs all graphs of maximum degree at most `Δ` with
success probability at least `p` if every such graph and every MIS oracle achieves reconstruction
probability at least `p`. -/
def ReconstructsWithProb {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V)
    (𝒜 : PMF σ) (Δ : ℕ) (p : ℝ) : Prop :=
  ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
    ∀ oracle, IsMisOracle G oracle → p ≤ reconstructProb eval 𝒜 G oracle

/-- Definitional unfolding of `ReconstructsWithProb`. -/
theorem reconstructsWithProb_def {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V)
    (𝒜 : PMF σ) (Δ : ℕ) (p : ℝ) :
    ReconstructsWithProb eval 𝒜 Δ p ↔
      ∀ ⦃G : SimpleGraph V⦄, (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
        ∀ oracle, IsMisOracle G oracle → p ≤ reconstructProb eval 𝒜 G oracle :=
  Iff.rfl

/-- Reconstruction guarantee is anti-monotone in the degree bound `Δ`. -/
theorem ReconstructsWithProb.mono {σ : Type*}
    {eval : σ → (Finset V → Finset V) → SimpleGraph V} {𝒜 : PMF σ}
    {Δ₀ Δ : ℕ} {p : ℝ} (hle : Δ₀ ≤ Δ) (h𝒜 : ReconstructsWithProb eval 𝒜 Δ p) :
    ReconstructsWithProb eval 𝒜 Δ₀ p := by
  rw [reconstructsWithProb_def] at h𝒜 ⊢
  exact fun G hG oracle horacle ↦ h𝒜 (fun v ↦ (hG v).trans hle) oracle horacle

/-- Uniform probability mass function supported on a nonempty finite set `s`. -/
noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)

/-- Value of `uniformFinsetPMF s hs` on elements of `s`. -/
theorem uniformFinsetPMF_apply_of_mem {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∈ s) : uniformFinsetPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  dsimp only [uniformFinsetPMF]
  rw [PMF.ofFinset_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha h

/-- Value of `uniformFinsetPMF s hs` outside `s`. -/
theorem uniformFinsetPMF_apply_of_notMem {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {a : α} (ha : a ∉ s) : uniformFinsetPMF s hs a = 0 := by
  classical
  dsimp only [uniformFinsetPMF]
  rw [PMF.ofFinset_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ha

/-- Zero characterization for `uniformFinsetPMF`. -/
@[simp, grind =]
theorem uniformFinsetPMF_eq_zero_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a : α) : uniformFinsetPMF s hs a = 0 ↔ a ∉ s := by
  by_cases ha : a ∈ s
  · rw [uniformFinsetPMF_apply_of_mem hs ha]
    simp [ha, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  · simp [uniformFinsetPMF_apply_of_notMem hs ha, ha]

/-- Support characterization for `uniformFinsetPMF`. -/
@[grind =]
theorem mem_support_uniformFinsetPMF_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a : α) : a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  simp

/-- Real-valued probability of a decidable predicate under `uniformFinsetPMF s hs`. -/
theorem toReal_toOuterMeasure_uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (p : α → Prop) [DecidablePred p] :
    ((uniformFinsetPMF s hs).toOuterMeasure {x : α | p x}).toReal =
      ((s.filter p).card : ℝ) / (s.card : ℝ) := by
  rw [PMF.toOuterMeasure_apply]
  have htsum : (∑' x : α, {x : α | p x}.indicator (uniformFinsetPMF s hs) x) =
      ∑ x ∈ s, {x : α | p x}.indicator (uniformFinsetPMF s hs) x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    by_cases hxp : p x
    · rw [Set.indicator_of_mem hxp, uniformFinsetPMF_apply_of_notMem hs hx]
    · rw [Set.indicator_of_notMem hxp]
  rw [htsum]
  have hsum : (∑ x ∈ s, {x : α | p x}.indicator (uniformFinsetPMF s hs) x) =
      ∑ _x ∈ s.filter p, (s.card : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hxp : p x
    · simp [hxp, uniformFinsetPMF_apply_of_mem hs hx]
    · simp [hxp]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

end ProbabilitySetup

/-! ### 2. Yao's Averaging Principle (`lem:strattoalg`) -/

section YaoAveraging

variable {V : Type*}

/-- Distributional averaging (Yao's principle) over a paired distribution of graphs and oracles:
if every deterministic strategy `S ∈ 𝒜.support` succeeds on `(graph i, oracle i)` with
`μ`-probability at most `p`, then there exists `i ∈ μ.support` on which `𝒜` succeeds with
probability at most `p`. -/
theorem exists_reconstructProb_le_of_forall_pair {σ ι : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V))
    (𝒜 : PMF σ) {p : ℝ}
    (hp : ∀ S ∈ 𝒜.support, (μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i}).toReal ≤ p) :
    ∃ i ∈ μ.support, reconstructProb eval 𝒜 (graph i) (oracle i) ≤ p := by
  classical
  have hswap :
      (∑' i : ι, μ i * 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i}) =
        ∑' S : σ, 𝒜 S * μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i} := by
    calc
      (∑' i : ι, μ i * 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i}) =
          ∑' i : ι, ∑' S : σ,
            μ i * ({S : σ | eval S (oracle i) = graph i}.indicator 𝒜 S) := by
        refine tsum_congr fun i ↦ ?_
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
      _ = ∑' i : ι, ∑' S : σ,
            (if eval S (oracle i) = graph i then μ i * 𝒜 S else 0) := by
        refine tsum_congr fun i ↦ tsum_congr fun S ↦ ?_
        by_cases h : eval S (oracle i) = graph i <;> simp [h]
      _ = ∑' S : σ, ∑' i : ι,
            (if eval S (oracle i) = graph i then μ i * 𝒜 S else 0) := tsum_comm
      _ = ∑' S : σ, ∑' i : ι,
            𝒜 S * ({i : ι | eval S (oracle i) = graph i}.indicator μ i) := by
        refine tsum_congr fun S ↦ tsum_congr fun i ↦ ?_
        by_cases h : eval S (oracle i) = graph i <;> simp [h, mul_comm]
      _ = ∑' S : σ, 𝒜 S * μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i} := by
        refine tsum_congr fun S ↦ ?_
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
  have hle_p :
      (∑' i : ι, μ i * 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i}) ≤
        ENNReal.ofReal p := by
    rw [hswap]
    have hterm : ∀ S : σ,
        𝒜 S * μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i} ≤
          𝒜 S * ENNReal.ofReal p := by
      intro S
      by_cases hS : S ∈ 𝒜.support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hne : μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i} ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (hp S hS)
      · have hzero : 𝒜 S = 0 := (𝒜.apply_eq_zero_iff S).mpr hS
        simp [hzero]
    calc
      (∑' S : σ, 𝒜 S * μ.toOuterMeasure {i : ι | eval S (oracle i) = graph i}) ≤
          ∑' S : σ, 𝒜 S * ENNReal.ofReal p := tsum_le_tsum hterm
      _ = (∑' S : σ, 𝒜 S) * ENNReal.ofReal p := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal p := by rw [𝒜.tsum_coe, one_mul]
  by_contra hbad
  push Not at hbad
  obtain ⟨i₀, hi₀⟩ := μ.support_nonempty
  have hle_term : ∀ i : ι,
      μ i * ENNReal.ofReal p ≤
        μ i * 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i} := by
    intro i
    by_cases hi : i ∈ μ.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hne : 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i} ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one 𝒜 _)
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hbad i hi))
    · have hzero : μ i = 0 := (μ.apply_eq_zero_iff i).mpr hi
      simp [hzero]
  have hlt_i0 :
      μ i₀ * ENNReal.ofReal p <
        μ i₀ * 𝒜.toOuterMeasure {S : σ | eval S (oracle i₀) = graph i₀} := by
    have hμ0 : μ i₀ ≠ 0 := (μ.mem_support_iff i₀).mp hi₀
    have hμtop : μ i₀ ≠ ∞ := μ.apply_ne_top i₀
    have hne : 𝒜.toOuterMeasure {S : σ | eval S (oracle i₀) = graph i₀} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one 𝒜 _)
    have hlt_prob :
        ENNReal.ofReal p < 𝒜.toOuterMeasure {S : σ | eval S (oracle i₀) = graph i₀} := by
      obtain ⟨S₀, hS₀⟩ := 𝒜.support_nonempty
      have hp_nonneg : 0 ≤ p := ENNReal.toReal_nonneg.trans (hp S₀ hS₀)
      have hpos : 0 < (𝒜.toOuterMeasure {S : σ | eval S (oracle i₀) = graph i₀}).toReal :=
        lt_of_le_of_lt hp_nonneg (hbad i₀ hi₀)
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (hbad i₀ hi₀)
    simpa [mul_comm] using ENNReal.mul_lt_mul_left hμ0 hμtop hlt_prob
  have hsum_ne_top : (∑' i : ι, μ i * ENNReal.ofReal p) ≠ ∞ := by
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    exact ENNReal.ofReal_ne_top
  have hstrict :
      (∑' i : ι, μ i * ENNReal.ofReal p) <
        ∑' i : ι, μ i * 𝒜.toOuterMeasure {S : σ | eval S (oracle i) = graph i} :=
    ENNReal.tsum_lt_tsum hsum_ne_top hle_term hlt_i0
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul] at hstrict
  exact (lt_of_lt_of_le hstrict hle_p).false

/-- Fixed-oracle random-graph form of `exists_reconstructProb_le_of_forall_pair`: if every
strategy `S ∈ 𝒜.support` succeeds on a random graph `G ∼ μ` with probability at most `p`, then
some `H ∈ μ.support` has randomized reconstruction probability at most `p`. -/
theorem exists_reconstructProb_le_of_forall {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF (SimpleGraph V))
    (oracle : SimpleGraph V → Finset V → Finset V) (𝒜 : PMF σ) {p : ℝ}
    (hp : ∀ S ∈ 𝒜.support,
      (μ.toOuterMeasure {G : SimpleGraph V | eval S (oracle G) = G}).toReal ≤ p) :
    ∃ H ∈ μ.support, reconstructProb eval 𝒜 H (oracle H) ≤ p :=
  exists_reconstructProb_le_of_forall_pair eval μ id oracle 𝒜 hp

/-- Support-supremum paired form of Yao's averaging principle (`lem:strattoalg`): there exists
`i ∈ μ.support` whose randomized reconstruction probability is at most
`⨆ S : 𝒜.support, Pr_{j ∼ μ}[eval S (oracle j) = graph j]`. -/
theorem exists_reconstructProb_le_iSup_support_pair {σ ι : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V)) (𝒜 : PMF σ) :
    ∃ i ∈ μ.support, reconstructProb eval 𝒜 (graph i) (oracle i) ≤
      ⨆ S : 𝒜.support, (μ.toOuterMeasure {j : ι | eval S.1 (oracle j) = graph j}).toReal := by
  refine exists_reconstructProb_le_of_forall_pair eval μ graph oracle 𝒜 fun S hS ↦ ?_
  refine le_ciSup (f := fun S' : 𝒜.support ↦
    (μ.toOuterMeasure {j : ι | eval S'.1 (oracle j) = graph j}).toReal)
    ⟨1, Set.forall_mem_range.mpr fun S' ↦ ?_⟩ ⟨S, hS⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)

/-- Fixed-oracle support-supremum form of Yao's averaging principle (`lem:strattoalg`): for any
random graph distribution `μ` and oracle assignment `oracle`, there exists `H ∈ μ.support` whose
randomized reconstruction probability is at most
`⨆ S : 𝒜.support, Pr_{G ∼ μ}[eval S (oracle G) = G]`. -/
theorem exists_reconstructProb_le_iSup_support {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF (SimpleGraph V))
    (oracle : SimpleGraph V → Finset V → Finset V) (𝒜 : PMF σ) :
    ∃ H ∈ μ.support, reconstructProb eval 𝒜 H (oracle H) ≤
      ⨆ S : 𝒜.support, (μ.toOuterMeasure {G : SimpleGraph V | eval S.1 (oracle G) = G}).toReal :=
  exists_reconstructProb_le_iSup_support_pair eval μ id oracle 𝒜

/-- Strategy-family supremum form of Yao's averaging principle (`lem:strattoalg`): for any family
`𝒮 : Set σ` containing `𝒜.support`, there exists `i ∈ μ.support` with
`reconstructProb eval 𝒜 (graph i) (oracle i) ≤ ⨆ S : 𝒮, Pr[eval S (oracle j) = graph j]`. -/
theorem exists_reconstructProb_le_iSup_mem_pair {σ ι : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V))
    (𝒜 : PMF σ) {𝒮 : Set σ} (h𝒮 : 𝒜.support ⊆ 𝒮) :
    ∃ i ∈ μ.support, reconstructProb eval 𝒜 (graph i) (oracle i) ≤
      ⨆ S : 𝒮, (μ.toOuterMeasure {j : ι | eval S.1 (oracle j) = graph j}).toReal := by
  refine exists_reconstructProb_le_of_forall_pair eval μ graph oracle 𝒜 fun S hS ↦ ?_
  refine le_ciSup (f := fun S' : 𝒮 ↦
    (μ.toOuterMeasure {j : ι | eval S'.1 (oracle j) = graph j}).toReal)
    ⟨1, Set.forall_mem_range.mpr fun S' ↦ ?_⟩ ⟨S, h𝒮 hS⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)

/-- Full-type supremum form of Yao's averaging principle over a paired distribution
`(graph, oracle)`. -/
theorem exists_reconstructProb_le_iSup_pair {σ ι : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V)) (𝒜 : PMF σ) :
    ∃ i ∈ μ.support, reconstructProb eval 𝒜 (graph i) (oracle i) ≤
      ⨆ S : σ, (μ.toOuterMeasure {j : ι | eval S (oracle j) = graph j}).toReal := by
  refine exists_reconstructProb_le_of_forall_pair eval μ graph oracle 𝒜 fun S _ ↦ ?_
  refine le_ciSup (f := fun S' : σ ↦
    (μ.toOuterMeasure {j : ι | eval S' (oracle j) = graph j}).toReal)
    ⟨1, Set.forall_mem_range.mpr fun S' ↦ ?_⟩ S
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)

/-- Fixed-oracle random-graph full-type supremum form of Yao's averaging principle. -/
theorem exists_reconstructProb_le_iSup {σ : Type*}
    (eval : σ → (Finset V → Finset V) → SimpleGraph V) (μ : PMF (SimpleGraph V))
    (oracle : SimpleGraph V → Finset V → Finset V) (𝒜 : PMF σ) :
    ∃ H ∈ μ.support, reconstructProb eval 𝒜 H (oracle H) ≤
      ⨆ S : σ, (μ.toOuterMeasure {G : SimpleGraph V | eval S (oracle G) = G}).toReal :=
  exists_reconstructProb_le_iSup_pair eval μ id oracle 𝒜

/-- Support-supremum bound from `ReconstructsWithProb` over a paired distribution `(graph, oracle)`
supported on bounded-degree graphs with MIS oracles. -/
theorem ReconstructsWithProb.le_iSup_support_pair {σ ι : Type*}
    {eval : σ → (Finset V → Finset V) → SimpleGraph V} {𝒜 : PMF σ} {Δ : ℕ} {p : ℝ}
    (h𝒜 : ReconstructsWithProb eval 𝒜 Δ p) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V))
    (hdeg : ∀ i ∈ μ.support, ∀ v : V, ((graph i).neighborSet v).ncard ≤ Δ)
    (horacle : ∀ i ∈ μ.support, IsMisOracle (graph i) (oracle i)) :
    p ≤ ⨆ S : 𝒜.support,
      (μ.toOuterMeasure {j : ι | eval S.1 (oracle j) = graph j}).toReal := by
  obtain ⟨i, hi, hle⟩ := exists_reconstructProb_le_iSup_support_pair eval μ graph oracle 𝒜
  exact (h𝒜 (hdeg i hi) (oracle i) (horacle i hi)).trans hle

/-- Full-type supremum bound from `ReconstructsWithProb` over a paired distribution
`(graph, oracle)` supported on bounded-degree graphs with MIS oracles. -/
theorem ReconstructsWithProb.le_iSup_pair {σ ι : Type*}
    {eval : σ → (Finset V → Finset V) → SimpleGraph V} {𝒜 : PMF σ} {Δ : ℕ} {p : ℝ}
    (h𝒜 : ReconstructsWithProb eval 𝒜 Δ p) (μ : PMF ι)
    (graph : ι → SimpleGraph V) (oracle : ι → (Finset V → Finset V))
    (hdeg : ∀ i ∈ μ.support, ∀ v : V, ((graph i).neighborSet v).ncard ≤ Δ)
    (horacle : ∀ i ∈ μ.support, IsMisOracle (graph i) (oracle i)) :
    p ≤ ⨆ S : σ, (μ.toOuterMeasure {j : ι | eval S (oracle j) = graph j}).toReal := by
  obtain ⟨i, hi, hle⟩ := exists_reconstructProb_le_iSup_pair eval μ graph oracle 𝒜
  exact (h𝒜 (hdeg i hi) (oracle i) (horacle i hi)).trans hle

end YaoAveraging

/-! ### 3. Concrete Finite Check -/

section ConcreteCheck

/-- Concrete check of Yao's support-supremum averaging on `Fin 2` for a depth-`0` randomized
strategy guessing `⊥`. -/
theorem exists_reconstructProb_le_iSup_support_fin_two :
    let 𝒜 : PMF (MisAdaptiveStrategy (Fin 2) 0) := PMF.pure (.done ⊥)
    let μ : PMF (SimpleGraph (Fin 2)) :=
      uniformFinsetPMF (Finset.univ : Finset (SimpleGraph (Fin 2))) Finset.univ_nonempty
    ∃ H ∈ μ.support, reconstructProb MisAdaptiveStrategy.eval 𝒜 H (fun _ ↦ ∅) ≤
      ⨆ S : 𝒜.support,
        (μ.toOuterMeasure {G : SimpleGraph (Fin 2) |
          MisAdaptiveStrategy.eval S.1 (fun _ ↦ ∅) = G}).toReal :=
  exists_reconstructProb_le_iSup_support MisAdaptiveStrategy.eval _ _ _

end ConcreteCheck

end Papers.arxiv_2404_03472
