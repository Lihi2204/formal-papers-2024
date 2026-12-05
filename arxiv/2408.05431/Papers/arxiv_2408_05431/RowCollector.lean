module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Gomez-Leos, Oscar López, "Simple
   and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan", arXiv:2408.05431
   (v1), https://arxiv.org/abs/2408.05431v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05431.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Row Collector Analysis over `ZMod 2` and `ℝ`

Formalizes Section 4 of `arXiv:2408.05431v1`: `claim:maximal-subset`, `claim:markovchain`, and
`lemma:rowcollector` (repaired to require `2 ≤ d` so `(dN)^2 log d > 0`), together with a
compiling counterexample to the path-counting step `(e)` in the proof of `claim:markovchain`.

## Main declarations

* `Papers.arxiv_2408_05431.rowSampleMeasure`, `Papers.arxiv_2408_05431.sampledRowSet`,
  `Papers.arxiv_2408_05431.cumulativeRowSpan`, `Papers.arxiv_2408_05431.rowCollectorSamples`:
  the uniform i.i.d. sampling measure over `m` rows of `A`, induced index subset `S`, cumulative
  `ZMod 2` row span, and explicit sample budget `2 * d * (d * N - (N - 1))`.
* `Papers.arxiv_2408_05431.claim_maximal_subset`: if a subspace `W` contains a row of `A` and
  `dim W < rank_{F₂}(A)`, at least `d^(N - 1)` rows of `A` lie outside `W`.
* `Papers.arxiv_2408_05431.claim_markovchain`: for `1 ≤ N` and `2 ≤ d`, `m = 2d(dN - (N-1)) ≤
  3(dN)^2 log d` uniform draws yield `dim span = rank_{F₂}(A)` with probability `≥ 2/3`.
* `Papers.arxiv_2408_05431.lemma_rowcollector`: simultaneous full `ZMod 2` and `ℝ` row-space
  recovery with probability `≥ 2/3` (`lemma:rowcollector`, requiring `2 ≤ d`).
* `Papers.arxiv_2408_05431.erratum_markovchain_path_counting_counterexample`: explicit count of
  `33 > 27 = 3^(1*3)` `v*`-avoiding length-6 trajectories at `d = 3, N = 1, m = 6`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05431

open MeasureTheory

/-! ### 1. Uniform Row Sampling Measure and Cumulative Span -/

section SamplingSetup

/-- Uniform i.i.d. product measure for drawing `m` row indices of `coeffMatrix` (`Fin N → Fin d`)
uniformly with replacement. -/
noncomputable def rowSampleMeasure (m N d : ℕ) : Measure (Fin m → Fin N → Fin d) :=
  Measure.pi fun _ : Fin m ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))

/-- Definitional expansion of `rowSampleMeasure`. -/
theorem rowSampleMeasure_def (m N d : ℕ) :
    rowSampleMeasure m N d =
      Measure.pi fun _ : Fin m ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d)) :=
  rfl

/-- Subset `S ⊆ Fin N → Fin d` induced by a sample tuple `y : Fin m → Fin N → Fin d`. -/
def sampledRowSet {m N d : ℕ} (y : Fin m → Fin N → Fin d) : Finset (Fin N → Fin d) :=
  Finset.image y Finset.univ

/-- Definitional expansion of `sampledRowSet`. -/
theorem sampledRowSet_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    sampledRowSet y = Finset.image y Finset.univ := rfl

@[simp, grind =] theorem mem_sampledRowSet {m N d : ℕ} (y : Fin m → Fin N → Fin d)
    (idx : Fin N → Fin d) : idx ∈ sampledRowSet y ↔ ∃ t : Fin m, y t = idx := by
  simp [sampledRowSet_def]

/-- Cumulative `ZMod 2` span of the sampled rows `coeffRow (ZMod 2) (y t)`. -/
def cumulativeRowSpan {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    Submodule (ZMod 2) (Fin N × Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun t : Fin m ↦ coeffRow (ZMod 2) (y t))

/-- Definitional expansion of `cumulativeRowSpan`. -/
theorem cumulativeRowSpan_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    cumulativeRowSpan y =
      Submodule.span (ZMod 2) (Set.range fun t : Fin m ↦ coeffRow (ZMod 2) (y t)) := rfl

/-- `cumulativeRowSpan y` coincides with the `ZMod 2` row space of `D_S A` for
`S = sampledRowSet y`. -/
theorem cumulativeRowSpan_eq_rowSpace {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    cumulativeRowSpan y =
      rowSpace (ZMod 2) (subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y)) := by
  rw [cumulativeRowSpan_def, rowSpace_def]
  congr 1
  ext v
  simp only [Set.mem_range, Matrix.row_apply']
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨y t, (mem_sampledRowSet y (y t)).mpr ⟨t, rfl⟩⟩, ?_⟩
    ext p
    simp [subMatrixRows_apply]
  · rintro ⟨⟨idx, hidx⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_sampledRowSet y idx).mp hidx
    refine ⟨t, ?_⟩
    ext p
    simp [subMatrixRows_apply]

/-- Explicit sample budget `m = 2d(dN - (N - 1))` used in `claim_markovchain` and
`lemma_rowcollector`. -/
def rowCollectorSamples (N d : ℕ) : ℕ :=
  2 * d * (d * N - (N - 1))

/-- Definitional expansion of `rowCollectorSamples`. -/
theorem rowCollectorSamples_def (N d : ℕ) :
    rowCollectorSamples N d = 2 * d * (d * N - (N - 1)) := rfl

private lemma isProbabilityMeasure_uniform_fin_fun (N d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))) := by
  refine ⟨?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (Finset.univ : Finset (Fin N → Fin d)).Nonempty := Finset.univ_nonempty
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- `rowSampleMeasure m N d` is a probability measure whenever `0 < d`. -/
theorem isProbabilityMeasure_rowSampleMeasure (m N d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (rowSampleMeasure m N d) := by
  have := isProbabilityMeasure_uniform_fin_fun N d hd
  rw [rowSampleMeasure_def]
  infer_instance

end SamplingSetup

/-! ### 2. `Claim` (`claim:maximal-subset`) -/

section MaximalSubset

private lemma coeffRow_add_coeffRow_eq_phiDiffRow {N d : ℕ} (hd : 0 < d)
    (k : Fin N) (j : Fin d) (g : {k' : Fin N // k' ≠ k} → Fin d) :
    let a : Fin N → Fin d := fun k' ↦ if hk : k' = k then ⟨0, hd⟩ else g ⟨k', hk⟩
    let b : Fin N → Fin d := fun k' ↦ if hk : k' = k then j else g ⟨k', hk⟩
    coeffRow (ZMod 2) a + coeffRow (ZMod 2) b = phiDiffRow (ZMod 2) hd k j := by
  intro a b
  ext ⟨k', ℓ⟩
  simp only [Pi.add_apply, coeffRow_apply, phiDiffRow_apply, eq_comm]
  by_cases hk : k' = k
  · subst hk
    simp only [dite_true, a, b, ↓reduceIte]
    simp only [@eq_comm _ j ℓ]
    have hz : ∀ x y : ZMod 2, x - y = x + y := by decide
    exact hz _ _
  · simp only [hk, dite_false, a, b]
    rw [ite_eq_right (Ne.symm hk)]
    have hx : ∀ x : ZMod 2, (0 : ZMod 2) = x + x := by decide
    exact hx _

/-- `Claim` (`claim:maximal-subset`, generalized to an arbitrary subspace `W` without needing
`W ≤ row_{F₂}(A)` or `0 < N`): if `W` contains at least one row of `A` and `dim W < rank_{F₂}(A)`,
then at least `d^(N - 1)` rows of `A` lie outside `W` (each linearly independent of `W` and
raising its dimension by `1`). -/
theorem claim_maximal_subset {N d : ℕ} (hd : 0 < d)
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2))
    (hW_mem : ∃ idx₀ : Fin N → Fin d, coeffRow (ZMod 2) idx₀ ∈ W)
    (hW_dim : Module.finrank (ZMod 2) W < (coeffMatrix (ZMod 2) N d).rank) :
    d ^ (N - 1) ≤ Nat.card {idx : Fin N → Fin d // coeffRow (ZMod 2) idx ∉ W} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨idx₀, hidx₀⟩ := hW_mem
  have hex : ∃ (k : Fin N) (j : {j : Fin d // j ≠ ⟨0, hd⟩}),
      phiDiffRow (ZMod 2) hd k j.1 ∉ W := by
    by_contra! hall
    have hphi_le : rowSpace (ZMod 2) (phiMatrix (ZMod 2) hd idx₀) ≤ W := by
      rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rcases r with u | ⟨k, j⟩
      · have hu : u = () := Subsingleton.elim u ()
        rw [hu, phiMatrix_row_inl]
        exact hidx₀
      · have heq : (phiMatrix (ZMod 2) hd idx₀).row (Sum.inr (k, j)) =
            phiDiffRow (ZMod 2) hd k j.1 := by
          ext p; rw [phiMatrix_row_inr, phiDiffRow_apply]
        rw [heq]
        exact hall k j
    rw [claim_samerowspace (ZMod 2) hd idx₀] at hphi_le
    have hrank_le : (coeffMatrix (ZMod 2) N d).rank ≤ Module.finrank (ZMod 2) W := by
      rw [Matrix.rank_eq_finrank_span_row, ← rowSpace_def]
      exact Submodule.finrank_mono hphi_le
    omega
  obtain ⟨k, j, hkj⟩ := hex
  classical
  let a : ({k' : Fin N // k' ≠ k} → Fin d) → (Fin N → Fin d) :=
    fun g k' ↦ if hk : k' = k then ⟨0, hd⟩ else g ⟨k', hk⟩
  let b : ({k' : Fin N // k' ≠ k} → Fin d) → (Fin N → Fin d) :=
    fun g k' ↦ if hk : k' = k then j.1 else g ⟨k', hk⟩
  let pick : ({k' : Fin N // k' ≠ k} → Fin d) →
      {idx : Fin N → Fin d // coeffRow (ZMod 2) idx ∉ W} :=
    fun g ↦
      if ha : coeffRow (ZMod 2) (a g) ∈ W then
        ⟨b g, fun hb ↦ hkj (by
          rw [← coeffRow_add_coeffRow_eq_phiDiffRow hd k j.1 g]
          exact Submodule.add_mem W ha hb)⟩
      else ⟨a g, ha⟩
  have hpick_inj : Function.Injective pick := by
    intro g₁ g₂ heq
    funext ⟨k', hk'⟩
    have hcoord := congrFun (congrArg Subtype.val heq) k'
    have h1 : (pick g₁).1 k' = g₁ ⟨k', hk'⟩ := by
      dsimp only [pick]
      split_ifs <;> simp [a, b, hk']
    have h2 : (pick g₂).1 k' = g₂ ⟨k', hk'⟩ := by
      dsimp only [pick]
      split_ifs <;> simp [a, b, hk']
    rwa [h1, h2] at hcoord
  have hcard_dom : Nat.card ({k' : Fin N // k' ≠ k} → Fin d) = d ^ (N - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_eq : Fintype.card {k' : Fin N // k' = k} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨k, rfl⟩, fun ⟨k', hk'⟩ ↦ Subtype.ext hk'⟩
    rw [hcard_eq]
  rw [← hcard_dom]
  exact Nat.card_le_card_of_injective pick hpick_inj

private lemma card_rows_notMem_ge {N d : ℕ} (hd : 0 < d)
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2))
    (hW_dim : Module.finrank (ZMod 2) W < (coeffMatrix (ZMod 2) N d).rank) :
    d ^ (N - 1) ≤ Nat.card {idx : Fin N → Fin d // coeffRow (ZMod 2) idx ∉ W} := by
  by_cases hmem : ∃ idx₀ : Fin N → Fin d, coeffRow (ZMod 2) idx₀ ∈ W
  · exact claim_maximal_subset hd W hmem hW_dim
  · push Not at hmem
    have hbij : Nat.card {idx : Fin N → Fin d // coeffRow (ZMod 2) idx ∉ W} =
        Nat.card (Fin N → Fin d) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hmem)
    rw [hbij, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right hd (Nat.sub_le N 1)

end MaximalSubset

/-! ### 3. Exponential Potential Analysis (`claim:markovchain`) and `lemma:rowcollector` -/

section MarkovChainAndRowCollector

private noncomputable def rowPotential (N d : ℕ)
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) : ℝ :=
  if Module.finrank (ZMod 2) W < d * N - (N - 1) then
    (2 : ℝ) ^ (d * N - (N - 1) - Module.finrank (ZMod 2) W)
  else 0

private lemma rowPotential_nonneg {N d : ℕ}
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) : 0 ≤ rowPotential N d W := by
  unfold rowPotential
  split_ifs <;> positivity

private lemma rowPotential_step_le {N d : ℕ}
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) (idx : Fin N → Fin d) :
    rowPotential N d (W ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) idx}) ≤
      let _ := Classical.propDecidable
      if coeffRow (ZMod 2) idx ∈ W then rowPotential N d W
      else (1 / 2 : ℝ) * rowPotential N d W := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hmem : coeffRow (ZMod 2) idx ∈ W
  · have hsup : W ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) idx} = W :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    simp [hmem]
  · simp only [hmem, ↓reduceIte]
    have hfin : Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) idx}) =
        Module.finrank (ZMod 2) W + 1 :=
      Submodule.finrank_sup_span_singleton hmem
    unfold rowPotential
    rw [hfin]
    by_cases hlt : Module.finrank (ZMod 2) W < d * N - (N - 1)
    · rw [ite_eq_left hlt]
      by_cases hlt1 : Module.finrank (ZMod 2) W + 1 < d * N - (N - 1)
      · rw [ite_eq_left hlt1]
        have hexp : d * N - (N - 1) - Module.finrank (ZMod 2) W =
            (d * N - (N - 1) - (Module.finrank (ZMod 2) W + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        linarith
      · rw [ite_eq_right hlt1]
        positivity
    · rw [ite_eq_right hlt]
      have hge : ¬ Module.finrank (ZMod 2) W + 1 < d * N - (N - 1) := by omega
      rw [ite_eq_right hge]
      simp

private lemma integral_rowPotential_step {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (W : Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) :
    ∫ idx : Fin N → Fin d, rowPotential N d (W ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) idx})
      ∂(Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))) ≤
      (1 - 1 / (2 * (d : ℝ))) * rowPotential N d W := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))) :=
    isProbabilityMeasure_uniform_fin_fun N d hd
  let rhsFn : (Fin N → Fin d) → ℝ := fun idx ↦
    if coeffRow (ZMod 2) idx ∈ W then rowPotential N d W else (1 / 2 : ℝ) * rowPotential N d W
  have hint_lhs : Integrable
      (fun idx : Fin N → Fin d ↦
        rowPotential N d (W ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) idx}))
      (Measure.uniformOfFinset Finset.univ) := .of_finite
  have hint_rhs : Integrable rhsFn (Measure.uniformOfFinset Finset.univ) := .of_finite
  refine le_trans (integral_mono hint_lhs hint_rhs fun idx ↦ by
    simpa [rhsFn] using rowPotential_step_le W idx) ?_
  rw [integral_fintype hint_rhs]
  have hreal : ∀ idx : Fin N → Fin d,
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))).real {idx} =
        ((d : ℝ) ^ N)⁻¹ := by
    intro idx
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ idx),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp [ENNReal.toReal_inv]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum, rhsFn]
  by_cases hlt : Module.finrank (ZMod 2) W < d * N - (N - 1)
  · have hrank : Module.finrank (ZMod 2) W < (coeffMatrix (ZMod 2) N d).rank := by
      rw [(lemma_rankA hN hd).1]; exact hlt
    have hcard_nat := card_rows_notMem_ge hd W hrank
    let Sout := Finset.univ.filter fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∉ W
    let Sin := Finset.univ.filter fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∈ W
    have hcard_out : d ^ (N - 1) ≤ Sout.card := by
      simpa [Sout, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard_nat
    have hsplit : Sout.card + Sin.card = d ^ N := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∉ W)
      simpa [Sout, Sin, Fintype.card_fun, Fintype.card_fin] using this
    have hsum_val :
        (∑ idx : Fin N → Fin d,
          if coeffRow (ZMod 2) idx ∈ W then rowPotential N d W
          else (1 / 2 : ℝ) * rowPotential N d W) =
          ((Sin.card : ℝ) + (1 / 2 : ℝ) * (Sout.card : ℝ)) * rowPotential N d W := by
      have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∈ W)
        (f := fun idx ↦ if coeffRow (ZMod 2) idx ∈ W then rowPotential N d W
          else (1 / 2 : ℝ) * rowPotential N d W)
      rw [← hpart]
      have h1 :
          ∑ x ∈ Finset.univ.filter (fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∈ W),
            (if coeffRow (ZMod 2) x ∈ W then rowPotential N d W
            else (1 / 2 : ℝ) * rowPotential N d W) =
            (Sin.card : ℝ) * rowPotential N d W := by
        rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2]
        simp [Sin]
      have h2 :
          ∑ x ∈ Finset.univ.filter (fun idx : Fin N → Fin d ↦ coeffRow (ZMod 2) idx ∉ W),
            (if coeffRow (ZMod 2) x ∈ W then rowPotential N d W
            else (1 / 2 : ℝ) * rowPotential N d W) =
            (Sout.card : ℝ) * ((1 / 2 : ℝ) * rowPotential N d W) := by
        rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2]
        simp [Sout]
      rw [h1, h2]
      ring
    rw [hsum_val, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (rowPotential_nonneg W)
    have hdn_pos : (0 : ℝ) < (d : ℝ) ^ N := by positivity
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hcast_split : (Sout.card : ℝ) + (Sin.card : ℝ) = (d : ℝ) ^ N := by exact_mod_cast hsplit
    have hcard_real : (d : ℝ) ^ (N - 1) ≤ (Sout.card : ℝ) := by exact_mod_cast hcard_out
    have hpow_split : (d : ℝ) ^ N = (d : ℝ) ^ (N - 1) * d := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    calc
      ((d : ℝ) ^ N)⁻¹ * ((Sin.card : ℝ) + 1 / 2 * (Sout.card : ℝ))
          = ((d : ℝ) ^ N)⁻¹ * ((d : ℝ) ^ N - 1 / 2 * (Sout.card : ℝ)) := by
        congr 1; linarith
      _ = 1 - ((Sout.card : ℝ) / (2 * (d : ℝ) ^ N)) := by
        field_simp
      _ ≤ 1 - ((d : ℝ) ^ (N - 1) / (2 * (d : ℝ) ^ N)) := by
        gcongr
      _ = 1 - 1 / (2 * (d : ℝ)) := by
        rw [hpow_split]
        field_simp
  · have hzero : rowPotential N d W = 0 := by
      unfold rowPotential
      rw [ite_eq_right hlt]
    simp [hzero]

private lemma cumulativeRowSpan_le_rowSpace {m N d : ℕ} (y : Fin m → Fin N → Fin d) :
    cumulativeRowSpan y ≤ rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d) := by
  rw [cumulativeRowSpan_def, rowSpace_def, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact Submodule.subset_span ⟨y t, rfl⟩

private lemma cumulativeRowSpan_insertNth_last {m N d : ℕ}
    (last : Fin N → Fin d) (init : Fin m → Fin N → Fin d) :
    cumulativeRowSpan (Fin.insertNth (Fin.last m) last init) =
      cumulativeRowSpan init ⊔ Submodule.span (ZMod 2) {coeffRow (ZMod 2) last} := by
  rw [cumulativeRowSpan_def, cumulativeRowSpan_def]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    refine Fin.lastCases ?_ ?_ t
    · simp only [Fin.insertNth_apply_same]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · intro i
      dsimp only
      rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨(Fin.last m).succAbove i, ?_⟩
      simp
    · rintro _ rfl
      refine Submodule.subset_span ⟨Fin.last m, ?_⟩
      simp

private lemma integral_rowPotential_le {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (m : ℕ) :
    ∫ y : Fin m → Fin N → Fin d, rowPotential N d (cumulativeRowSpan y) ∂(rowSampleMeasure m N d) ≤
      (1 - 1 / (2 * (d : ℝ))) ^ m * (2 : ℝ) ^ (d * N - (N - 1)) := by
  induction m with
  | zero =>
    have : IsProbabilityMeasure (rowSampleMeasure 0 N d) :=
      isProbabilityMeasure_rowSampleMeasure 0 N d hd
    have hbot : ∀ y : Fin 0 → Fin N → Fin d, cumulativeRowSpan y = ⊥ := by
      intro y
      rw [cumulativeRowSpan_def, Set.range_eq_empty, Submodule.span_empty]
    simp_rw [hbot]
    rw [integral_const, probReal_univ, one_smul]
    have hpos : 0 < d * N - (N - 1) := by
      have : N - 1 < d * N := lt_of_lt_of_le (Nat.sub_lt hN Nat.zero_lt_one)
        (Nat.le_mul_of_pos_left N hd)
      omega
    unfold rowPotential
    rw [finrank_bot, ite_eq_left hpos, Nat.sub_zero, pow_zero, one_mul]
  | succ m ih =>
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Fin d))
    have : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin_fun N d hd
    have : IsProbabilityMeasure (rowSampleMeasure m N d) :=
      isProbabilityMeasure_rowSampleMeasure m N d hd
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
    have hcomp :
        ∫ y : Fin (m + 1) → Fin N → Fin d, rowPotential N d (cumulativeRowSpan y)
          ∂(rowSampleMeasure (m + 1) N d) =
          ∫ p : (Fin N → Fin d) × (Fin m → Fin N → Fin d),
            rowPotential N d (cumulativeRowSpan (Fin.insertNth (Fin.last m) p.1 p.2))
            ∂(μ.prod (rowSampleMeasure m N d)) := by
      simp_rw [rowSampleMeasure_def]
      exact (hmp.integral_comp' (g := fun y ↦ rowPotential N d (cumulativeRowSpan y))).symm
    rw [hcomp]
    have hint_prod : Integrable
        (fun p : (Fin N → Fin d) × (Fin m → Fin N → Fin d) ↦
          rowPotential N d (cumulativeRowSpan (Fin.insertNth (Fin.last m) p.1 p.2)))
        (μ.prod (rowSampleMeasure m N d)) := .of_finite
    rw [integral_prod_symm _ hint_prod]
    have hpoint : ∀ tail : Fin m → Fin N → Fin d,
        ∫ last : Fin N → Fin d,
          rowPotential N d (cumulativeRowSpan (Fin.insertNth (Fin.last m) last tail)) ∂μ ≤
          (1 - 1 / (2 * (d : ℝ))) * rowPotential N d (cumulativeRowSpan tail) := by
      intro tail
      simp_rw [cumulativeRowSpan_insertNth_last]
      exact integral_rowPotential_step hN hd (cumulativeRowSpan tail)
    have hint_outer1 : Integrable
        (fun tail : Fin m → Fin N → Fin d ↦
          ∫ last : Fin N → Fin d,
            rowPotential N d (cumulativeRowSpan (Fin.insertNth (Fin.last m) last tail)) ∂μ)
        (rowSampleMeasure m N d) := .of_finite
    have hint_outer2 : Integrable
        (fun tail : Fin m → Fin N → Fin d ↦
          (1 - 1 / (2 * (d : ℝ))) * rowPotential N d (cumulativeRowSpan tail))
        (rowSampleMeasure m N d) := .of_finite
    refine le_trans (integral_mono hint_outer1 hint_outer2 hpoint) ?_
    rw [integral_const_mul]
    have hcoeff : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
      have : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      linarith [div_le_one_of_le₀ this (by positivity)]
    calc
      (1 - 1 / (2 * (d : ℝ))) *
          ∫ tail : Fin m → Fin N → Fin d, rowPotential N d (cumulativeRowSpan tail)
            ∂(rowSampleMeasure m N d)
          ≤ (1 - 1 / (2 * (d : ℝ))) *
              ((1 - 1 / (2 * (d : ℝ))) ^ m * (2 : ℝ) ^ (d * N - (N - 1))) :=
        mul_le_mul_of_nonneg_left ih hcoeff
      _ = (1 - 1 / (2 * (d : ℝ))) ^ (m + 1) * (2 : ℝ) ^ (d * N - (N - 1)) := by
        rw [pow_succ']; ring

/-- Sample budget bound: for `1 ≤ N` and `2 ≤ d`,
`rowCollectorSamples N d ≤ 3 * (d * N)^2 * log d`. -/
theorem rowCollectorSamples_le {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) :
    (rowCollectorSamples N d : ℝ) ≤ 3 * ((d : ℝ) * N) ^ 2 * Real.log d := by
  have hlog : (2 : ℝ) ≤ 3 * Real.log d := by
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog2 : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd_real
    linarith [Real.log_two_gt_d9]
  have hle : d * N - (N - 1) ≤ d * N := Nat.sub_le _ _
  have hcast : (rowCollectorSamples N d : ℝ) ≤ 2 * ((d : ℝ) * N) ^ 2 := by
    rw [rowCollectorSamples_def]
    have h1 : (d * N - (N - 1) : ℕ) ≤ d * N := hle
    have h1r : ((d * N - (N - 1) : ℕ) : ℝ) ≤ (d : ℝ) * N := by exact_mod_cast h1
    have hd_le : (d : ℝ) ≤ (d : ℝ) * N := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    push_cast
    nlinarith
  have hdn_sq : (0 : ℝ) ≤ ((d : ℝ) * N) ^ 2 := sq_nonneg _
  calc
    (rowCollectorSamples N d : ℝ) ≤ 2 * ((d : ℝ) * N) ^ 2 := hcast
    _ ≤ (3 * Real.log d) * ((d : ℝ) * N) ^ 2 := mul_le_mul_of_nonneg_right hlog hdn_sq
    _ = 3 * ((d : ℝ) * N) ^ 2 * Real.log d := by ring

/-- `Claim` (`claim:markovchain`, repaired to `2 ≤ d`): with `m = 2d(dN - (N - 1)) ≤
3(dN)^2 log d` uniform row draws, the cumulative `ZMod 2` span reaches `rank_{F₂}(A)` with
probability at least `2/3`. -/
theorem claim_markovchain {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) :
    (rowCollectorSamples N d : ℝ) ≤ 3 * ((d : ℝ) * N) ^ 2 * Real.log d ∧
      (2 : ℝ) / 3 ≤
        (rowSampleMeasure (rowCollectorSamples N d) N d).real
          {y |
            Module.finrank (ZMod 2) (cumulativeRowSpan y) = (coeffMatrix (ZMod 2) N d).rank} := by
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have : IsProbabilityMeasure (rowSampleMeasure (rowCollectorSamples N d) N d) :=
    isProbabilityMeasure_rowSampleMeasure (rowCollectorSamples N d) N d hd_pos
  refine ⟨rowCollectorSamples_le hN hd, ?_⟩
  let r : ℕ := d * N - (N - 1)
  have hr2 : 2 ≤ r := by
    dsimp [r]
    have hdn : 2 * N ≤ d * N := Nat.mul_le_mul_right N hd
    omega
  let bad : Set (Fin (rowCollectorSamples N d) → Fin N → Fin d) :=
    {y | Module.finrank (ZMod 2) (cumulativeRowSpan y) ≠ (coeffMatrix (ZMod 2) N d).rank}
  have hsub : bad ⊆ {y | (2 : ℝ) ≤ rowPotential N d (cumulativeRowSpan y)} := by
    intro y hy
    have hle : Module.finrank (ZMod 2) (cumulativeRowSpan y) ≤ (coeffMatrix (ZMod 2) N d).rank := by
      rw [Matrix.rank_eq_finrank_span_row, ← rowSpace_def]
      exact Submodule.finrank_mono (cumulativeRowSpan_le_rowSpace y)
    have hlt : Module.finrank (ZMod 2) (cumulativeRowSpan y) < d * N - (N - 1) := by
      rw [← (lemma_rankA hN_pos hd_pos).1]
      exact lt_of_le_of_ne hle hy
    change (2 : ℝ) ≤ rowPotential N d (cumulativeRowSpan y)
    unfold rowPotential
    rw [ite_eq_left hlt]
    have hexp : 1 ≤ d * N - (N - 1) - Module.finrank (ZMod 2) (cumulativeRowSpan y) := by omega
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (d * N - (N - 1) - Module.finrank (ZMod 2) (cumulativeRowSpan y)) :=
        pow_le_pow_right₀ (by norm_num) hexp
  have hmarkov :
      (2 : ℝ) * (rowSampleMeasure (rowCollectorSamples N d) N d).real
          {y | (2 : ℝ) ≤ rowPotential N d (cumulativeRowSpan y)} ≤
        ∫ y, rowPotential N d (cumulativeRowSpan y)
          ∂(rowSampleMeasure (rowCollectorSamples N d) N d) :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun y ↦ rowPotential_nonneg (cumulativeRowSpan y)) .of_finite 2
  have hbad_le : (rowSampleMeasure (rowCollectorSamples N d) N d).real bad ≤ (1 : ℝ) / 3 := by
    have h1 : (rowSampleMeasure (rowCollectorSamples N d) N d).real bad ≤
        (rowSampleMeasure (rowCollectorSamples N d) N d).real
          {y | (2 : ℝ) ≤ rowPotential N d (cumulativeRowSpan y)} :=
      measureReal_mono hsub
    have hpot := integral_rowPotential_le hN_pos hd_pos (rowCollectorSamples N d)
    have h2 : (rowSampleMeasure (rowCollectorSamples N d) N d).real
        {y | (2 : ℝ) ≤ rowPotential N d (cumulativeRowSpan y)} ≤
        (1 - 1 / (2 * (d : ℝ))) ^ (rowCollectorSamples N d) * (2 : ℝ) ^ (r - 1) := by
      have hr1 : (2 : ℝ) ^ r = (2 : ℝ) * (2 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [hr1] at hpot
      linarith
    have hexp_step : 1 - 1 / (2 * (d : ℝ)) ≤ Real.exp (-(1 / (2 * (d : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * (d : ℝ))))]
    have hnonneg : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
      have : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      linarith [div_le_one_of_le₀ this (by positivity)]
    have hpow_exp : (1 - 1 / (2 * (d : ℝ))) ^ (rowCollectorSamples N d) ≤ Real.exp (-(r : ℝ)) := by
      calc
        (1 - 1 / (2 * (d : ℝ))) ^ (rowCollectorSamples N d)
            ≤ (Real.exp (-(1 / (2 * (d : ℝ))))) ^ (rowCollectorSamples N d) :=
          pow_le_pow_left₀ hnonneg hexp_step _
        _ = Real.exp ((rowCollectorSamples N d : ℝ) * -(1 / (2 * (d : ℝ)))) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp (-(r : ℝ)) := by
          rw [rowCollectorSamples_def]
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          push_cast
          congr 1
          change (2 * (d : ℝ) * (r : ℝ)) * -(1 / (2 * (d : ℝ))) = -(r : ℝ)
          field_simp
    have hnum : Real.exp (-(r : ℝ)) * (2 : ℝ) ^ (r - 1) ≤ (1 : ℝ) / 3 := by
      have hexp_r : Real.exp (-(r : ℝ)) = (Real.exp (-1)) ^ r := by
        rw [← Real.exp_nat_mul]; simp
      have hr_pos : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
      rw [hexp_r, hr_pos, show (Real.exp (-1)) ^ r * ((2 : ℝ) ^ r / 2) =
          (2 * Real.exp (-1)) ^ r / 2 by rw [mul_pow]; ring]
      have hbase_le : 2 * Real.exp (-1) ≤ (3 : ℝ) / 4 := by
        linarith [Real.exp_neg_one_lt_d9]
      have hbase_nonneg : 0 ≤ 2 * Real.exp (-1) := by positivity
      have hp1 : (2 * Real.exp (-1)) ^ r ≤ ((3 : ℝ) / 4) ^ r := by gcongr
      have hp2 : ((3 : ℝ) / 4) ^ r ≤ ((3 : ℝ) / 4) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr2
      linarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right hpow_exp (by positivity)).trans hnum))
  have hcompl :
      {y : Fin (rowCollectorSamples N d) → Fin N → Fin d |
          Module.finrank (ZMod 2) (cumulativeRowSpan y) = (coeffMatrix (ZMod 2) N d).rank} =
        badᶜ := by
    ext y; simp [bad]
  rw [hcompl, measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
  linarith

/-- `Lemma` (`lemma:rowcollector`, repaired to `2 ≤ d`): drawing
`m = rowCollectorSamples N d ≤ 3(dN)^2 log d` uniform rows ensures
`row_{F₂}(D_S A) = row_{F₂}(A)` and `row_ℝ(D_S A) = row_ℝ(A)` simultaneously with probability at
least `2/3`. -/
theorem lemma_rowcollector {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) :
    (rowCollectorSamples N d : ℝ) ≤ 3 * ((d : ℝ) * N) ^ 2 * Real.log d ∧
      (2 : ℝ) / 3 ≤
        (rowSampleMeasure (rowCollectorSamples N d) N d).real
          {y |
            rowSpace (ZMod 2) (subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y)) =
                rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d) ∧
              rowSpace ℝ (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)) =
                rowSpace ℝ (coeffMatrix ℝ N d)} := by
  have hd_pos : 0 < d := by omega
  have hN_pos : 0 < N := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsProbabilityMeasure (rowSampleMeasure (rowCollectorSamples N d) N d) :=
    isProbabilityMeasure_rowSampleMeasure (rowCollectorSamples N d) N d hd_pos
  obtain ⟨hm_le, hprob⟩ := claim_markovchain hN hd
  refine ⟨hm_le, hprob.trans (measureReal_mono fun y hy ↦ ?_)⟩
  have hF2 :
      rowSpace (ZMod 2) (subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y)) =
        rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d) := by
    rw [← cumulativeRowSpan_eq_rowSpace]
    refine Submodule.eq_of_le_of_finrank_eq (cumulativeRowSpan_le_rowSpace y) ?_
    rw [rowSpace_def, ← Matrix.rank_eq_finrank_span_row]
    exact hy
  have hR_le :
      rowSpace ℝ (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)) ≤
        rowSpace ℝ (coeffMatrix ℝ N d) := by
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨⟨idx, _⟩, rfl⟩
    have hrow : (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)).row ⟨idx, ‹_›⟩ =
        (coeffMatrix ℝ N d).row idx := by
      ext p; simp [subMatrixRows_apply]
    rw [hrow]
    exact row_mem_rowSpace ℝ (coeffMatrix ℝ N d) idx
  have hrank_ineq :
      (subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y)).rank ≤
        (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)).rank := by
    let B : Matrix (sampledRowSet y) (Fin N × Fin d) ℤ :=
      subMatrixRows (coeffMatrix ℤ N d) (sampledRowSet y)
    have hB2 : B.map (Int.castRingHom (ZMod 2)) =
        subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y) := by
      ext ⟨idx, hidx⟩ p
      simp only [B, Matrix.map_apply, subMatrixRows_apply, coeffMatrix_apply, coeffRow_apply]
      split_ifs <;> simp
    have hBR : B.map (Int.castRingHom ℝ) =
        subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y) := by
      ext ⟨idx, hidx⟩ p
      simp only [B, Matrix.map_apply, subMatrixRows_apply, coeffMatrix_apply, coeffRow_apply]
      split_ifs <;> simp
    rw [← hB2, ← hBR]
    exact fact_r_gf2_rank B
  have hrank_eq :
      (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)).rank = (coeffMatrix ℝ N d).rank := by
    have h1 : (subMatrixRows (coeffMatrix (ZMod 2) N d) (sampledRowSet y)).rank =
        d * N - (N - 1) := by
      rw [Matrix.rank_eq_finrank_span_row, ← rowSpace_def, hF2, rowSpace_def,
        ← Matrix.rank_eq_finrank_span_row, (lemma_rankA hN_pos hd_pos).1]
    have h2 : (subMatrixRows (coeffMatrix ℝ N d) (sampledRowSet y)).rank ≤ d * N - (N - 1) := by
      rw [← (lemma_rankA hN_pos hd_pos).2, Matrix.rank_eq_finrank_span_row, ← rowSpace_def,
        Matrix.rank_eq_finrank_span_row, ← rowSpace_def]
      exact Submodule.finrank_mono hR_le
    rw [(lemma_rankA hN_pos hd_pos).2]
    omega
  refine ⟨hF2, Submodule.eq_of_le_of_finrank_eq hR_le ?_⟩
  rw [rowSpace_def, ← Matrix.rank_eq_finrank_span_row, hrank_eq, Matrix.rank_eq_finrank_span_row,
    ← rowSpace_def]

end MarkovChainAndRowCollector

/-! ### 4. Counterexample to Proof Step (e) of `claim:markovchain` -/

section PathCountingCounterexample

/-- Cumulative `ZMod 2` span of the first `t` sampled rows along sequence `y`. -/
noncomputable def prefixSpan {m N d : ℕ} (y : Fin m → Fin N → Fin d) (t : Fin m) :
    Submodule (ZMod 2) (Fin N × Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ s : Fin m, s ≤ t ∧ coeffRow (ZMod 2) (y s) = v}

/-- Definitional expansion of `prefixSpan`. -/
theorem prefixSpan_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) (t : Fin m) :
    prefixSpan y t =
      Submodule.span (ZMod 2) {v | ∃ s : Fin m, s ≤ t ∧ coeffRow (ZMod 2) (y s) = v} := rfl

/-- Markov chain state `(dim prefixSpan y t, prefixSpan y t)` at time `t`. -/
noncomputable def markovTrajectory {m N d : ℕ} (y : Fin m → Fin N → Fin d) (t : Fin m) :
    ℕ × Submodule (ZMod 2) (Fin N × Fin d → ZMod 2) :=
  (Module.finrank (ZMod 2) (prefixSpan y t), prefixSpan y t)

/-- Definitional expansion of `markovTrajectory`. -/
theorem markovTrajectory_def {m N d : ℕ} (y : Fin m → Fin N → Fin d) (t : Fin m) :
    markovTrajectory y t = (Module.finrank (ZMod 2) (prefixSpan y t), prefixSpan y t) := rfl

/-- The set of `v*`-avoiding length-`m` vertex trajectories in the Markov chain of
`claim:markovchain`. -/
def avoidingTrajectories (N d m : ℕ) :
    Set (Fin m → ℕ × Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) :=
  {v | ∃ y : Fin m → Fin N → Fin d,
    v = markovTrajectory y ∧
      ∀ t : Fin m, v t ≠ (d * N - (N - 1), rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d))}

/-- Definitional expansion of `avoidingTrajectories`. -/
theorem avoidingTrajectories_def (N d m : ℕ) :
    avoidingTrajectories N d m =
      {v | ∃ y : Fin m → Fin N → Fin d,
        v = markovTrajectory y ∧
          ∀ t : Fin m,
            v t ≠ (d * N - (N - 1), rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d))} := rfl

@[simp, grind =] theorem mem_avoidingTrajectories (N d m : ℕ)
    (v : Fin m → ℕ × Submodule (ZMod 2) (Fin N × Fin d → ZMod 2)) :
    v ∈ avoidingTrajectories N d m ↔
      ∃ y : Fin m → Fin N → Fin d,
        v = markovTrajectory y ∧
          ∀ t : Fin m,
            v t ≠ (d * N - (N - 1), rowSpace (ZMod 2) (coeffMatrix (ZMod 2) N d)) := Iff.rfl

private lemma mem_prefixSpan_coeffRow_iff_one_three (y : Fin 6 → Fin 1 → Fin 3) (t : Fin 6)
    (q : Fin 3) (hq : ∀ s : Fin 6, s ≤ t → y s 0 ≠ q) :
    coeffRow (ZMod 2) (fun _ : Fin 1 ↦ q) ∉ prefixSpan y t := by
  intro hmem
  have hle : prefixSpan y t ≤
      LinearMap.ker (LinearMap.proj (q : Fin 3) ∘ₗ
        (LinearMap.funLeft (ZMod 2) (ZMod 2) fun j : Fin 3 ↦ ((0 : Fin 1), j))) := by
    rw [prefixSpan, Submodule.span_le]
    rintro v ⟨s, hst, rfl⟩
    have hne : y s 0 ≠ q := hq s hst
    simp [coeffRow_apply, hne]
  have h0 := hle hmem
  simp [coeffRow_apply] at h0

private lemma finrank_prefixSpan_eq_one {y : Fin 6 → Fin 1 → Fin 3} {t : Fin 6} {i : Fin 3}
    (h : ∀ s : Fin 6, s ≤ t → y s 0 = i) :
    Module.finrank (ZMod 2) (prefixSpan y t) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsp : prefixSpan y t = (ZMod 2) ∙ coeffRow (ZMod 2) (fun _ : Fin 1 ↦ i) := by
    refine le_antisymm ?_ ?_
    · rw [prefixSpan, Submodule.span_le]
      rintro v ⟨s, hst, rfl⟩
      have hs : y s = fun _ ↦ i := funext fun x ↦ by rw [Fin.eq_zero x]; exact h s hst
      rw [hs]
      exact Submodule.subset_span (Set.mem_singleton _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.subset_span ⟨0, Fin.zero_le t, ?_⟩
      congr 1; funext x; rw [Fin.eq_zero x]; exact h 0 (Fin.zero_le t)
  rw [hsp]
  refine finrank_span_singleton ?_
  intro hz
  have h0 := congrFun hz (0, i)
  simp [coeffRow_apply] at h0

private lemma finrank_prefixSpan_eq_two {y : Fin 6 → Fin 1 → Fin 3} {t : Fin 6} {i j : Fin 3}
    (hij : i ≠ j) (hi : ∃ s : Fin 6, s ≤ t ∧ y s 0 = i)
    (hj : ∃ s : Fin 6, s ≤ t ∧ y s 0 = j)
    (hall : ∀ s : Fin 6, s ≤ t → y s 0 = i ∨ y s 0 = j) :
    Module.finrank (ZMod 2) (prefixSpan y t) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u : Fin 1 × Fin 3 → ZMod 2 := coeffRow (ZMod 2) (fun _ ↦ i)
  let v : Fin 1 × Fin 3 → ZMod 2 := coeffRow (ZMod 2) (fun _ ↦ j)
  have hsp : prefixSpan y t = ((ZMod 2) ∙ u) ⊔ ((ZMod 2) ∙ v) := by
    refine le_antisymm ?_ ?_
    · rw [prefixSpan, Submodule.span_le]
      rintro w ⟨s, hst, rfl⟩
      rcases hall s hst with hs | hs
      · have hsi : y s = fun _ ↦ i := funext fun x ↦ by rw [Fin.eq_zero x]; exact hs
        exact Submodule.mem_sup_left (by simp [u, hsi])
      · have hsj : y s = fun _ ↦ j := funext fun x ↦ by rw [Fin.eq_zero x]; exact hs
        exact Submodule.mem_sup_right (by simp [v, hsj])
    · refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · obtain ⟨s, hst, hs⟩ := hi
        exact Submodule.subset_span ⟨s, hst, by congr 1; funext x; rw [Fin.eq_zero x]; exact hs⟩
      · obtain ⟨s, hst, hs⟩ := hj
        exact Submodule.subset_span ⟨s, hst, by congr 1; funext x; rw [Fin.eq_zero x]; exact hs⟩
  have hnot : v ∉ (ZMod 2) ∙ u := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congrFun hc (0, j)
    simp [u, v, coeffRow_apply, hij] at h0
  have hfu : Module.finrank (ZMod 2) ((ZMod 2) ∙ u) = 1 := by
    refine finrank_span_singleton ?_
    intro hz
    have h0 := congrFun hz (0, i)
    simp [u, coeffRow_apply] at h0
  rw [hsp, Submodule.finrank_sup_span_singleton hnot, hfu]

private def altCoord (i : Fin 3) (b : Bool) : Fin 3 :=
  if b then ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
  else ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩

private lemma altCoord_ne (i : Fin 3) (b : Bool) : altCoord i b ≠ i := by
  fin_cases i <;> cases b <;> decide

private lemma altCoord_inj (i : Fin 3) : Function.Injective (altCoord i) := by
  intro b₁ b₂ h
  fin_cases i <;> cases b₁ <;> cases b₂ <;> simp_all [altCoord]

/-- Counterexample to step `(e)` in the proof of `claim:markovchain` (`arXiv:2408.05431v1`,
lines 626 and 631–632): for `d = 3, N = 1, m = 6`, there are at least `33` distinct
`v*`-avoiding length-`6` vertex trajectories, exceeding the paper's claimed upper bound
`d^(N * rank_{F₂}(A)) = 3^(1 * 3) = 27`. -/
theorem erratum_markovchain_path_counting_counterexample :
    3 ^ (1 * (coeffMatrix (ZMod 2) 1 3).rank) <
      Nat.card (avoidingTrajectories 1 3 6) := by
  have hr : (coeffMatrix (ZMod 2) 1 3).rank = 3 := by
    rw [(lemma_rankA Nat.one_pos (by omega : 0 < 3)).1]
  rw [hr, one_mul, show (3 : ℕ) ^ 3 = 27 by norm_num]
  let fConst : Fin 3 → (Fin 6 → Fin 1 → Fin 3) := fun i _ _ ↦ i
  let fJump : Fin 3 × Bool × Fin 5 → (Fin 6 → Fin 1 → Fin 3) :=
    fun ⟨i, b, k⟩ t _ ↦ if t.1 ≤ k.1 then i else altCoord i b
  let embed : (Fin 3 ⊕ (Fin 3 × Bool × Fin 5)) → avoidingTrajectories 1 3 6
    | Sum.inl i =>
      ⟨markovTrajectory (fConst i), fConst i, rfl, fun t h ↦ by
        have hdim : (markovTrajectory (fConst i) t).1 = 1 :=
          finrank_prefixSpan_eq_one fun _ _ ↦ rfl
        have h1 : (markovTrajectory (fConst i) t).1 = 1 * 3 - (1 - 1) := congrArg Prod.fst h
        omega⟩
    | Sum.inr p =>
      ⟨markovTrajectory (fJump p), fJump p, rfl, fun t h ↦ by
        have hdim : (markovTrajectory (fJump p) t).1 = 1 ∨
            (markovTrajectory (fJump p) t).1 = 2 := by
          by_cases ht : t.1 ≤ p.2.2.1
          · left
            refine finrank_prefixSpan_eq_one (i := p.1) fun s hst ↦ ?_
            have hs : s.1 ≤ p.2.2.1 := le_trans hst ht
            simp [fJump, hs]
          · right
            refine finrank_prefixSpan_eq_two (altCoord_ne p.1 p.2.1).symm ?_ ?_ ?_
            · refine ⟨0, Fin.zero_le t, ?_⟩
              simp [fJump]
            · refine ⟨t, le_rfl, ?_⟩
              simp [fJump, ht]
            · intro s _
              by_cases hs : s.1 ≤ p.2.2.1 <;> simp [fJump, hs]
        have h1 : (markovTrajectory (fJump p) t).1 = 1 * 3 - (1 - 1) := congrArg Prod.fst h
        omega⟩
  have hinj : Function.Injective embed := by
    have hmem_const : ∀ i q, coeffRow (ZMod 2) (fun _ : Fin 1 ↦ q) ∈ prefixSpan (fConst i) 0 ↔
        q = i := by
      intro i q
      constructor
      · intro hm
        by_contra hqi
        exact mem_prefixSpan_coeffRow_iff_one_three (fConst i) 0 q
          (fun _ _ h ↦ hqi h.symm) hm
      · rintro rfl
        exact Submodule.subset_span ⟨0, le_rfl, rfl⟩
    have hmem_jump0 : ∀ (i : Fin 3) (b : Bool) (k : Fin 5) (q : Fin 3),
        coeffRow (ZMod 2) (fun _ : Fin 1 ↦ q) ∈ prefixSpan (fJump (i, b, k)) 0 ↔ q = i := by
      intro i b k q
      constructor
      · intro hm
        by_contra hqi
        refine mem_prefixSpan_coeffRow_iff_one_three (fJump (i, b, k)) 0 q (fun s hs ↦ ?_) hm
        have hs0 : s = 0 := Fin.le_zero_iff.mp hs
        subst hs0
        simpa [fJump] using Ne.symm hqi
      · rintro rfl
        exact Submodule.subset_span ⟨0, le_rfl, by simp [fJump]⟩
    have hdim_jump_end : ∀ (i : Fin 3) (b : Bool) (k : Fin 5),
        (markovTrajectory (fJump (i, b, k)) ⟨5, by omega⟩).1 = 2 := by
      intro i b k
      refine finrank_prefixSpan_eq_two (altCoord_ne i b).symm
        ⟨0, Fin.zero_le _, by simp [fJump]⟩
        ⟨⟨5, by omega⟩, le_rfl, by simp [fJump, show ¬ (5 ≤ k.1) by omega]⟩
        fun s _ ↦ by by_cases hs : s.1 ≤ k.1 <;> simp [fJump, hs]
    intro x y hxy
    have hv : (embed x).1 = (embed y).1 := congrArg Subtype.val hxy
    rcases x with i₁ | ⟨i₁, b₁, k₁⟩ <;> rcases y with i₂ | ⟨i₂, b₂, k₂⟩
    · have h0 := congrArg (fun f ↦ coeffRow (ZMod 2) (fun _ : Fin 1 ↦ i₁) ∈ (f 0).2) hv
      simp only [embed, markovTrajectory] at h0
      have hm1 : coeffRow (ZMod 2) (fun _ : Fin 1 ↦ i₁) ∈ prefixSpan (fConst i₁) 0 :=
        (hmem_const i₁ i₁).mpr rfl
      rw [h0, hmem_const] at hm1
      rw [hm1]
    · have h5 := congrArg (fun f ↦ (f ⟨5, by omega⟩).1) hv
      simp only [embed, markovTrajectory] at h5
      have hc : (markovTrajectory (fConst i₁) ⟨5, by omega⟩).1 = 1 :=
        finrank_prefixSpan_eq_one fun _ _ ↦ rfl
      have hj := hdim_jump_end i₂ b₂ k₂
      simp only [markovTrajectory] at hc hj
      omega
    · have h5 := congrArg (fun f ↦ (f ⟨5, by omega⟩).1) hv
      simp only [embed, markovTrajectory] at h5
      have hc : (markovTrajectory (fConst i₂) ⟨5, by omega⟩).1 = 1 :=
        finrank_prefixSpan_eq_one fun _ _ ↦ rfl
      have hj := hdim_jump_end i₁ b₁ k₁
      simp only [markovTrajectory] at hc hj
      omega
    · have hi0 := congrArg (fun f ↦ coeffRow (ZMod 2) (fun _ : Fin 1 ↦ i₁) ∈ (f 0).2) hv
      simp only [embed, markovTrajectory] at hi0
      have hi1 : coeffRow (ZMod 2) (fun _ : Fin 1 ↦ i₁) ∈ prefixSpan (fJump (i₁, b₁, k₁)) 0 :=
        (hmem_jump0 i₁ b₁ k₁ i₁).mpr rfl
      rw [hi0, hmem_jump0] at hi1
      subst hi1
      have h5 := congrArg (fun f ↦
          coeffRow (ZMod 2) (fun _ : Fin 1 ↦ altCoord i₁ b₁) ∈ (f ⟨5, by omega⟩).2) hv
      simp only [embed, markovTrajectory] at h5
      have haltsrc : coeffRow (ZMod 2) (fun _ : Fin 1 ↦ altCoord i₁ b₁) ∈
          prefixSpan (fJump (i₁, b₁, k₁)) ⟨5, by omega⟩ :=
        Submodule.subset_span ⟨⟨5, by omega⟩, le_rfl,
          by simp [fJump, show ¬ (5 ≤ k₁.1) by omega]⟩
      rw [h5] at haltsrc
      have hb : b₁ = b₂ := by
        by_contra hne
        have hnot : ∀ s : Fin 6, s ≤ ⟨5, by omega⟩ →
            fJump (i₁, b₂, k₂) s 0 ≠ altCoord i₁ b₁ := by
          intro s _
          by_cases hs : s.1 ≤ k₂.1
          · simpa [fJump, hs] using (altCoord_ne i₁ b₁).symm
          · simpa [fJump, hs] using fun heq ↦ hne ((altCoord_inj i₁ heq).symm)
        exact mem_prefixSpan_coeffRow_iff_one_three _ _ _ hnot haltsrc
      subst hb
      have hk : k₁ = k₂ := by
        by_contra hkne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hlt
        · have hdim1 : (markovTrajectory (fJump (i₁, b₁, k₁)) k₁.succ).1 = 2 := by
            refine finrank_prefixSpan_eq_two (altCoord_ne i₁ b₁).symm
              ⟨0, Fin.zero_le _, by simp [fJump]⟩
              ⟨k₁.succ, le_rfl, by simp [fJump]⟩
              fun s _ ↦ by by_cases hs : s.1 ≤ k₁.1 <;> simp [fJump, hs]
          have hdim2 : (markovTrajectory (fJump (i₁, b₁, k₂)) k₁.succ).1 = 1 := by
            refine finrank_prefixSpan_eq_one (i := i₁) fun s hs ↦ ?_
            have hsle : s.1 ≤ k₂.1 := by
              have : s.1 ≤ k₁.1 + 1 := hs
              omega
            simp [fJump, hsle]
          have hd := congrArg (fun f ↦ (f k₁.succ).1) hv
          simp only [embed] at hd
          omega
        · have hdim1 : (markovTrajectory (fJump (i₁, b₁, k₁)) k₂.succ).1 = 1 := by
            refine finrank_prefixSpan_eq_one (i := i₁) fun s hs ↦ ?_
            have hsle : s.1 ≤ k₁.1 := by
              have : s.1 ≤ k₂.1 + 1 := hs
              omega
            simp [fJump, hsle]
          have hdim2 : (markovTrajectory (fJump (i₁, b₁, k₂)) k₂.succ).1 = 2 := by
            refine finrank_prefixSpan_eq_two (altCoord_ne i₁ b₁).symm
              ⟨0, Fin.zero_le _, by simp [fJump]⟩
              ⟨k₂.succ, le_rfl, by simp [fJump]⟩
              fun s _ ↦ by by_cases hs : s.1 ≤ k₂.1 <;> simp [fJump, hs]
          have hd := congrArg (fun f ↦ (f k₂.succ).1) hv
          simp only [embed] at hd
          omega
      subst hk
      rfl
  have : Finite (avoidingTrajectories 1 3 6) :=
    ((Set.finite_range (markovTrajectory (m := 6) (N := 1) (d := 3))).subset
      fun _ hv ↦ by obtain ⟨y, hy, _⟩ := hv; exact ⟨y, hy.symm⟩).to_subtype
  have hcard_le : 33 ≤ Nat.card (avoidingTrajectories 1 3 6) := by
    have hdom : Nat.card (Fin 3 ⊕ (Fin 3 × Bool × Fin 5)) = 33 := by
      simp
    rw [← hdom]
    exact Nat.card_le_card_of_injective embed hinj
  omega

end PathCountingCounterexample

end Papers.arxiv_2408_05431
