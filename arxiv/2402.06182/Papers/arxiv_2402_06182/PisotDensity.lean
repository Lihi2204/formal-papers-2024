module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06182.Defs

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relative Density, Canonical Enumeration, and Consecutive Differences of Field Pisot Numbers

This module formalizes Section 1 of Toufik Zaïmi, *On the distances between Pisot numbers
generating the same number field* (`arXiv:2402.06182v1`, lines 75--167, together with
multiplicative closure from lines 700--711):
- `mul_mem_pisotFieldSet` and `pow_mem_pisotFieldSet`: multiplicative and positive-power closure
  of `pisotFieldSet K` ($\wp_K$).
- `exists_rho_dense_pisotFieldSet`, `exists_pisotFieldSet_nonempty`, `pisotFieldSet_unbounded`,
  and `pisotFieldSet_infinite`: the Fan--Schmeling relative density of $\wp_K$ in $[1, \infty)$
  via Minkowski's convex body theorem and lattice rounding (`ZSpan.floor` / `ZSpan.fract`).
- `nonuniform_discreteness_poly_pisot`, `nonuniform_discreteness_Ioo_pisot`,
  `not_uniformly_discrete_pisot_of_degree`, and `not_exists_uniformly_discrete_pisot_of_degree`:
  non-uniform discreteness of degree-`d` Pisot numbers (`d ≥ 2`) via the family
  $X^d - n X^{d-1} - k$ ($k \in \{1, 2\}$, $n \ge 4$) on `main.tex:109-114`.
- `pisotSeq`: the canonical strictly increasing enumeration $\theta_0 < \theta_1 < \cdots$ of
  $\wp_K$ (0-indexed so `pisotSeq K 0` corresponds to $\theta_1$).
- `consecDiffSet`: the finite set $\mathcal{F}_K$ of consecutive differences
  $\theta_{n+1} - \theta_n$, together with the sharp density-parameter characterization
  `pisotFieldSet_rhoDense_iff`, the uniform discreteness bound `sInf_consecDiffSet_le_diff`,
  the telescoping representation `pisotSeq_sub_eq_sum`, and the $\mathbb{Q}$ evaluations
  `consecDiffSet_rat` and `pisotFieldSet_rat_sub_self` (`main.tex:164-165`).
- `erratum_main_tex_L119_counterexample`: standard-axiom refutation of the literal swapped-index
  expression on `main.tex:119`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2402.06182».mul_mem_pisotFieldSet`,
  `Papers.«arxiv-2402.06182».pow_mem_pisotFieldSet`,
  `Papers.«arxiv-2402.06182».exists_rho_dense_pisotFieldSet`,
  `Papers.«arxiv-2402.06182».nonuniform_discreteness_poly_pisot`,
  `Papers.«arxiv-2402.06182».nonuniform_discreteness_Ioo_pisot`,
  `Papers.«arxiv-2402.06182».not_uniformly_discrete_pisot_of_degree`,
  `Papers.«arxiv-2402.06182».not_exists_uniformly_discrete_pisot_of_degree`,
  `Papers.«arxiv-2402.06182».pisotSeq`, `Papers.«arxiv-2402.06182».consecDiffSet`,
  `Papers.«arxiv-2402.06182».IsRhoDense`,
  `Papers.«arxiv-2402.06182».pisotFieldSet_rhoDense_iff`,
  `Papers.«arxiv-2402.06182».sInf_consecDiffSet_le_diff`,
  `Papers.«arxiv-2402.06182».pisotSeq_sub_eq_sum`,
  `Papers.«arxiv-2402.06182».pisotFieldSet_rat_sub_self`,
  `Papers.«arxiv-2402.06182».erratum_main_tex_L119_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 1, lines 75--167,
  including non-uniform discreteness on lines 109--114 and $\wp_{\mathbb{Q}} - \wp_{\mathbb{Q}} =
  \mathbb{Z}$ on line 164, and Section 4, lines 700--711).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped ENNReal NNReal

@[expose] public section

section ExposedDefs

/-- The canonical strictly increasing enumeration `pisotSeq K 0 < pisotSeq K 1 < ...` of
`pisotFieldSet K` (0-indexed, so `pisotSeq K 0` corresponds to `θ₁` in `main.tex`). -/
noncomputable def pisotSeq (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] : ℕ → ℝ :=
  Nat.rec (sInf (pisotFieldSet K)) fun _ prev ↦ sInf {θ ∈ pisotFieldSet K | prev < θ}

/-- Definitional unfolding of `pisotSeq`. -/
lemma pisotSeq_def (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    pisotSeq K =
      Nat.rec (sInf (pisotFieldSet K)) fun _ prev ↦ sInf {θ ∈ pisotFieldSet K | prev < θ} :=
  rfl

/-- Base value `pisotSeq K 0 = sInf (pisotFieldSet K)`. -/
lemma pisotSeq_zero (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    pisotSeq K 0 = sInf (pisotFieldSet K) := rfl

/-- Step recurrence `pisotSeq K (n + 1) = sInf {θ ∈ pisotFieldSet K | pisotSeq K n < θ}`. -/
lemma pisotSeq_succ (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] (n : ℕ) :
    pisotSeq K (n + 1) = sInf {θ ∈ pisotFieldSet K | pisotSeq K n < θ} := rfl

/-- `consecDiffSet K` ($\mathcal{F}_K$) is the set of consecutive differences
`pisotSeq K (n + 1) - pisotSeq K n` between adjacent elements of `pisotFieldSet K`. -/
def consecDiffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = pisotSeq K (n + 1) - pisotSeq K n}

/-- Definitional unfolding of `consecDiffSet`. -/
lemma consecDiffSet_def (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    consecDiffSet K = {x : ℝ | ∃ n : ℕ, x = pisotSeq K (n + 1) - pisotSeq K n} := rfl

/-- Membership characterization for `consecDiffSet K`. -/
@[simp] theorem mem_consecDiffSet_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {x : ℝ} :
    x ∈ consecDiffSet K ↔ ∃ n : ℕ, x = pisotSeq K (n + 1) - pisotSeq K n := Iff.rfl

/-- `IsRhoDense K ρ` asserts that `pisotFieldSet K` is `ρ`-dense in `[1, ∞)`, meaning `0 < ρ`
and every half-open interval `(ε, ε + ρ]` with `ε ≥ 1` intersects `pisotFieldSet K`. -/
def IsRhoDense (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ ε : ℝ, 1 ≤ ε → (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty

/-- Definitional unfolding of `IsRhoDense`. -/
lemma isRhoDense_def (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] (ρ : ℝ) :
    IsRhoDense K ρ ↔
      0 < ρ ∧ ∀ ε : ℝ, 1 ≤ ε → (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty := Iff.rfl

/-- Membership/predicate characterization of `IsRhoDense`. -/
@[simp] theorem isRhoDense_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {ρ : ℝ} :
    IsRhoDense K ρ ↔
      0 < ρ ∧ ∀ ε : ℝ, 1 ≤ ε → (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty := Iff.rfl

end ExposedDefs

end

public section

section MultiplicativeClosure

/-- `pisotFieldSet K` is closed under multiplication (`main.tex:700-711`). -/
theorem mul_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ pisotFieldSet K) (h₂ : θ₂ ∈ pisotFieldSet K) :
    θ₁ * θ₂ ∈ pisotFieldSet K := by
  obtain ⟨_, a₁, rfl, _⟩ := id h₁
  obtain ⟨_, a₂, rfl, _⟩ := id h₂
  have h₁' := (algebraMap_mem_pisotFieldSet_iff a₁).mp h₁
  have h₂' := (algebraMap_mem_pisotFieldSet_iff a₂).mp h₂
  let o₁ : 𝓞 K := ⟨a₁, h₁'.1⟩
  let o₂ : 𝓞 K := ⟨a₂, h₂'.1⟩
  have hcoe : ((o₁ * o₂ : 𝓞 K) : K) = a₁ * a₂ := rfl
  have hgt : 1 < algebraMap K ℝ ((o₁ * o₂ : 𝓞 K) : K) := by
    rw [hcoe, map_mul]
    nlinarith [h₁'.2.1, h₂'.2.1]
  have holt : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ ((o₁ * o₂ : 𝓞 K) : K)‖ < 1 := by
    intro σ hσne
    rw [hcoe, map_mul, norm_mul]
    calc ‖σ a₁‖ * ‖σ a₂‖
        ≤ 1 * ‖σ a₂‖ := mul_le_mul_of_nonneg_right (h₁'.2.2 σ hσne).le (norm_nonneg _)
      _ < 1 := by simpa using h₂'.2.2 σ hσne
  have hmain := (primitive_of_pisot_embedding (o₁ * o₂) hgt holt).2
  rwa [hcoe, map_mul] at hmain

/-- `pisotFieldSet K` is closed under positive integer powers (`main.tex:709-711`). -/
theorem pow_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) (n : ℕ) (hn : 1 ≤ n) :
    θ ^ n ∈ pisotFieldSet K := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hθ
  | succ k _ ih =>
    rw [pow_succ]
    exact mul_mem_pisotFieldSet ih hθ

end MultiplicativeClosure

section RelativeDensity

private lemma isReal_identityEmbedding (K : Type*) [Field K] [Algebra K ℝ] :
    ComplexEmbedding.IsReal (identityEmbedding K) :=
  ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
    simp [identityEmbedding_apply]

private lemma embedding_of_isReal_identityPlace (K : Type*) [Field K] [Algebra K ℝ]
    (hw₀ : InfinitePlace.IsReal (InfinitePlace.mk (identityEmbedding K))) (x : K) :
    InfinitePlace.embedding_of_isReal hw₀ x = algebraMap K ℝ x := by
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply,
    InfinitePlace.embedding_mk_eq_of_isReal (isReal_identityEmbedding K),
    identityEmbedding_apply]

private lemma infinitePlace_mk_ne_of_ne {K : Type*} [Field K] [Algebra K ℝ]
    {σ : K →+* ℂ} (hσ : σ ≠ identityEmbedding K) :
    InfinitePlace.mk σ ≠ InfinitePlace.mk (identityEmbedding K) := by
  intro h
  rw [InfinitePlace.mk_eq_iff] at h
  rcases h with rfl | hconj
  · exact hσ rfl
  · apply hσ
    calc σ = ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) := by simp
      _ = ComplexEmbedding.conjugate (identityEmbedding K) := by rw [hconj]
      _ = identityEmbedding K := ComplexEmbedding.isReal_iff.mp (isReal_identityEmbedding K)

private lemma one_lt_real_of_ne_zero_of_lt_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) {η : 𝓞 K} (hη : η ≠ 0)
    (hlt : ∀ w : InfinitePlace K,
      w ≠ InfinitePlace.mk (identityEmbedding K) → w (η : K) < 1) :
    1 < |algebraMap K ℝ (η : K)| := by
  classical
  let w₀ : InfinitePlace K := InfinitePlace.mk (identityEmbedding K)
  have hw₀_real : InfinitePlace.IsReal w₀ :=
    InfinitePlace.isReal_mk_iff.mpr (isReal_identityEmbedding K)
  have hmult₀ : InfinitePlace.mult w₀ = 1 := hw₀_real.mult_eq_one
  have herase_ne : (Finset.univ.erase w₀).Nonempty := by
    by_contra! hempty
    have hsum := InfinitePlace.sum_mult_eq (K := K)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀), hempty, Finset.sum_empty,
      add_zero, hmult₀] at hsum
    omega
  obtain ⟨w₁, hw₁⟩ := herase_ne
  have hprod_lt : ∏ w ∈ Finset.univ.erase w₀, w (η : K) ^ InfinitePlace.mult w < 1 := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase w₀) _ hw₁]
    have hw₁_lt : w₁ (η : K) ^ InfinitePlace.mult w₁ < 1 :=
      pow_lt_one₀ (apply_nonneg _ _) (hlt w₁ (Finset.ne_of_mem_erase hw₁))
        InfinitePlace.mult_ne_zero
    have hrest_le :
        ∏ w ∈ (Finset.univ.erase w₀).erase w₁, w (η : K) ^ InfinitePlace.mult w ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _) fun w hw ↦ ?_
      have hw_ne : w ≠ w₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      exact pow_le_one₀ (apply_nonneg _ _) (hlt w hw_ne).le
    have hw₁_nn : 0 ≤ w₁ (η : K) ^ InfinitePlace.mult w₁ := pow_nonneg (apply_nonneg _ _) _
    have hrest_nn :
        0 ≤ ∏ w ∈ (Finset.univ.erase w₀).erase w₁, w (η : K) ^ InfinitePlace.mult w :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _
    nlinarith
  have hprod_nn : 0 ≤ ∏ w ∈ Finset.univ.erase w₀, w (η : K) ^ InfinitePlace.mult w :=
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _
  have hnorm_ge : (1 : ℝ) ≤ |Algebra.norm ℚ (η : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hη)
  have hprod := InfinitePlace.prod_eq_abs_norm (η : K)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), hmult₀, pow_one] at hprod
  have hw₀_eq : w₀ (η : K) = |algebraMap K ℝ (η : K)| := by
    simp [w₀, InfinitePlace.apply, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [hw₀_eq] at hprod
  by_contra! hle
  nlinarith

private lemma exists_pisot_lt_half_of_two_le (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ η : 𝓞 K, 1 < algebraMap K ℝ (η : K) ∧
      ∀ w : InfinitePlace K,
        w ≠ InfinitePlace.mk (identityEmbedding K) → w (η : K) < 1 / 2 := by
  classical
  let w₀ : InfinitePlace K := InfinitePlace.mk (identityEmbedding K)
  have hw₀_real : InfinitePlace.IsReal w₀ :=
    InfinitePlace.isReal_mk_iff.mpr (isReal_identityEmbedding K)
  let c : ℝ≥0 :=
    mixedEmbedding.convexBodyLTFactor K *
      ∏ w ∈ Finset.univ.erase w₀, (1 / 2 : ℝ≥0) ^ InfinitePlace.mult w
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (mixedEmbedding.convexBodyLTFactor_ne_zero K) ?_
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)
  let M₀ : ℝ≥0 := (mixedEmbedding.minkowskiBound K ↑1).toNNReal
  have hM₀ : (M₀ : ℝ≥0∞) = mixedEmbedding.minkowskiBound K ↑1 :=
    ENNReal.coe_toNNReal (mixedEmbedding.minkowskiBound_lt_top K ↑1).ne
  let B : ℝ≥0 := (M₀ + 1) / c
  let f : InfinitePlace K → ℝ≥0 := fun w ↦ if w = w₀ then B else 1 / 2
  have hvol :
      mixedEmbedding.minkowskiBound K ↑1 <
        MeasureTheory.volume (mixedEmbedding.convexBodyLT K f) := by
    rw [mixedEmbedding.convexBodyLT_volume,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hf₀ : f w₀ = B := by simp [f]
    have hprod_f :
        ∏ w ∈ Finset.univ.erase w₀, (f w) ^ InfinitePlace.mult w =
          ∏ w ∈ Finset.univ.erase w₀, (1 / 2 : ℝ≥0) ^ InfinitePlace.mult w :=
      Finset.prod_congr rfl fun w hw ↦ by
        simp [f, Finset.ne_of_mem_erase hw]
    rw [hf₀, hw₀_real.mult_eq_one, pow_one, hprod_f, ← ENNReal.coe_mul]
    have hmul_eq :
        mixedEmbedding.convexBodyLTFactor K *
            (B * ∏ w ∈ Finset.univ.erase w₀, (1 / 2 : ℝ≥0) ^ InfinitePlace.mult w) =
          M₀ + 1 := by
      calc mixedEmbedding.convexBodyLTFactor K *
              (B * ∏ w ∈ Finset.univ.erase w₀, (1 / 2 : ℝ≥0) ^ InfinitePlace.mult w)
          = c * B := by dsimp only [c]; ring
        _ = M₀ + 1 := mul_div_cancel₀ _ hc_ne
    rw [hmul_eq, ← hM₀, ENNReal.coe_lt_coe]
    exact lt_add_one M₀
  obtain ⟨η, hη_ne, hη_lt⟩ := mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have hlt_half : ∀ w : InfinitePlace K, w ≠ w₀ → w (η : K) < 1 / 2 := by
    intro w hw
    have h := hη_lt w
    have hfw : f w = 1 / 2 := ite_eq_right_iff.mpr fun h_eq ↦ absurd h_eq hw
    rw [hfw] at h
    norm_num at h
    exact h
  have h_abs : 1 < |algebraMap K ℝ (η : K)| :=
    one_lt_real_of_ne_zero_of_lt_one hd hη_ne fun w hw ↦ (hlt_half w hw).trans (by norm_num)
  rcases le_total 0 (algebraMap K ℝ (η : K)) with hnn | hnp
  · exact ⟨η, by rwa [abs_of_nonneg hnn] at h_abs, hlt_half⟩
  · have hneg : ((-η : 𝓞 K) : K) = -(η : K) := rfl
    refine ⟨-η, ?_, fun w hw ↦ ?_⟩
    · rw [hneg, map_neg]
      rwa [abs_of_nonpos hnp] at h_abs
    · rw [hneg, ← InfinitePlace.norm_embedding_eq, map_neg, norm_neg,
        InfinitePlace.norm_embedding_eq]
      exact hlt_half w hw

private lemma exists_rho_dense_of_finrank_eq_one (K : Type*) [Field K] [NumberField K]
    [Algebra K ℝ] (hd : Module.finrank ℚ K = 1) :
    ∃ ρ > 0, ∀ ε ≥ 1, (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty := by
  refine ⟨1, one_pos, fun ε hε ↦ ?_⟩
  let n : ℕ := ⌊ε⌋₊ + 1
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ ⌊ε⌋₊ := (Nat.one_le_floor_iff ε).mpr hε
    omega
  have hn_mem : (n : ℝ) ∈ pisotFieldSet K := by
    rw [mem_pisotFieldSet_iff_natDegree]
    refine ⟨TauCeti.isPisot_natCast_iff.mpr hn2, ⟨(n : K), map_natCast _ n⟩, ?_⟩
    have hmin : minpoly ℚ (n : ℝ) = X - C (n : ℚ) := by
      refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (n : ℚ)) ?_
        (monic_X_sub_C (n : ℚ))).symm
      simp
    rw [hmin, natDegree_X_sub_C, hd]
  have hlt : ε < (n : ℝ) := by
    push_cast [n]
    exact Nat.lt_floor_add_one ε
  have hle : (n : ℝ) ≤ ε + 1 := by
    push_cast [n]
    linarith [Nat.floor_le (zero_le_one.trans hε)]
  exact ⟨(n : ℝ), hn_mem, hlt, hle⟩

private lemma exists_rho_dense_of_two_le (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ ρ > 0, ∀ ε ≥ 1, (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty := by
  classical
  let w₀ : InfinitePlace K := InfinitePlace.mk (identityEmbedding K)
  have hw₀_real : InfinitePlace.IsReal w₀ :=
    InfinitePlace.isReal_mk_iff.mpr (isReal_identityEmbedding K)
  obtain ⟨η, hη_gt, hη_lt⟩ := exists_pisot_lt_half_of_two_le K hd
  let b := mixedEmbedding.latticeBasis K
  let M : ℝ := ∑ i, ‖b i‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℕ := k₀ + 1
  have hk_lt : (1 / 2 : ℝ) ^ k * M < 1 := by
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k₀)
    have hlt' : (1 / 2 : ℝ) ^ k < M⁻¹ := hpow.trans_lt hk₀
    calc (1 / 2 : ℝ) ^ k * M < M⁻¹ * M := mul_lt_mul_of_pos_right hlt' hM_pos
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  let ηk : 𝓞 K := η ^ k
  let H : ℝ := algebraMap K ℝ (ηk : K)
  have hH_gt : 1 < H := by
    have hpow_coe : algebraMap K ℝ (ηk : K) = (algebraMap K ℝ (η : K)) ^ k := by
      simp [ηk]
    rw [show H = (algebraMap K ℝ (η : K)) ^ k from hpow_coe]
    exact one_lt_pow₀ hη_gt (Nat.succ_ne_zero k₀)
  have hH_pos : 0 < H := zero_lt_one.trans hH_gt
  have hηk_lt : ∀ w : InfinitePlace K, w ≠ w₀ → w (ηk : K) < (1 / 2 : ℝ) ^ k := by
    intro w hw
    have hpow_w : w (ηk : K) = (w (η : K)) ^ k := by simp [ηk]
    rw [hpow_w]
    exact pow_lt_pow_left₀ (hη_lt w hw) (apply_nonneg _ _) (Nat.succ_ne_zero k₀)
  refine ⟨2 * M * H, by positivity, fun ε hε ↦ ?_⟩
  let t₀ : ℝ := ε + M * H
  let v : mixedEmbedding.mixedSpace K :=
    (fun w ↦ if w.1 = w₀ then t₀ / H else 0, fun _ ↦ 0)
  let z := ZSpan.floor b v
  have hz_mem : (z : mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.integerLattice K :=
    (mixedEmbedding.mem_span_latticeBasis K).mp z.2
  obtain ⟨x, hx⟩ := hz_mem
  have hx_eq : mixedEmbedding K (x : K) = (ZSpan.floor b v : mixedEmbedding.mixedSpace K) := hx
  have hfract_lt : ‖v - mixedEmbedding K (x : K)‖ < M := by
    have hle := ZSpan.norm_fract_le b v
    rw [ZSpan.fract_apply, ← hx_eq] at hle
    exact hle.trans_lt (lt_add_one _)
  have hnorm_at_lt :
      ∀ w : InfinitePlace K, mixedEmbedding.normAtPlace w (v - mixedEmbedding K (x : K)) < M := by
    intro w
    have hle : mixedEmbedding.normAtPlace w (v - mixedEmbedding K (x : K)) ≤
        ‖v - mixedEmbedding K (x : K)‖ := by
      rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun w' ↦ mixedEmbedding.normAtPlace w' _) (Finset.mem_univ w)
    exact hle.trans_lt hfract_lt
  have hw₀_diff : |t₀ / H - algebraMap K ℝ (x : K)| < M := by
    have h0 := hnorm_at_lt w₀
    rw [mixedEmbedding.normAtPlace_apply_of_isReal hw₀_real] at h0
    have hv0 : v.1 ⟨w₀, hw₀_real⟩ = t₀ / H := by simp [v]
    have hx0 : (mixedEmbedding K (x : K)).1 ⟨w₀, hw₀_real⟩ = algebraMap K ℝ (x : K) := by
      rw [mixedEmbedding.mixedEmbedding_apply_isReal,
        embedding_of_isReal_identityPlace K hw₀_real]
    simpa [Pi.sub_apply, hv0, hx0, Real.norm_eq_abs] using h0
  let θ : ℝ := algebraMap K ℝ ((ηk * x : 𝓞 K) : K)
  have hθ_eq : θ = H * algebraMap K ℝ (x : K) := by
    simp [θ, H]
  have hθ_abs : |t₀ - θ| < M * H := by
    rw [hθ_eq]
    calc |t₀ - H * algebraMap K ℝ (x : K)|
        = |H * (t₀ / H - algebraMap K ℝ (x : K))| := by
            congr 1; field_simp [hH_pos.ne']
      _ = H * |t₀ / H - algebraMap K ℝ (x : K)| := by rw [abs_mul, abs_of_pos hH_pos]
      _ < H * M := mul_lt_mul_of_pos_left hw₀_diff hH_pos
      _ = M * H := mul_comm _ _
  have hθ_Ioc : θ ∈ Set.Ioc ε (ε + 2 * M * H) := by
    obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp hθ_abs
    refine ⟨?_, ?_⟩
    · dsimp only [t₀] at hhi
      linarith
    · dsimp only [t₀] at hlo
      linarith
  have hθ_gt : 1 < θ := lt_of_le_of_lt hε hθ_Ioc.1
  have hw_other : ∀ w : InfinitePlace K, w ≠ w₀ → w (x : K) < M := by
    intro w hw
    have hv_zero : mixedEmbedding.normAtPlace w v = 0 := by
      by_cases hwr : InfinitePlace.IsReal w
      · rw [mixedEmbedding.normAtPlace_apply_of_isReal hwr]
        change ‖if w = w₀ then t₀ / H else 0‖ = 0
        simp [hw]
      · have hwc : InfinitePlace.IsComplex w := InfinitePlace.not_isReal_iff_isComplex.mp hwr
        rw [mixedEmbedding.normAtPlace_apply_of_isComplex hwc]
        simp [v]
    have hsplit : mixedEmbedding K (x : K) = v + -(v - mixedEmbedding K (x : K)) := by
      abel
    have hadd := mixedEmbedding.normAtPlace_add_le w v (-(v - mixedEmbedding K (x : K)))
    rw [← hsplit, hv_zero, zero_add, mixedEmbedding.normAtPlace_neg,
      mixedEmbedding.normAtPlace_apply] at hadd
    exact hadd.trans_lt (hnorm_at_lt w)
  have hσ_lt : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ ((ηk * x : 𝓞 K) : K)‖ < 1 := by
    intro σ hσ
    let w := InfinitePlace.mk σ
    have hw : w ≠ w₀ := infinitePlace_mk_ne_of_ne hσ
    have hmul : w ((ηk * x : 𝓞 K) : K) = w (ηk : K) * w (x : K) := by
      simp
    calc ‖σ ((ηk * x : 𝓞 K) : K)‖
        = w ((ηk * x : 𝓞 K) : K) := (InfinitePlace.apply σ _).symm
      _ = w (ηk : K) * w (x : K) := hmul
      _ ≤ (1 / 2 : ℝ) ^ k * M :=
          mul_le_mul (hηk_lt w hw).le (hw_other w hw).le (apply_nonneg _ _) (by positivity)
      _ < 1 := hk_lt
  have hθ_mem : θ ∈ pisotFieldSet K := (primitive_of_pisot_embedding (ηk * x) hθ_gt hσ_lt).2
  exact ⟨θ, hθ_mem, hθ_Ioc⟩

/-- Fan--Schmeling relative density (`main.tex:91-96`): `pisotFieldSet K` is `ρ`-dense in
`[1, ∞)` for some `ρ > 0`. -/
theorem exists_rho_dense_pisotFieldSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    ∃ ρ > 0, ∀ ε ≥ 1, (pisotFieldSet K ∩ Set.Ioc ε (ε + ρ)).Nonempty := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.eq_or_lt_of_le hpos with h1 | h2
  · exact exists_rho_dense_of_finrank_eq_one K h1.symm
  · exact exists_rho_dense_of_two_le K h2

/-- For every real number field `K`, `pisotFieldSet K` is nonempty. -/
theorem exists_pisotFieldSet_nonempty (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (pisotFieldSet K).Nonempty := by
  obtain ⟨ρ, _, hρ⟩ := exists_rho_dense_pisotFieldSet K
  obtain ⟨θ, hθ, -⟩ := hρ 1 le_rfl
  exact ⟨θ, hθ⟩

/-- `pisotFieldSet K` is unbounded above in `ℝ`. -/
theorem pisotFieldSet_unbounded (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] (B : ℝ) :
    ∃ θ ∈ pisotFieldSet K, B < θ := by
  obtain ⟨ρ, _, hρ⟩ := exists_rho_dense_pisotFieldSet K
  obtain ⟨θ, hθ, hIoc⟩ := hρ (max B 1) (le_max_right B 1)
  exact ⟨θ, hθ, lt_of_le_of_lt (le_max_left B 1) hIoc.1⟩

/-- `pisotFieldSet K` is an infinite subset of `[1, ∞)`. -/
theorem pisotFieldSet_infinite (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (pisotFieldSet K).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨θ, hθ, hlt⟩ := pisotFieldSet_unbounded K B
  exact absurd (hB hθ) hlt.not_ge

end RelativeDensity

section CanonicalEnumeration

private lemma exists_least_pisotFieldSet_gt (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    (b : ℝ) :
    ∃ m ∈ pisotFieldSet K, b < m ∧ ∀ θ ∈ pisotFieldSet K, b < θ → m ≤ θ := by
  classical
  obtain ⟨θ₀, hθ₀, hbθ₀⟩ := pisotFieldSet_unbounded K b
  let F : Finset ℝ := (finite_pisotFieldSet_Iic (K := K) θ₀).toFinset.filter (fun θ ↦ b < θ)
  have hθ₀F : θ₀ ∈ F := by
    simp [F, hθ₀, hbθ₀]
  have hFne : F.Nonempty := ⟨θ₀, hθ₀F⟩
  let m : ℝ := F.min' hFne
  have hmF : m ∈ F := Finset.min'_mem F hFne
  simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Set.mem_Iic] at hmF
  refine ⟨m, hmF.1.1, hmF.2, fun θ hθ hbt ↦ ?_⟩
  rcases le_or_gt θ θ₀ with hle | hgt
  · exact Finset.min'_le F θ (by simp [F, hθ, hle, hbt])
  · exact hmF.1.2.trans hgt.le

private lemma sInf_pisotFieldSet_spec (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    sInf (pisotFieldSet K) ∈ pisotFieldSet K ∧
      ∀ θ ∈ pisotFieldSet K, sInf (pisotFieldSet K) ≤ θ := by
  obtain ⟨m, hm, -, hmin⟩ := exists_least_pisotFieldSet_gt K 1
  have hmin' : ∀ θ ∈ pisotFieldSet K, m ≤ θ :=
    fun θ hθ ↦ hmin θ hθ (one_lt_of_mem_pisotFieldSet hθ)
  rw [IsLeast.csInf_eq ⟨hm, hmin'⟩]
  exact ⟨hm, hmin'⟩

private lemma sInf_pisotFieldSet_gt_spec (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    (b : ℝ) :
    sInf {θ ∈ pisotFieldSet K | b < θ} ∈ pisotFieldSet K ∧
      b < sInf {θ ∈ pisotFieldSet K | b < θ} ∧
      ∀ θ ∈ pisotFieldSet K, b < θ → sInf {θ ∈ pisotFieldSet K | b < θ} ≤ θ := by
  obtain ⟨m, hm, hm_gt, hm_min⟩ := exists_least_pisotFieldSet_gt K b
  have hsInf : sInf {θ ∈ pisotFieldSet K | b < θ} = m :=
    IsLeast.csInf_eq ⟨⟨hm, hm_gt⟩, fun x ⟨hx, hxl⟩ ↦ hm_min x hx hxl⟩
  rw [hsInf]
  exact ⟨hm, hm_gt, hm_min⟩

private lemma pisotSeq_mem_and_lt_succ (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    (n : ℕ) :
    pisotSeq K n ∈ pisotFieldSet K ∧ pisotSeq K n < pisotSeq K (n + 1) := by
  have hmem : ∀ k, pisotSeq K k ∈ pisotFieldSet K := fun k ↦ by
    cases k with
    | zero => rw [pisotSeq_zero]; exact (sInf_pisotFieldSet_spec K).1
    | succ m => rw [pisotSeq_succ]; exact (sInf_pisotFieldSet_gt_spec K (pisotSeq K m)).1
  refine ⟨hmem n, ?_⟩
  conv_rhs => rw [pisotSeq_succ]
  exact (sInf_pisotFieldSet_gt_spec K (pisotSeq K n)).2.1

/-- Every value `pisotSeq K n` belongs to `pisotFieldSet K`. -/
theorem pisotSeq_mem (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] (n : ℕ) :
    pisotSeq K n ∈ pisotFieldSet K :=
  (pisotSeq_mem_and_lt_succ K n).1

/-- The canonical enumeration `pisotSeq K` is strictly increasing. -/
theorem pisotSeq_strictMono (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    StrictMono (pisotSeq K) :=
  strictMono_nat_of_lt_succ fun n ↦ (pisotSeq_mem_and_lt_succ K n).2

/-- `pisotSeq K 0` is the least element of `pisotFieldSet K`. -/
theorem pisotSeq_le_of_mem {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) :
    pisotSeq K 0 ≤ θ := by
  rw [pisotSeq_zero]
  exact (sInf_pisotFieldSet_spec K).2 θ hθ

/-- Any element of `pisotFieldSet K` strictly larger than `pisotSeq K n` is at least
`pisotSeq K (n + 1)`. -/
theorem pisotSeq_succ_le_of_lt {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) (hlt : pisotSeq K n < θ) :
    pisotSeq K (n + 1) ≤ θ := by
  rw [pisotSeq_succ]
  exact (sInf_pisotFieldSet_gt_spec K (pisotSeq K n)).2.2 θ hθ hlt

/-- No element of `pisotFieldSet K` lies strictly between `pisotSeq K n` and
`pisotSeq K (n + 1)`. -/
theorem not_mem_pisotFieldSet_Ioo_pisotSeq {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (pisotSeq K n) (pisotSeq K (n + 1))) :
    θ ∉ pisotFieldSet K := by
  intro hmem
  exact (pisotSeq_succ_le_of_lt n hmem hθ.1).not_gt hθ.2

/-- Every element of `pisotFieldSet K` occurs in the sequence `pisotSeq K`. -/
theorem mem_pisotFieldSet_iff_exists_eq_pisotSeq {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔ ∃ n : ℕ, pisotSeq K n = θ := by
  classical
  constructor
  · intro hθ
    have hex : ∃ n : ℕ, θ ≤ pisotSeq K n := by
      by_contra! hlt
      have hsub : Set.range (pisotSeq K) ⊆ pisotFieldSet K ∩ Set.Iic θ := by
        rintro _ ⟨n, rfl⟩
        exact ⟨pisotSeq_mem K n, (hlt n).le⟩
      have hinf : (Set.range (pisotSeq K)).Infinite :=
        Set.infinite_range_of_injective (pisotSeq_strictMono K).injective
      exact hinf ((finite_pisotFieldSet_Iic θ).subset hsub)
    let n₀ : ℕ := Nat.find hex
    have hn₀ : θ ≤ pisotSeq K n₀ := Nat.find_spec hex
    rcases eq_or_ne n₀ 0 with h0 | hne
    · have h0' : θ ≤ pisotSeq K 0 := h0 ▸ hn₀
      exact ⟨0, le_antisymm (pisotSeq_le_of_mem hθ) h0'⟩
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hm_lt : pisotSeq K m < θ := by
        have hnot := Nat.find_min hex (show m < n₀ by omega)
        exact lt_of_not_ge hnot
      have hm1_le : pisotSeq K (m + 1) ≤ θ := pisotSeq_succ_le_of_lt m hθ hm_lt
      rw [hm_eq] at hn₀
      exact ⟨m + 1, le_antisymm hm1_le hn₀⟩
  · rintro ⟨n, rfl⟩
    exact pisotSeq_mem K n

/-- The range of `pisotSeq K` equals `pisotFieldSet K`. -/
theorem range_pisotSeq (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    Set.range (pisotSeq K) = pisotFieldSet K := by
  ext θ
  exact mem_pisotFieldSet_iff_exists_eq_pisotSeq.symm

end CanonicalEnumeration

section ConsecutiveDifferences

/-- Decomposition of the difference set `pisotFieldSet K - pisotFieldSet K` into
`(-diffSet K) ∪ {0} ∪ diffSet K` (`main.tex:126`). -/
theorem pisotFieldSet_sub_pisotFieldSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    {x : ℝ | ∃ a ∈ pisotFieldSet K, ∃ b ∈ pisotFieldSet K, x = a - b} =
      (Neg.neg '' diffSet K) ∪ {0} ∪ diffSet K := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · left; left
      exact ⟨b - a, ⟨b, hb, a, ha, hlt, rfl⟩, by ring⟩
    · left; right
      simp
    · right
      exact ⟨a, ha, b, hb, hgt, rfl⟩
  · rintro ((⟨y, ⟨a, ha, b, hb, _, rfl⟩, rfl⟩ | hx0) | ⟨a, ha, b, hb, _, rfl⟩)
    · exact ⟨b, hb, a, ha, by ring⟩
    · rw [Set.mem_singleton_iff.mp hx0]
      exact ⟨pisotSeq K 0, pisotSeq_mem K 0, pisotSeq K 0, pisotSeq_mem K 0, by ring⟩
    · exact ⟨a, ha, b, hb, rfl⟩

/-- Inclusion (1) left part (`main.tex:128`): `consecDiffSet K ⊆ diffSet K`. -/
theorem consecDiffSet_subset_diffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    consecDiffSet K ⊆ diffSet K := by
  rintro x ⟨n, rfl⟩
  exact ⟨pisotSeq K (n + 1), pisotSeq_mem K (n + 1), pisotSeq K n, pisotSeq_mem K n,
    pisotSeq_strictMono K (Nat.lt_succ_self n), rfl⟩

/-- `consecDiffSet K` is nonempty. -/
theorem consecDiffSet_nonempty (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (consecDiffSet K).Nonempty :=
  ⟨pisotSeq K 1 - pisotSeq K 0, 0, rfl⟩

/-- Every consecutive difference `pisotSeq K (n + 1) - pisotSeq K n` is bounded above by any
`ρ`-density parameter `ρ` (`main.tex:136-138`). -/
theorem pisotSeq_succ_sub_le {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {ρ : ℝ} (hρ : IsRhoDense K ρ) (n : ℕ) :
    pisotSeq K (n + 1) - pisotSeq K n ≤ ρ := by
  have hge : 1 ≤ pisotSeq K n := (one_lt_of_mem_pisotFieldSet (pisotSeq_mem K n)).le
  obtain ⟨θ, hθ, hIoc⟩ := hρ.2 (pisotSeq K n) hge
  have hle : pisotSeq K (n + 1) ≤ θ := pisotSeq_succ_le_of_lt n hθ hIoc.1
  linarith [hIoc.2]

/-- Finiteness of the consecutive difference set `consecDiffSet K` (`main.tex:138-141`). -/
theorem consecDiffSet_finite (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (consecDiffSet K).Finite := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_rho_dense_pisotFieldSet K
  refine (finite_diffSet_Iic (K := K) ρ).subset fun x hx ↦ ?_
  have hx_diff : x ∈ diffSet K := consecDiffSet_subset_diffSet K hx
  obtain ⟨n, rfl⟩ := hx
  exact ⟨hx_diff, pisotSeq_succ_sub_le ⟨hρ_pos, hρ⟩ n⟩

/-- Exact characterization of `ρ`-density (`main.tex:147-151`): `IsRhoDense K ρ` holds iff
`max (pisotSeq K 0 - 1) (sSup (consecDiffSet K)) ≤ ρ`. -/
theorem pisotFieldSet_rhoDense_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {ρ : ℝ} :
    IsRhoDense K ρ ↔ max (pisotSeq K 0 - 1) (sSup (consecDiffSet K)) ≤ ρ := by
  classical
  constructor
  · intro hρ
    refine max_le ?_ ?_
    · obtain ⟨θ, hθ, hIoc⟩ := hρ.2 1 le_rfl
      linarith [pisotSeq_le_of_mem hθ, hIoc.2]
    · refine csSup_le (consecDiffSet_nonempty K) ?_
      rintro x ⟨n, rfl⟩
      exact pisotSeq_succ_sub_le hρ n
  · intro hmax
    have h0 : pisotSeq K 0 - 1 ≤ ρ := (le_max_left _ _).trans hmax
    have hsSup : sSup (consecDiffSet K) ≤ ρ := (le_max_right _ _).trans hmax
    have hpos : 0 < ρ := by
      linarith [one_lt_of_mem_pisotFieldSet (pisotSeq_mem K 0)]
    refine ⟨hpos, fun ε hε ↦ ?_⟩
    rcases lt_or_ge ε (pisotSeq K 0) with hlt0 | hge0
    · exact ⟨pisotSeq K 0, pisotSeq_mem K 0, hlt0, by linarith⟩
    · have hex : ∃ k : ℕ, ε < pisotSeq K k := by
        obtain ⟨θ, hθ, hlt⟩ := pisotFieldSet_unbounded K ε
        obtain ⟨k, rfl⟩ := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp hθ
        exact ⟨k, hlt⟩
      let k₀ : ℕ := Nat.find hex
      have hk₀ : ε < pisotSeq K k₀ := Nat.find_spec hex
      have hk₀_ne : k₀ ≠ 0 := by
        intro hzero
        rw [hzero] at hk₀
        linarith
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
      have hn_le : pisotSeq K n ≤ ε := by
        have hnot := Nat.find_min hex (show n < k₀ by omega)
        exact not_lt.mp hnot
      have hdiff_le : pisotSeq K (n + 1) - pisotSeq K n ≤ ρ := by
        have hle_sup := le_csSup (consecDiffSet_finite K).bddAbove
          (mem_consecDiffSet_iff.mpr ⟨n, rfl⟩)
        exact hle_sup.trans hsSup
      rw [hn] at hk₀
      exact ⟨pisotSeq K (n + 1), pisotSeq_mem K (n + 1), hk₀, by linarith⟩

/-- The infimum of all `ρ`-density parameters of `pisotFieldSet K` equals
`max (pisotSeq K 0 - 1) (sSup (consecDiffSet K))` (`main.tex:149-151`). -/
theorem sInf_isRhoDense (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    sInf {ρ : ℝ | IsRhoDense K ρ} = max (pisotSeq K 0 - 1) (sSup (consecDiffSet K)) := by
  have heq : {ρ : ℝ | IsRhoDense K ρ} =
      Set.Ici (max (pisotSeq K 0 - 1) (sSup (consecDiffSet K))) := by
    ext ρ
    exact pisotFieldSet_rhoDense_iff
  rw [heq, csInf_Ici]

/-- The minimum consecutive distance `sInf (consecDiffSet K)` belongs to `consecDiffSet K`
and is strictly positive. -/
theorem sInf_consecDiffSet_mem (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    sInf (consecDiffSet K) ∈ consecDiffSet K :=
  (consecDiffSet_finite K).isClosed.csInf_mem (consecDiffSet_nonempty K)
    (consecDiffSet_finite K).bddBelow

/-- `sInf (consecDiffSet K)` is strictly positive. -/
theorem sInf_consecDiffSet_pos (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    0 < sInf (consecDiffSet K) :=
  pos_of_mem_diffSet (consecDiffSet_subset_diffSet K (sInf_consecDiffSet_mem K))

/-- Uniform discreteness bound (`main.tex:151-152`): the distance between any two distinct
elements of `pisotFieldSet K` is at least `sInf (consecDiffSet K)`. -/
theorem sInf_consecDiffSet_le_diff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ pisotFieldSet K) (h₂ : θ₂ ∈ pisotFieldSet K) (hlt : θ₂ < θ₁) :
    sInf (consecDiffSet K) ≤ θ₁ - θ₂ := by
  obtain ⟨n, rfl⟩ := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp h₁
  obtain ⟨m, rfl⟩ := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp h₂
  have hmn : m < n := (pisotSeq_strictMono K).lt_iff_lt.mp hlt
  have hm1_le : pisotSeq K (m + 1) ≤ pisotSeq K n :=
    (pisotSeq_strictMono K).monotone (Nat.succ_le_of_lt hmn)
  have hd_le : sInf (consecDiffSet K) ≤ pisotSeq K (m + 1) - pisotSeq K m :=
    csInf_le (consecDiffSet_finite K).bddBelow (mem_consecDiffSet_iff.mpr ⟨m, rfl⟩)
  linarith

/-- Telescoping representation (2) (`main.tex:154-158`): for `m < n`, `pisotSeq K n -
pisotSeq K m` is a nonnegative integer linear combination (with at least one positive
coefficient) of elements of `consecDiffSet K`. -/
theorem pisotSeq_sub_eq_sum (K : Type*) [Field K] [NumberField K] [Algebra K ℝ]
    {m n : ℕ} (hmn : m < n) :
    ∃ l : ℝ → ℕ, (∃ d ∈ (consecDiffSet_finite K).toFinset, 0 < l d) ∧
      pisotSeq K n - pisotSeq K m =
        ∑ d ∈ (consecDiffSet_finite K).toFinset, (l d : ℝ) * d := by
  classical
  let S := (consecDiffSet_finite K).toFinset
  have hle : m + 1 ≤ n := hmn
  clear hmn
  induction n, hle using Nat.le_induction with
  | base =>
    let δ := pisotSeq K (m + 1) - pisotSeq K m
    have hδS : δ ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨m, rfl⟩
    refine ⟨fun d ↦ if d = δ then 1 else 0, ⟨δ, hδS, by simp⟩, ?_⟩
    have hterm : ∀ d ∈ S, ((if d = δ then 1 else 0 : ℕ) : ℝ) * d = if d = δ then d else 0 :=
      fun d _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    simp [hδS, δ]
  | succ k _ ih =>
    rcases ih with ⟨l, ⟨d₀, hd₀S, hd₀_pos⟩, hsum_k⟩
    let δ := pisotSeq K (k + 1) - pisotSeq K k
    have hδS : δ ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨k, rfl⟩
    let l' : ℝ → ℕ := fun d ↦ if d = δ then l d + 1 else l d
    have hterm : ∀ d ∈ S, (l' d : ℝ) * d = (l d : ℝ) * d + (if d = δ then d else 0) :=
      fun d _ ↦ by dsimp only [l']; split_ifs with h <;> simp [h]; ring
    have hsum_k1 : ∑ d ∈ S, (l' d : ℝ) * d = (∑ d ∈ S, (l d : ℝ) * d) + δ := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp [hδS]
    refine ⟨l', ⟨d₀, hd₀S, by dsimp only [l']; split_ifs <;> omega⟩, ?_⟩
    rw [hsum_k1, ← hsum_k]
    dsimp only [δ]
    ring

/-- Every element of `diffSet K` is a nonnegative integer linear combination (with at least
one positive coefficient) of elements of `consecDiffSet K` (`main.tex:153-161`). -/
theorem exists_nat_comb_of_mem_diffSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {x : ℝ} (hx : x ∈ diffSet K) :
    ∃ l : ℝ → ℕ, (∃ d ∈ (consecDiffSet_finite K).toFinset, 0 < l d) ∧
      x = ∑ d ∈ (consecDiffSet_finite K).toFinset, (l d : ℝ) * d := by
  rcases hx with ⟨θ₁, h₁, θ₂, h₂, hlt, rfl⟩
  obtain ⟨n, rfl⟩ := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp h₁
  obtain ⟨m, rfl⟩ := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp h₂
  exact pisotSeq_sub_eq_sum K ((pisotSeq_strictMono K).lt_iff_lt.mp hlt)

end ConsecutiveDifferences

section RationalFieldCase

/-- Explicit enumeration for `K = ℚ`: `pisotSeq ℚ n = (n + 2 : ℝ)`. -/
theorem pisotSeq_rat (n : ℕ) : pisotSeq ℚ n = ((n + 2 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have h2 : (2 : ℝ) ∈ pisotFieldSet ℚ := by rw [pisotFieldSet_rat]; exact ⟨2, le_rfl, rfl⟩
    have hmin : ∀ θ ∈ pisotFieldSet ℚ, (2 : ℝ) ≤ θ := by
      rintro θ hθ; rw [pisotFieldSet_rat] at hθ; rcases hθ with ⟨m, hm, rfl⟩; exact_mod_cast hm
    rw [pisotSeq_zero, IsLeast.csInf_eq ⟨h2, hmin⟩]
    norm_num
  | succ k ih =>
    have hk3 : ((k + 3 : ℕ) : ℝ) ∈ {θ ∈ pisotFieldSet ℚ | pisotSeq ℚ k < θ} := by
      refine ⟨?_, ?_⟩
      · rw [pisotFieldSet_rat]; exact ⟨k + 3, by omega, rfl⟩
      · rw [ih]; exact_mod_cast (by omega : k + 2 < k + 3)
    have hmin : ∀ θ ∈ {θ ∈ pisotFieldSet ℚ | pisotSeq ℚ k < θ}, ((k + 3 : ℕ) : ℝ) ≤ θ := by
      rintro θ ⟨hθ, hlt⟩
      rw [pisotFieldSet_rat] at hθ
      rcases hθ with ⟨m, -, rfl⟩
      rw [ih] at hlt
      have hkm : k + 2 < m := by exact_mod_cast hlt
      exact_mod_cast (by omega : k + 3 ≤ m)
    rw [pisotSeq_succ, IsLeast.csInf_eq ⟨hk3, hmin⟩]

/-- For `K = ℚ`, `consecDiffSet ℚ = {1}` (`main.tex:165`). -/
theorem consecDiffSet_rat : consecDiffSet ℚ = {1} := by
  ext x
  rw [mem_consecDiffSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [pisotSeq_rat (n + 1), pisotSeq_rat n]
    push_cast
    ring
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [pisotSeq_rat 1, pisotSeq_rat 0]
    norm_num

/-- For `K = ℚ`, `pisotFieldSet ℚ - pisotFieldSet ℚ = ℤ` (`main.tex:164`). -/
theorem pisotFieldSet_rat_sub_self :
    {x : ℝ | ∃ a ∈ pisotFieldSet ℚ, ∃ b ∈ pisotFieldSet ℚ, x = a - b} =
      Set.range ((↑) : ℤ → ℝ) := by
  rw [pisotFieldSet_sub_pisotFieldSet ℚ, diffSet_rat]
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_range]
  constructor
  · rintro ((⟨_, ⟨n, _, rfl⟩, rfl⟩ | rfl) | ⟨n, _, rfl⟩)
    · exact ⟨-(n : ℤ), by push_cast; ring⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨(n : ℤ), by norm_num⟩
  · rintro ⟨m, rfl⟩
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · left; left
      refine ⟨((-m).toNat : ℝ), ⟨(-m).toNat, by omega, rfl⟩, ?_⟩
      have hmn : 0 ≤ -m := by omega
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hmn]
      push_cast
      ring
    · left; right; norm_num
    · right
      refine ⟨m.toNat, by omega, ?_⟩
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hgt.le]

end RationalFieldCase

section NonUniformDiscreteness

private lemma two_mul_lt_three_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [pow_succ]
    omega

private lemma nonuniformPisotPoly_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {d k n : ℕ} (hd : 2 ≤ d) :
    (X ^ d - C (n : R) * X ^ (d - 1) - C (k : R)).Monic ∧
      (X ^ d - C (n : R) * X ^ (d - 1) - C (k : R)).natDegree = d := by
  have hdeg1 : (C (n : R) * X ^ (d - 1)).natDegree < (X ^ d : R[X]).natDegree := by
    calc (C (n : R) * X ^ (d - 1)).natDegree
        ≤ (C (n : R)).natDegree + (X ^ (d - 1) : R[X]).natDegree := natDegree_mul_le
      _ ≤ 0 + (d - 1) := by simp
      _ < d := by omega
      _ = (X ^ d : R[X]).natDegree := (natDegree_X_pow d).symm
  have hmon1 : (X ^ d - C (n : R) * X ^ (d - 1)).Monic :=
    (monic_X_pow d).sub_of_left (degree_lt_degree hdeg1)
  have hnat1 : (X ^ d - C (n : R) * X ^ (d - 1)).natDegree = d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hdeg1, natDegree_X_pow]
  have hdeg2 : (C (k : R)).natDegree < (X ^ d - C (n : R) * X ^ (d - 1)).natDegree := by
    rw [natDegree_C, hnat1]
    omega
  exact ⟨hmon1.sub_of_left (degree_lt_degree hdeg2),
    by rw [natDegree_sub_eq_left_of_natDegree_lt hdeg2, hnat1]⟩

private lemma nonuniformPisotPoly_coeff_zero {d k n : ℕ} (hd : 2 ≤ d) :
    (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)).coeff 0 = -(k : ℤ) := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d - 1 ≠ 0 := by omega
  simp [coeff_X_pow, hd0.symm, hd1.symm]

private lemma aeval_nonuniformPisotPoly {R : Type*} [CommRing R] {d k n : ℕ} (hd : 2 ≤ d)
    (x : R) :
    aeval x (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) =
      x ^ (d - 1) * (x - n) - k := by
  have hpow : x ^ d = x ^ (d - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
  simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
  simp only [eq_intCast, Int.cast_natCast]
  rw [hpow]
  ring

private lemma exists_root_nonuniformPisotPoly {d k n : ℕ} (hd : 2 ≤ d) (hk : k = 1 ∨ k = 2)
    (hn : 4 ≤ n) :
    ∃ θ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + (k : ℝ) / (n : ℝ)),
      aeval θ (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0 := by
  let P : ℤ[X] := X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)
  let a : ℝ := (n : ℝ)
  let b : ℝ := (n : ℝ) + (k : ℝ) / (n : ℝ)
  have hk_pos : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hab : a ≤ b := by
    dsimp only [a, b]
    linarith [div_pos hk_pos hn_pos]
  have ha_neg : aeval a P < 0 := by
    rw [aeval_nonuniformPisotPoly hd a]
    dsimp only [a]
    linarith
  have hb_pos : 0 < aeval b P := by
    rw [aeval_nonuniformPisotPoly hd b]
    have hb_ge1 : (1 : ℝ) ≤ b := by
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp only [b]
      linarith [div_pos hk_pos hn_pos]
    have hb_gt_n : (n : ℝ) < b := by
      dsimp only [b]
      linarith [div_pos hk_pos hn_pos]
    have hpow_ge : b ≤ b ^ (d - 1) := by
      simpa using pow_le_pow_right₀ hb_ge1 (by omega : 1 ≤ d - 1)
    have hpow_gt : (n : ℝ) < b ^ (d - 1) := hb_gt_n.trans_le hpow_ge
    have hsub_eq : b - (n : ℝ) = (k : ℝ) / (n : ℝ) := by dsimp only [b]; ring
    have hmul : (k : ℝ) < b ^ (d - 1) * (b - (n : ℝ)) := by
      rw [hsub_eq]
      calc (k : ℝ) = (n : ℝ) * ((k : ℝ) / (n : ℝ)) := (mul_div_cancel₀ _ hn_pos.ne').symm
        _ < b ^ (d - 1) * ((k : ℝ) / (n : ℝ)) :=
            mul_lt_mul_of_pos_right hpow_gt (div_pos hk_pos hn_pos)
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ aeval x P) (Set.Icc a b) :=
    P.continuousOn_aeval
  have h0 : (0 : ℝ) ∈ Set.Ioo (aeval a P) (aeval b P) := ⟨ha_neg, hb_pos⟩
  obtain ⟨θ, hθ_Ioo, hθ_eq⟩ := intermediate_value_Ioo hab hcont h0
  exact ⟨θ, hθ_Ioo, hθ_eq⟩

private lemma norm_ge_three_and_sub_le_of_root {d k n : ℕ} (hd : 2 ≤ d) (hk : k = 1 ∨ k = 2)
    (hn : 4 ≤ n) {z : ℂ} (hz : aeval z (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0)
    (hz1 : 1 ≤ ‖z‖) :
    3 ≤ ‖z‖ ∧ ‖z - (n : ℂ)‖ ≤ 2 / (3 : ℝ) ^ (d - 1) := by
  have hk_le : (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h_eq : z ^ (d - 1) * (z - (n : ℂ)) = (k : ℂ) := by
    have h0 := hz
    rw [aeval_nonuniformPisotPoly hd z] at h0
    exact sub_eq_zero.mp h0
  have hnorm_eq : ‖z‖ ^ (d - 1) * ‖z - (n : ℂ)‖ = (k : ℝ) := by
    have h1 := congrArg norm h_eq
    simpa [norm_mul, norm_pow] using h1
  have hnorm_le2 : ‖z‖ ^ (d - 1) * ‖z - (n : ℂ)‖ ≤ 2 := hnorm_eq.symm ▸ hk_le
  have htri : (n : ℝ) ≤ ‖z‖ + ‖z - (n : ℂ)‖ := by
    have h1 : ‖(n : ℂ)‖ ≤ ‖z‖ + ‖z - (n : ℂ)‖ := by
      calc ‖(n : ℂ)‖ = ‖z - (z - (n : ℂ))‖ := congrArg norm (by ring)
        _ ≤ ‖z‖ + ‖z - (n : ℂ)‖ := norm_sub_le _ _
    simpa using h1
  have hpow1 : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ hz1
  have hsub2 : ‖z - (n : ℂ)‖ ≤ 2 := by nlinarith [norm_nonneg (z - (n : ℂ))]
  have hz2 : 2 ≤ ‖z‖ := by linarith
  have hpow2 : (2 : ℝ) ≤ ‖z‖ ^ (d - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖z‖ ^ (d - 1) := pow_le_pow_left₀ (by norm_num) hz2 _
  have hsub1 : ‖z - (n : ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (z - (n : ℂ))]
  have hz3 : 3 ≤ ‖z‖ := by linarith
  have hpow3 : (3 : ℝ) ^ (d - 1) ≤ ‖z‖ ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) hz3 _
  have hsub_le : ‖z - (n : ℂ)‖ ≤ 2 / (3 : ℝ) ^ (d - 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (z - (n : ℂ))]
  exact ⟨hz3, hsub_le⟩

private lemma eq_of_root_one_le_norm_of_le {d k n : ℕ} (hd : 2 ≤ d) (hk : k = 1 ∨ k = 2)
    (hn : 4 ≤ n) {u v : ℂ}
    (hu : aeval u (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0)
    (hv : aeval v (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0)
    (hu1 : 1 ≤ ‖u‖) (hv1 : 1 ≤ ‖v‖) (hnorm : ‖v‖ ≤ ‖u‖) :
    u = v := by
  by_contra huv
  obtain ⟨hu3, _⟩ := norm_ge_three_and_sub_le_of_root hd hk hn hu hu1
  obtain ⟨_, hv_sub⟩ := norm_ge_three_and_sub_le_of_root hd hk hn hv hv1
  have hu_eq : (u - (n : ℂ)) * u ^ (d - 1) = (k : ℂ) := by
    have h0 := hu
    rw [aeval_nonuniformPisotPoly hd u] at h0
    calc (u - (n : ℂ)) * u ^ (d - 1) = u ^ (d - 1) * (u - (n : ℂ)) := mul_comm _ _
      _ = (k : ℂ) := sub_eq_zero.mp h0
  have hv_eq : (v - (n : ℂ)) * v ^ (d - 1) = (k : ℂ) := by
    have h0 := hv
    rw [aeval_nonuniformPisotPoly hd v] at h0
    calc (v - (n : ℂ)) * v ^ (d - 1) = v ^ (d - 1) * (v - (n : ℂ)) := mul_comm _ _
      _ = (k : ℂ) := sub_eq_zero.mp h0
  have hmul_eq : (u - v) * u ^ (d - 1) = (v - (n : ℂ)) * (v ^ (d - 1) - u ^ (d - 1)) := by
    calc (u - v) * u ^ (d - 1)
        = (u - (n : ℂ)) * u ^ (d - 1) - (v - (n : ℂ)) * u ^ (d - 1) := by ring
      _ = (v - (n : ℂ)) * v ^ (d - 1) - (v - (n : ℂ)) * u ^ (d - 1) := by
          rw [hu_eq, hv_eq]
      _ = (v - (n : ℂ)) * (v ^ (d - 1) - u ^ (d - 1)) := by ring
  let S : ℂ := ∑ i ∈ Finset.range (d - 1), v ^ i * u ^ (d - 1 - 1 - i)
  have hgeom : S * (v - u) = v ^ (d - 1) - u ^ (d - 1) := geom_sum₂_mul v u (d - 1)
  have hmul_eq' : (u - v) * u ^ (d - 1) = (u - v) * (-(v - (n : ℂ)) * S) := by
    rw [hmul_eq, ← hgeom]
    ring
  have hpow_eq : u ^ (d - 1) = -(v - (n : ℂ)) * S :=
    mul_left_cancel₀ (sub_ne_zero.mpr huv) hmul_eq'
  have hS_le : ‖S‖ ≤ ((d - 1 : ℕ) : ℝ) * ‖u‖ ^ (d - 2) := by
    calc ‖S‖
        ≤ ∑ i ∈ Finset.range (d - 1), ‖v ^ i * u ^ (d - 1 - 1 - i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d - 1), ‖v‖ ^ i * ‖u‖ ^ (d - 1 - 1 - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow, norm_pow]
      _ ≤ ∑ _i ∈ Finset.range (d - 1), ‖u‖ ^ (d - 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < d - 1 := Finset.mem_range.mp hi
          have hle_pow : ‖v‖ ^ i ≤ ‖u‖ ^ i := pow_le_pow_left₀ (norm_nonneg v) hnorm i
          calc ‖v‖ ^ i * ‖u‖ ^ (d - 1 - 1 - i)
              ≤ ‖u‖ ^ i * ‖u‖ ^ (d - 1 - 1 - i) :=
                mul_le_mul_of_nonneg_right hle_pow (pow_nonneg (norm_nonneg u) _)
            _ = ‖u‖ ^ (i + (d - 1 - 1 - i)) := (pow_add _ _ _).symm
            _ = ‖u‖ ^ (d - 2) := by
                congr 1
                omega
      _ = ((d - 1 : ℕ) : ℝ) * ‖u‖ ^ (d - 2) := by simp
  have hnorm_pow_le :
      ‖u‖ ^ (d - 1) ≤ (2 / (3 : ℝ) ^ (d - 1)) * (((d - 1 : ℕ) : ℝ) * ‖u‖ ^ (d - 2)) := by
    have hnorm_eq : ‖u‖ ^ (d - 1) = ‖v - (n : ℂ)‖ * ‖S‖ := by
      rw [← norm_pow, hpow_eq, norm_mul, norm_neg]
    rw [hnorm_eq]
    exact mul_le_mul hv_sub hS_le (norm_nonneg S) (by positivity)
  have hpow_split : ‖u‖ ^ (d - 1) = ‖u‖ * ‖u‖ ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hu_pow_pos : 0 < ‖u‖ ^ (d - 2) := pow_pos (by linarith) _
  have hu_le : ‖u‖ ≤ 2 * ((d - 1 : ℕ) : ℝ) / (3 : ℝ) ^ (d - 1) := by
    refine le_of_mul_le_mul_right ?_ hu_pow_pos
    calc ‖u‖ * ‖u‖ ^ (d - 2)
        = ‖u‖ ^ (d - 1) := hpow_split.symm
      _ ≤ (2 / (3 : ℝ) ^ (d - 1)) * (((d - 1 : ℕ) : ℝ) * ‖u‖ ^ (d - 2)) := hnorm_pow_le
      _ = (2 * ((d - 1 : ℕ) : ℝ) / (3 : ℝ) ^ (d - 1)) * ‖u‖ ^ (d - 2) := by ring
  have hlt_one : 2 * ((d - 1 : ℕ) : ℝ) / (3 : ℝ) ^ (d - 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast two_mul_lt_three_pow (by omega : 1 ≤ d - 1)
  linarith

private lemma eq_of_root_one_le_norm {d k n : ℕ} (hd : 2 ≤ d) (hk : k = 1 ∨ k = 2)
    (hn : 4 ≤ n) {z₁ z₂ : ℂ}
    (h₁ : aeval z₁ (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0)
    (h₂ : aeval z₂ (X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)) = 0)
    (hz₁ : 1 ≤ ‖z₁‖) (hz₂ : 1 ≤ ‖z₂‖) :
    z₁ = z₂ := by
  rcases le_total ‖z₂‖ ‖z₁‖ with hle | hle
  · exact eq_of_root_one_le_norm_of_le hd hk hn h₁ h₂ hz₁ hz₂ hle
  · exact (eq_of_root_one_le_norm_of_le hd hk hn h₂ h₁ hz₂ hz₁ hle).symm

private lemma norm_multiset_prod_le_one {m : Multiset ℂ} (hm : ∀ z ∈ m, ‖z‖ ≤ 1) :
    ‖m.prod‖ ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ ≤ 1 := hm a (Multiset.mem_cons_self a s)
    have hs : ‖s.prod‖ ≤ 1 := ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

private lemma norm_multiset_prod_lt_one {m : Multiset ℂ} (hm_ne : m ≠ 0)
    (hm : ∀ z ∈ m, ‖z‖ < 1) :
    ‖m.prod‖ < 1 := by
  rcases m.empty_or_exists_mem with rfl | ⟨a, ha_mem⟩
  · exact absurd rfl hm_ne
  · obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha_mem
    rw [Multiset.prod_cons, norm_mul]
    have ha : ‖a‖ < 1 := hm a (Multiset.mem_cons_self a s)
    have hs : ‖s.prod‖ ≤ 1 := norm_multiset_prod_le_one fun z hz ↦
      (hm z (Multiset.mem_cons_of_mem hz)).le
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

/-- For every `d ≥ 2`, `k ∈ {1, 2}`, and `n ≥ 4`, the polynomial `X ^ d - n * X ^ (d - 1) - k`
is the rational minimal polynomial of a Pisot number `θ ∈ (n, n + k / n)` (`main.tex:110-113`). -/
theorem nonuniform_discreteness_poly_pisot {d k n : ℕ} (hd : 2 ≤ d) (hk : k = 1 ∨ k = 2)
    (hn : 4 ≤ n) :
    ∃ θ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + (k : ℝ) / (n : ℝ)),
      TauCeti.IsPisot θ ∧ minpoly ℚ θ = X ^ d - C (n : ℚ) * X ^ (d - 1) - C (k : ℚ) := by
  let P : ℤ[X] := X ^ d - C (n : ℤ) * X ^ (d - 1) - C (k : ℤ)
  obtain ⟨θ, hθ_Ioo, hθ_root⟩ := exists_root_nonuniformPisotPoly hd hk hn
  have hP_monic : P.Monic := (nonuniformPisotPoly_monic_and_natDegree (R := ℤ) hd).1
  have hint : IsIntegral ℤ θ := ⟨P, hP_monic, by rwa [← aeval_def]⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_gt1 : 1 < θ := by linarith [hθ_Ioo.1]
  have hθC_root : aeval (θ : ℂ) P = 0 := by
    change aeval ((Algebra.ofId ℝ ℂ).restrictScalars ℤ θ) P = 0
    rw [aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) θ P, hθ_root, map_zero]
  have hθC_norm : 1 ≤ ‖(θ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hθ_gt1)]
    exact hθ_gt1.le
  have hP_roots : ∀ z : ℂ, aeval z P = 0 → z ≠ (θ : ℂ) → ‖z‖ < 1 := by
    intro z hz hne
    by_contra! hz1
    exact hne (eq_of_root_one_le_norm hd hk hn hz hθC_root hz1 hθC_norm)
  have hisot : TauCeti.IsPisot θ := by
    refine TauCeti.IsPisot.of_monic hP_monic hθ_root hθ_gt1 fun z hz hne ↦ ?_
    rw [mem_aroots] at hz
    exact hP_roots z hz.2 hne
  let Q : ℤ[X] := minpoly ℤ θ
  have hQ_monic : Q.Monic := minpoly.monic hint
  obtain ⟨R, hP_eq⟩ := minpoly.isIntegrallyClosed_dvd hint hθ_root
  change P = Q * R at hP_eq
  have hR_monic : R.Monic := hQ_monic.of_mul_monic_left (hP_eq ▸ hP_monic)
  have hP_deriv : P.derivative =
      C (d : ℤ) * X ^ (d - 1) - C (n : ℤ) * (C ((d - 1 : ℕ) : ℤ) * X ^ (d - 2)) := by
    dsimp only [P]
    rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
    simp [Nat.sub_sub]
  have hderiv_pos : 0 < aeval θ P.derivative := by
    rw [hP_deriv]
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
    simp only [eq_intCast, Int.cast_natCast]
    have hpow : θ ^ (d - 1) = θ ^ (d - 2) * θ := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    rw [hpow]
    have hterm : (n : ℝ) * ((d - 1 : ℕ) : ℝ) < (d : ℝ) * θ := by
      have hd_pos : (0 : ℝ) < d := by positivity
      have hn_lt : (n : ℝ) < θ := hθ_Ioo.1
      have hdm1_lt : ((d - 1 : ℕ) : ℝ) < d := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      calc (n : ℝ) * ((d - 1 : ℕ) : ℝ)
          < (n : ℝ) * (d : ℝ) := mul_lt_mul_of_pos_left hdm1_lt (by positivity)
        _ < θ * (d : ℝ) := mul_lt_mul_of_pos_right hn_lt hd_pos
        _ = (d : ℝ) * θ := mul_comm _ _
    have hpow_pos : 0 < θ ^ (d - 2) := pow_pos (by linarith [hθ_Ioo.1]) _
    have hfac : (d : ℝ) * (θ ^ (d - 2) * θ) - (n : ℝ) * (((d - 1 : ℕ) : ℝ) * θ ^ (d - 2)) =
        θ ^ (d - 2) * ((d : ℝ) * θ - (n : ℝ) * ((d - 1 : ℕ) : ℝ)) := by ring
    rw [hfac]
    exact mul_pos hpow_pos (sub_pos.mpr hterm)
  have hR_theta_ne : aeval θ R ≠ 0 := by
    intro hR0
    have hder : P.derivative = Q.derivative * R + Q * R.derivative := by
      rw [hP_eq, derivative_mul]
    have h0 : aeval θ P.derivative = 0 := by
      rw [hder, map_add, map_mul, map_mul, hR0, minpoly.aeval ℤ θ, mul_zero, zero_mul, add_zero]
    exact hderiv_pos.ne' h0
  have hR_thetaC_ne : aeval (θ : ℂ) R ≠ 0 := by
    change aeval ((Algebra.ofId ℝ ℂ).restrictScalars ℤ θ) R ≠ 0
    rw [aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) θ R]
    intro h0
    apply hR_theta_ne
    exact Complex.ofReal_injective (by simpa using h0)
  have hR_deg : R.natDegree = 0 := by
    by_contra hR_ne
    let Rℂ : ℂ[X] := R.map (Int.castRingHom ℂ)
    have hRℂ_monic : Rℂ.Monic := hR_monic.map _
    have hRℂ_splits : Rℂ.Splits := IsAlgClosed.splits Rℂ
    have hRℂ_deg : Rℂ.natDegree = R.natDegree := hR_monic.natDegree_map _
    have hroots_ne : Rℂ.roots ≠ 0 := hRℂ_splits.roots_ne_zero (by omega)
    have hroots_lt : ∀ z ∈ Rℂ.roots, ‖z‖ < 1 := by
      intro z hz
      have hzR : aeval z R = 0 := by
        have his := isRoot_of_mem_roots hz
        simpa [Rℂ, IsRoot, eval_map, aeval_def] using his
      have hzP : aeval z P = 0 := by
        rw [hP_eq, map_mul, hzR, mul_zero]
      have hne : z ≠ (θ : ℂ) := fun heq ↦ hR_thetaC_ne (heq ▸ hzR)
      exact hP_roots z hzP hne
    have hcoeff_lt : ‖Rℂ.coeff 0‖ < 1 := by
      rw [hRℂ_splits.coeff_zero_eq_prod_roots_of_monic hRℂ_monic, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      exact norm_multiset_prod_lt_one hroots_ne hroots_lt
    have hP_c0 : P.coeff 0 = -(k : ℤ) := nonuniformPisotPoly_coeff_zero hd
    have hc0_dvd : R.coeff 0 ∣ P.coeff 0 := ⟨Q.coeff 0, by rw [hP_eq, mul_coeff_zero, mul_comm]⟩
    have hc0_ne : R.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff, hP_c0] at hc0_dvd
      rcases hk with rfl | rfl <;> norm_num at hc0_dvd
    have hcoeff_ge : 1 ≤ ‖Rℂ.coeff 0‖ := by
      have h1 : (1 : ℤ) ≤ |R.coeff 0| := Int.one_le_abs hc0_ne
      have h1R : (1 : ℝ) ≤ |(R.coeff 0 : ℝ)| := by exact_mod_cast h1
      simpa [Rℂ, coeff_map, eq_intCast] using h1R
    linarith
  have hR1 : R = 1 := eq_one_of_monic_natDegree_zero hR_monic hR_deg
  have hQ_eq : Q = P := by
    rw [hP_eq, hR1, mul_one]
  refine ⟨θ, hθ_Ioo, hisot, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
  change Q.map (algebraMap ℤ ℚ) = _
  rw [hQ_eq]
  simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_C]
  simp only [eq_intCast, Int.cast_natCast]

/-- For every `d ≥ 2` and `n ≥ 4`, the open interval `(n, n + 2 / n)` contains two distinct
Pisot numbers of degree `d` (`main.tex:113-114`). -/
theorem nonuniform_discreteness_Ioo_pisot {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ θ₁ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 2 / (n : ℝ)),
      ∃ θ₂ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 2 / (n : ℝ)),
        θ₁ ≠ θ₂ ∧ TauCeti.IsPisot θ₁ ∧ TauCeti.IsPisot θ₂ ∧
          (minpoly ℚ θ₁).natDegree = d ∧ (minpoly ℚ θ₂).natDegree = d := by
  obtain ⟨θ₁, hθ₁_Ioo, hθ₁_pisot, hθ₁_min⟩ :=
    nonuniform_discreteness_poly_pisot hd (Or.inl rfl) hn
  obtain ⟨θ₂, hθ₂_Ioo, hθ₂_pisot, hθ₂_min⟩ :=
    nonuniform_discreteness_poly_pisot hd (Or.inr rfl) hn
  have hθ₁_Ioo2 : θ₁ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 2 / (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    refine ⟨hθ₁_Ioo.1, lt_of_lt_of_le hθ₁_Ioo.2 ?_⟩
    gcongr
    norm_num
  have hne : θ₁ ≠ θ₂ := by
    intro heq
    have hmin_eq : minpoly ℚ θ₁ = minpoly ℚ θ₂ := by rw [heq]
    rw [hθ₁_min, hθ₂_min] at hmin_eq
    have hc0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hmin_eq
    have hd0 : d ≠ 0 := by omega
    have hd1 : d - 1 ≠ 0 := by omega
    simp [coeff_X_pow, hd0.symm, hd1.symm] at hc0
  have hdeg1 : (minpoly ℚ θ₁).natDegree = d := by
    rw [hθ₁_min]
    exact (nonuniformPisotPoly_monic_and_natDegree (R := ℚ) hd).2
  have hdeg2 : (minpoly ℚ θ₂).natDegree = d := by
    rw [hθ₂_min]
    exact (nonuniformPisotPoly_monic_and_natDegree (R := ℚ) hd).2
  exact ⟨θ₁, hθ₁_Ioo2, θ₂, by simpa using hθ₂_Ioo, hne, hθ₁_pisot, hθ₂_pisot, hdeg1, hdeg2⟩

/-- For every `d ≥ 2` and every `ρ > 0`, there is an interval `(ε, ε + ρ]` containing two
distinct Pisot numbers of degree `d` (`main.tex:109-114`). -/
theorem not_uniformly_discrete_pisot_of_degree {d : ℕ} (hd : 2 ≤ d) :
    ∀ {ρ : ℝ}, 0 < ρ →
      ∃ ε : ℝ, ∃ θ₁ ∈ Set.Ioc ε (ε + ρ), ∃ θ₂ ∈ Set.Ioc ε (ε + ρ),
        θ₁ ≠ θ₂ ∧ TauCeti.IsPisot θ₁ ∧ TauCeti.IsPisot θ₂ ∧
          (minpoly ℚ θ₁).natDegree = d ∧ (minpoly ℚ θ₂).natDegree = d := by
  intro ρ hρ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ρ)
  let n : ℕ := max 4 m
  have hn4 : 4 ≤ n := le_max_left 4 m
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n_le : 2 / (n : ℝ) ≤ ρ := by
    have hm_le : (m : ℝ) ≤ n := by exact_mod_cast le_max_right 4 m
    have hgt : 2 / ρ < n := hm.trans_le hm_le
    rw [div_le_iff₀ hn_pos]
    rw [div_lt_iff₀ hρ] at hgt
    linarith
  obtain ⟨θ₁, hθ₁_Ioo, θ₂, hθ₂_Ioo, hne, hp₁, hp₂, hd₁, hd₂⟩ :=
    nonuniform_discreteness_Ioo_pisot hd hn4
  refine ⟨(n : ℝ), θ₁, ⟨hθ₁_Ioo.1, hθ₁_Ioo.2.le.trans (add_le_add le_rfl h2n_le)⟩,
    θ₂, ⟨hθ₂_Ioo.1, hθ₂_Ioo.2.le.trans (add_le_add le_rfl h2n_le)⟩,
    hne, hp₁, hp₂, hd₁, hd₂⟩

/-- For every `d ≥ 2`, the set of Pisot numbers of degree `d` is not uniformly discrete
(`main.tex:109-110`). -/
theorem not_exists_uniformly_discrete_pisot_of_degree {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ,
        Set.Subsingleton ({θ : ℝ | TauCeti.IsPisot θ ∧ (minpoly ℚ θ).natDegree = d} ∩
          Set.Ioc ε (ε + ρ)) := by
  rintro ⟨ρ, hρ, hsub⟩
  obtain ⟨ε, θ₁, hθ₁_Ioc, θ₂, hθ₂_Ioc, hne, hp₁, hp₂, hd₁, hd₂⟩ :=
    not_uniformly_discrete_pisot_of_degree hd hρ
  exact hne (hsub ε ⟨⟨hp₁, hd₁⟩, hθ₁_Ioc⟩ ⟨⟨hp₂, hd₂⟩, hθ₂_Ioc⟩)

end NonUniformDiscreteness

section Errata

/-- Erratum for `main.tex` line 119: `main.tex:119` defines
`D_K := {θ_m - θ_n | (m, n) ∈ ℕ^2, n > m}` with `m` and `n` swapped relative to `D_K ⊆ E_K ⊆
(0, ∞)`. For `K = ℚ`, the literal swapped expression contains `-1`, which does not lie in
`smallConjSet ℚ`, refuting the literal inclusion into `smallConjSet ℚ`. -/
theorem erratum_main_tex_L119_counterexample :
    (-1 : ℝ) ∈ {x : ℝ | ∃ m n : ℕ, m < n ∧ x = pisotSeq ℚ m - pisotSeq ℚ n} ∧
      (-1 : ℝ) ∉ smallConjSet ℚ ∧
      ¬ ({x : ℝ | ∃ m n : ℕ, m < n ∧ x = pisotSeq ℚ m - pisotSeq ℚ n} ⊆ smallConjSet ℚ) := by
  have hmem : (-1 : ℝ) ∈ {x : ℝ | ∃ m n : ℕ, m < n ∧ x = pisotSeq ℚ m - pisotSeq ℚ n} := by
    refine ⟨0, 1, zero_lt_one, ?_⟩
    rw [pisotSeq_rat 0, pisotSeq_rat 1]
    norm_num
  have hnot : (-1 : ℝ) ∉ smallConjSet ℚ := by
    rw [mem_smallConjSet_iff]
    rintro ⟨hpos, -⟩
    linarith
  exact ⟨hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

end Errata

end

end Papers.arxiv_2402_06182
