module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Dynamics.Ergodic.MeasureAlgebraProducts
public import Papers.arxiv_2412_12352.LeashMetric

/-!
# Conjugation Continuity and Diagonal Products in `ℳ_{G,Γ}`

This module formalizes the conjugation action $U \cdot T = U^{-1} T U$ on `MeasureAction G μ`
and `MixingAction G Γ μ`, separate continuity of $(U, T) \mapsto U^{-1} T U$ in the leash
topology (Section 3, Claim 5 and Lemma 2), and closure of $\mathcal{M}_{\mathcal{G},\Gamma}$
under binary and countable diagonal products from S. V. Tikhonov, *On mixing actions of locally
compact groups* (`main.tex`, `arXiv:2412.12352v1`).

## Main declarations

- `Papers.«arxiv-2412.12352».conjAction`, `Papers.«arxiv-2412.12352».IsGammaMixing.conj`,
  `Papers.«arxiv-2412.12352».conjMixingAction`, `Papers.«arxiv-2412.12352».conjOrbit`:
  conjugation action $U \cdot T = U^{-1} T U$ of `MeasureAlgebraAut μ` on `MeasureAction G μ`
  and `MixingAction G Γ μ`, and conjugation orbits.
- `Papers.«arxiv-2412.12352».continuousAt_one_conjMixingAction_left`,
  `Papers.«arxiv-2412.12352».continuous_conjMixingAction_left`,
  `Papers.«arxiv-2412.12352».continuous_conjMixingAction_right`:
  separate continuity of $(U, T) \mapsto U^{-1} T U$ in the leash topology (Section 3, Claim 5
  and Lemma 2).
- `Papers.«arxiv-2412.12352».MeasureAction.prod`, `Papers.«arxiv-2412.12352».IsGammaMixing.prod`,
  `Papers.«arxiv-2412.12352».MixingAction.prod`,
  `Papers.«arxiv-2412.12352».MeasureAction.infinitePi`,
  `Papers.«arxiv-2412.12352».IsGammaMixing.infinitePi`,
  `Papers.«arxiv-2412.12352».MixingAction.infinitePi`:
  diagonal binary and countable products of continuous measure-preserving and $\Gamma$-mixing
  actions on standard Borel probability spaces.

## Source correspondence

`main.tex` (`arXiv:2412.12352v1`):
- Section 3, definitions (`lines 804–813`): `conjAction`, `IsGammaMixing.conj`,
  `conjMixingAction`, `conjOrbit`.
- Section 3, Claim 5 (`lines 814–856`): `continuousAt_one_conjMixingAction_left`,
  `continuous_conjMixingAction_left`.
- Section 3, Lemma 2 (`lines 857–906`): `continuous_conjMixingAction_right`.
- Section 3, diagonal products (`lines 907–911`): `MeasureAction.prod`, `IsGammaMixing.prod`,
  `MixingAction.prod`, `MeasureAction.infinitePi`, `IsGammaMixing.infinitePi`,
  `MixingAction.infinitePi`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff Topology

namespace Papers.arxiv_2412_12352

/-! ### Private Elementary Helpers -/

section PrivateHelpers

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have h : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simp only [pow_succ']; exact summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]; norm_num

private lemma sum_half_pow_range_le_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 :=
  (summable_half_pow_succ.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity).trans_eq
    tsum_half_pow_succ

private lemma double_sum_half_pow_mul_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (i + 1)) *
      ((∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1)) * c) ≤ c := by
  have h1 := sum_half_pow_range_le_one k
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact ((mul_le_mul_of_nonneg_right h1 (mul_nonneg hsum_nonneg hc)).trans_eq (one_mul _)).trans
    ((mul_le_mul_of_nonneg_right h1 hc).trans_eq (one_mul _))

private lemma sSup_image_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) {s : Set α}
    (hf : ∀ x ∈ s, f x ≤ C) : sSup (f '' s) ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx) hC

private lemma le_sSup_image_of_mem {α : Type*} {f : α → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C)
    {s : Set α} {x : α} (hx : x ∈ s) : f x ≤ sSup (f '' s) :=
  le_csSup ⟨C, fun _ ⟨y, _, hfy⟩ ↦ hfy ▸ hf y⟩ (Set.mem_image_of_mem f hx)

private lemma measure_inf_toReal_sub_le_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ c).measure.toReal - (b ⊓ c).measure.toReal| ≤ dist a b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  induction c using MeasureAlgebra.ind with | _ C hC =>
  rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, MeasureAlgebra.dist_mk_mk]
  refine abs_sub_le_iff.mpr ⟨(le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hA', _⟩, hBC⟩ ↦ Or.inl ⟨hA', fun hB' ↦ hBC ⟨hB', ‹_›⟩⟩) (measure_ne_top μ _)),
    (le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hB', _⟩, hAC⟩ ↦ Or.inr ⟨hB', fun hA' ↦ hAC ⟨hA', ‹_›⟩⟩) (measure_ne_top μ _))⟩

private lemma measure_inf_toReal_sub_right_le_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ b).measure.toReal - (a ⊓ c).measure.toReal| ≤ dist b c := by
  rw [inf_comm a b, inf_comm a c]; exact measure_inf_toReal_sub_le_dist b c a

private lemma tendsto_biUnion_measureAlgebra {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : ℕ → Set X} (hg : ∀ n, MeasurableSet (g n)) :
    Tendsto (fun N : ℕ ↦ MeasureAlgebra.mk μ (⋃ n < N, g n)
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n))
      atTop (𝓝 (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hg))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdiff : ∀ N : ℕ, dist (MeasureAlgebra.mk μ (⋃ n < N, g n)
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n))
        (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hg)) =
      (μ ((⋃ n, g n) \ (⋃ n < N, g n))).toReal := fun N ↦ by
    rw [MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
    congr 2; rw [symmDiff_comm, symmDiff_of_ge (iUnion₂_subset fun n _ ↦ subset_iUnion g n)]
  simp_rw [hdiff]
  have hanti : Antitone (fun N : ℕ ↦ (⋃ n, g n) \ (⋃ n < N, g n)) := fun M N hMN ↦
    sdiff_subset_sdiff Subset.rfl (iUnion₂_mono' fun n hn ↦ ⟨n, hn.trans_le hMN, Subset.rfl⟩)
  have hinter : (⋂ N : ℕ, (⋃ n, g n) \ (⋃ n < N, g n)) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false]
    rintro h; obtain ⟨n, hn⟩ := (h 0).1; exact (h (n + 1)).2 ⟨n, Nat.lt_succ_self n, hn⟩
  have htend_enn : Tendsto (fun N : ℕ ↦ μ ((⋃ n, g n) \ (⋃ n < N, g n))) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun N ↦ ((MeasurableSet.iUnion hg).diff
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at ht
  simpa [Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn

end PrivateHelpers

/-! ### 1. Conjugation Action on `MeasureAction G μ` and `MixingAction G Γ μ` -/

section Conjugation

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Conjugation of a continuous measure-preserving `G`-action `T` by `U : MeasureAlgebraAut μ`,
given by `(conjAction U T) g = U⁻¹ * T g * U` (so `(conjAction U T) g a = U (T g (U⁻¹ a))`). -/
def conjAction (U : MeasureAlgebraAut μ) (T : MeasureAction G μ) : MeasureAction G μ where
  toMonoidHom :=
    { toFun := fun g ↦ U⁻¹ * T g * U
      map_one' := by simp [MeasureAction.map_one]
      map_mul' := fun g h ↦ by simp only [MeasureAction.map_mul]; group }
  continuous_measure_inter a b := by
    have heq : (fun g : G ↦ ((U⁻¹ * T g * U) a ⊓ b).measure.toReal) =
        fun g : G ↦ (T g (U⁻¹ a) ⊓ U⁻¹ b).measure.toReal := by
      ext g
      have h1 : (U⁻¹ * T g * U) a ⊓ b = U (T g (U⁻¹ a) ⊓ U⁻¹ b) := by
        rw [MeasureAlgebraAut.map_inf, MeasureAlgebraAut.apply_inv_apply]; rfl
      rw [h1, MeasureAlgebraAut.measure_apply]
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [heq]
    exact T.continuous_measure_inter (U⁻¹ a) (U⁻¹ b)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».conjAction`. -/
theorem conjAction_def (U : MeasureAlgebraAut μ) (T : MeasureAction G μ) (g : G) :
    conjAction U T g = U⁻¹ * T g * U := rfl

@[simp, grind =]
theorem conjAction_apply (U : MeasureAlgebraAut μ) (T : MeasureAction G μ) (g : G)
    (a : MeasureAlgebra μ) :
    conjAction U T g a = U (T g (U⁻¹ a)) := rfl

@[simp, grind =]
theorem conjAction_one (T : MeasureAction G μ) :
    conjAction (1 : MeasureAlgebraAut μ) T = T := by
  ext g a; simp

theorem conjAction_mul (U V : MeasureAlgebraAut μ) (T : MeasureAction G μ) :
    conjAction (U * V) T = conjAction V (conjAction U T) := by
  ext g a; simp [mul_inv_rev]

theorem conjAction_inv_mul (U₀ U : MeasureAlgebraAut μ) (T : MeasureAction G μ) :
    conjAction U T = conjAction (U₀⁻¹ * U) (conjAction U₀ T) := by
  rw [← conjAction_mul, mul_inv_cancel_left]

/-- Conjugation preserves `IsGammaMixing`. -/
theorem IsGammaMixing.conj {Γ : Set G} {T : MeasureAction G μ} (hT : IsGammaMixing Γ T)
    (U : MeasureAlgebraAut μ) : IsGammaMixing Γ (conjAction U T) := by
  intro a b
  have heq : (fun g : G ↦ (conjAction U T g a ⊓ b).measure.toReal) =
      fun g : G ↦ (T g (U⁻¹ a) ⊓ U⁻¹ b).measure.toReal := by
    ext g
    have h1 : conjAction U T g a ⊓ b = U (T g (U⁻¹ a) ⊓ U⁻¹ b) := by
      rw [MeasureAlgebraAut.map_inf, MeasureAlgebraAut.apply_inv_apply, conjAction_apply]
    rw [h1, MeasureAlgebraAut.measure_apply]
  have hm : a.measure.toReal * b.measure.toReal =
      (U⁻¹ a).measure.toReal * (U⁻¹ b).measure.toReal := by simp
  rw [heq, hm]; exact hT (U⁻¹ a) (U⁻¹ b)

/-- Conjugation action of `MeasureAlgebraAut μ` on `MixingAction G Γ μ`. -/
def conjMixingAction {Γ : Set G} (U : MeasureAlgebraAut μ) (T : MixingAction G Γ μ) :
    MixingAction G Γ μ :=
  ⟨conjAction U T.1, T.2.conj U⟩

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».conjMixingAction`. -/
theorem conjMixingAction_def {Γ : Set G} (U : MeasureAlgebraAut μ) (T : MixingAction G Γ μ) :
    conjMixingAction U T = ⟨conjAction U T.1, T.2.conj U⟩ := rfl

@[simp, grind =]
theorem conjMixingAction_apply {Γ : Set G} (U : MeasureAlgebraAut μ) (T : MixingAction G Γ μ)
    (g : G) (a : MeasureAlgebra μ) :
    (conjMixingAction U T).1 g a = U (T.1 g (U⁻¹ a)) := rfl

@[simp, grind =]
theorem conjMixingAction_one {Γ : Set G} (T : MixingAction G Γ μ) :
    conjMixingAction (1 : MeasureAlgebraAut μ) T = T :=
  Subtype.ext (conjAction_one T.1)

theorem conjMixingAction_mul {Γ : Set G} (U V : MeasureAlgebraAut μ) (T : MixingAction G Γ μ) :
    conjMixingAction (U * V) T = conjMixingAction V (conjMixingAction U T) :=
  Subtype.ext (conjAction_mul U V T.1)

theorem conjMixingAction_inv_mul {Γ : Set G} (U₀ U : MeasureAlgebraAut μ) (T : MixingAction G Γ μ) :
    conjMixingAction U T = conjMixingAction (U₀⁻¹ * U) (conjMixingAction U₀ T) :=
  Subtype.ext (conjAction_inv_mul U₀ U T.1)

/-- The conjugation orbit `{U⁻¹ * T * U | U : MeasureAlgebraAut μ}` of `T : MixingAction G Γ μ`. -/
def conjOrbit {Γ : Set G} (T : MixingAction G Γ μ) : Set (MixingAction G Γ μ) :=
  Set.range (fun U : MeasureAlgebraAut μ ↦ conjMixingAction U T)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».conjOrbit`. -/
theorem conjOrbit_def {Γ : Set G} (T : MixingAction G Γ μ) :
    conjOrbit T = Set.range (fun U : MeasureAlgebraAut μ ↦ conjMixingAction U T) := rfl

@[simp, grind =]
theorem mem_conjOrbit {Γ : Set G} {T S : MixingAction G Γ μ} :
    S ∈ conjOrbit T ↔ ∃ U : MeasureAlgebraAut μ, conjMixingAction U T = S :=
  Iff.rfl

end Conjugation

/-! ### 2. Separate Continuity of Conjugation (Claim 5 and Lemma 2) -/

section ConjugationContinuity

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma wotDistPartial_conjAction_le_of_dist_lt (A : ℕ → MeasureAlgebra μ) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) {U : MeasureAlgebraAut μ}
    (hU : ∀ i ∈ Finset.range (k + 1), dist (U (A i)) (A i) < ε / 4)
    (T : MeasureAction G μ) (g : G) :
    wotDistPartial A k (conjAction U T g) (T g) ≤ ε / 2 := by
  rw [wotDistPartial_def]
  have hterm : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(conjAction U T g (A i) ⊓ A j).measure.toReal - (T g (A i) ⊓ A j).measure.toReal| ≤
      (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * (ε / 2) := by
    intro i hi j hj
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconj_eq : (conjAction U T g (A i) ⊓ A j).measure.toReal =
        (T g (U⁻¹ (A i)) ⊓ U⁻¹ (A j)).measure.toReal := by
      have h1 : conjAction U T g (A i) ⊓ A j = U (T g (U⁻¹ (A i)) ⊓ U⁻¹ (A j)) := by
        rw [MeasureAlgebraAut.map_inf, MeasureAlgebraAut.apply_inv_apply, conjAction_apply]
      rw [h1, MeasureAlgebraAut.measure_apply]
    have hdist_inv (r : ℕ) : dist (U⁻¹ (A r)) (A r) = dist (U (A r)) (A r) := by
      rw [← U.dist_apply, MeasureAlgebraAut.apply_inv_apply, dist_comm]
    have h1 := (measure_inf_toReal_sub_le_dist (T g (U⁻¹ (A i))) (T g (A i)) (U⁻¹ (A j))).trans_lt
      (by rw [(T g).dist_apply, hdist_inv]; exact hU i hi)
    have h2 := (measure_inf_toReal_sub_right_le_dist (T g (A i)) (U⁻¹ (A j)) (A j)).trans_lt
      (by rw [hdist_inv]; exact hU j hj)
    rw [hconj_eq]
    linarith [abs_sub_le (T g (U⁻¹ (A i)) ⊓ U⁻¹ (A j)).measure.toReal
      (T g (A i) ⊓ U⁻¹ (A j)).measure.toReal (T g (A i) ⊓ A j).measure.toReal]
  have hsum_le :
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
          |(conjAction U T g (A i) ⊓ A j).measure.toReal - (T g (A i) ⊓ A j).measure.toReal| ≤
      (∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (i + 1)) *
        ((∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1)) * (ε / 2)) := by
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * (ε / 2) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
      _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  exact hsum_le.trans (double_sum_half_pow_mul_le k (div_nonneg hε.le zero_le_two))

/-- Continuity at `U = 1` of the left conjugation map `U ↦ U⁻¹ * T * U` into
`(MixingAction G Γ μ, leashDist)` (**Section 3, Claim 5**). -/
theorem continuousAt_one_conjMixingAction_left (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MixingAction G Γ μ) :
    @ContinuousAt (MeasureAlgebraAut μ) (MixingAction G Γ μ) _
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (fun U ↦ conjMixingAction U T) 1 := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  rw [ContinuousAt, (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen
    (conjMixingAction 1 T)).tendsto_right_iff]
  rintro ⟨⟨n, k⟩, ε⟩ hε
  have hnhds_i : ∀ i ∈ Finset.range (k + 1),
      {U : MeasureAlgebraAut μ | dist (U (A i)) (A i) < ε / 4} ∈ 𝓝 (1 : MeasureAlgebraAut μ) :=
    fun i _ ↦ by
      have hcont := (MeasureAlgebraAut.continuous_eval (A i)).continuousAt
        (x := (1 : MeasureAlgebraAut μ))
      filter_upwards [Metric.tendsto_nhds.mp hcont (ε / 4) (by positivity)] with U hU
      simpa only [MeasureAlgebraAut.one_apply] using hU
  refine Filter.mem_of_superset ((Filter.biInter_finset_mem (Finset.range (k + 1))).mpr hnhds_i) ?_
  intro U hU
  simp only [mem_ofPred_eq, mem_pball, conjMixingAction_one, sLeashDist_def]
  refine (sSup_image_le (by positivity) fun g _ ↦ ?_).trans_lt (half_lt_self hε)
  rw [wotDistPartial_comm]
  exact wotDistPartial_conjAction_le_of_dist_lt A k hε
    (fun i hi ↦ mem_iInter.mp (mem_iInter.mp hU i) hi) T.1 g

/-- **Section 3, Claim 5**: for any `Γ`-mixing `G`-action `T`, the orbit map
`U ↦ U⁻¹ * T * U` from `MeasureAlgebraAut μ` to `(MixingAction G Γ μ, leashDist)` is
continuous. -/
theorem continuous_conjMixingAction_left (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MixingAction G Γ μ) :
    @Continuous (MeasureAlgebraAut μ) (MixingAction G Γ μ) _
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (fun U ↦ conjMixingAction U T) := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  rw [continuous_iff_continuousAt]
  intro U₀
  have heq : (fun U : MeasureAlgebraAut μ ↦ conjMixingAction U T) =
      (fun V : MeasureAlgebraAut μ ↦ conjMixingAction V (conjMixingAction U₀ T)) ∘
        fun U ↦ U₀⁻¹ * U := funext fun U ↦ conjMixingAction_inv_mul U₀ U T
  rw [heq]
  have hone : U₀⁻¹ * U₀ = 1 := inv_mul_cancel U₀
  exact (hone ▸ continuousAt_one_conjMixingAction_left A K Γ hA hK_compact hK_gen
    (conjMixingAction U₀ T)).comp (continuous_const.mul continuous_id).continuousAt

/-- **Section 3, Lemma 2**: for any fixed `U : MeasureAlgebraAut μ`, the conjugation map
`T ↦ U⁻¹ * T * U` on `(MixingAction G Γ μ, leashDist)` is continuous. -/
theorem continuous_conjMixingAction_right (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (U : MeasureAlgebraAut μ) :
    @Continuous (MixingAction G Γ μ) (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (fun T ↦ conjMixingAction U T) := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  rw [continuous_iff_continuousAt]
  intro T
  rw [ContinuousAt, (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen
    (conjMixingAction U T)).tendsto_right_iff]
  rintro ⟨⟨n, m⟩, ε⟩ hε
  have happrox : ∀ i : Fin (m + 1), ∃ j : ℕ, dist (A j) (U⁻¹ (A i.1)) < ε / 16 := fun i ↦ by
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp
      (hA.closure_eq ▸ mem_univ (U⁻¹ (A i.1))) (ε / 16) (by positivity)
    exact ⟨j, by rwa [dist_comm]⟩
  choose j hj using happrox
  let K₀ : ℕ := Finset.univ.sup j
  let δ : ℝ := (ε / 4) / (2 : ℝ) ^ (2 * K₀ + 2)
  refine (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen T).mem_iff.mpr
    ⟨((n, K₀), δ), div_pos (by positivity) (by positivity), fun S hS ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_pball, sLeashDist_def] at hS ⊢
  refine (sSup_image_le (by positivity) fun g hg ↦ ?_).trans_lt (half_lt_self hε)
  have hwot_lt : wotDistPartial A K₀ (T.1 g) (S.1 g) < δ :=
    (le_sSup_image_of_mem (fun h ↦ (wotDistPartial_le_wotDist A K₀ (T.1 h) (S.1 h)).trans
      (wotDist_le_one A (T.1 h) (S.1 h))) hg).trans_lt hS
  have hentry_lt : ∀ a ∈ Finset.range (K₀ + 1), ∀ b ∈ Finset.range (K₀ + 1),
      |(T.1 g (A a) ⊓ A b).measure.toReal - (S.1 g (A a) ⊓ A b).measure.toReal| < ε / 4 := by
    intro a ha b hb
    have hw_le : (1 / 2 : ℝ) ^ (2 * K₀ + 2) ≤ (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (b + 1) := by
      have h1 : (1 / 2 : ℝ) ^ (K₀ + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) := pow_le_pow_of_le_one
        (by positivity) (by norm_num)
        (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
      have h2 : (1 / 2 : ℝ) ^ (K₀ + 1) ≤ (1 / 2 : ℝ) ^ (b + 1) := pow_le_pow_of_le_one
        (by positivity) (by norm_num)
        (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
      calc (1 / 2 : ℝ) ^ (2 * K₀ + 2) = (1 / 2 : ℝ) ^ (K₀ + 1) * (1 / 2 : ℝ) ^ (K₀ + 1) := by
            rw [← pow_add]; ring_nf
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hs1 : (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (b + 1) *
        |(T.1 g (A a) ⊓ A b).measure.toReal - (S.1 g (A a) ⊓ A b).measure.toReal| ≤
        ∑ j' ∈ Finset.range (K₀ + 1), (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (j' + 1) *
          |(T.1 g (A a) ⊓ A j').measure.toReal - (S.1 g (A a) ⊓ A j').measure.toReal| :=
      Finset.single_le_sum (f := fun j' ↦ (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (j' + 1) *
        |(T.1 g (A a) ⊓ A j').measure.toReal - (S.1 g (A a) ⊓ A j').measure.toReal|)
        (fun _ _ ↦ by positivity) hb
    have hs2 : (∑ j' ∈ Finset.range (K₀ + 1), (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (j' + 1) *
        |(T.1 g (A a) ⊓ A j').measure.toReal - (S.1 g (A a) ⊓ A j').measure.toReal|) ≤
        wotDistPartial A K₀ (T.1 g) (S.1 g) :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ Finset.range (K₀ + 1),
        (1 / 2 : ℝ) ^ (i' + 1) * (1 / 2 : ℝ) ^ (j' + 1) *
          |(T.1 g (A i') ⊓ A j').measure.toReal - (S.1 g (A i') ⊓ A j').measure.toReal|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ha
    have hmul := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right hw_le
      (abs_nonneg _)).trans_lt ((hs1.trans hs2).trans_lt hwot_lt))
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * K₀ + 2))
    have hcancel : (2 : ℝ) ^ (2 * K₀ + 2) * ((1 / 2 : ℝ) ^ (2 * K₀ + 2) *
        |(T.1 g (A a) ⊓ A b).measure.toReal - (S.1 g (A a) ⊓ A b).measure.toReal|) =
        |(T.1 g (A a) ⊓ A b).measure.toReal - (S.1 g (A a) ⊓ A b).measure.toReal| := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hδ_eq : (2 : ℝ) ^ (2 * K₀ + 2) * δ = ε / 4 := mul_div_cancel₀ _ (by positivity)
    linarith
  rw [wotDistPartial_def]
  have hterm_m : ∀ i₁ ∈ Finset.range (m + 1), ∀ i₂ ∈ Finset.range (m + 1),
      (1 / 2 : ℝ) ^ (i₁ + 1) * (1 / 2 : ℝ) ^ (i₂ + 1) *
        |((conjMixingAction U T).1 g (A i₁) ⊓ A i₂).measure.toReal -
          ((conjMixingAction U S).1 g (A i₁) ⊓ A i₂).measure.toReal| ≤
      (1 / 2 : ℝ) ^ (i₁ + 1) * (1 / 2 : ℝ) ^ (i₂ + 1) * (ε / 2) := by
    intro i₁ hi₁ i₂ hi₂
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let p₁ : Fin (m + 1) := ⟨i₁, Finset.mem_range.mp hi₁⟩
    let p₂ : Fin (m + 1) := ⟨i₂, Finset.mem_range.mp hi₂⟩
    have ha_mem : j p₁ ∈ Finset.range (K₀ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p₁)))
    have hb_mem : j p₂ ∈ Finset.range (K₀ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p₂)))
    have hconj_eq (R : MixingAction G Γ μ) :
        ((conjMixingAction U R).1 g (A i₁) ⊓ A i₂).measure.toReal =
        (R.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)).measure.toReal := by
      have h1 : (conjMixingAction U R).1 g (A i₁) ⊓ A i₂ = U (R.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)) := by
        rw [MeasureAlgebraAut.map_inf, MeasureAlgebraAut.apply_inv_apply, conjMixingAction_apply]
      rw [h1, MeasureAlgebraAut.measure_apply]
    rw [hconj_eq T, hconj_eq S]
    have hT1 := (measure_inf_toReal_sub_le_dist (T.1 g (U⁻¹ (A i₁)))
      (T.1 g (A (j p₁))) (U⁻¹ (A i₂))).trans_lt (by rw [(T.1 g).dist_apply, dist_comm]; exact hj p₁)
    have hT2 := (measure_inf_toReal_sub_right_le_dist (T.1 g (A (j p₁)))
      (U⁻¹ (A i₂)) (A (j p₂))).trans_lt (by rw [dist_comm]; exact hj p₂)
    have hS1 := (measure_inf_toReal_sub_right_le_dist (S.1 g (A (j p₁)))
      (A (j p₂)) (U⁻¹ (A i₂))).trans_lt (hj p₂)
    have hS2 := (measure_inf_toReal_sub_le_dist (S.1 g (A (j p₁)))
      (S.1 g (U⁻¹ (A i₁))) (U⁻¹ (A i₂))).trans_lt (by rw [(S.1 g).dist_apply]; exact hj p₁)
    have hmid := hentry_lt (j p₁) ha_mem (j p₂) hb_mem
    have htriT := abs_sub_le (T.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
      (T.1 g (A (j p₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
      (T.1 g (A (j p₁)) ⊓ A (j p₂)).measure.toReal
    have htriS := abs_sub_le (S.1 g (A (j p₁)) ⊓ A (j p₂)).measure.toReal
      (S.1 g (A (j p₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
      (S.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
    have htri4 := dist_triangle4 (T.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
      (T.1 g (A (j p₁)) ⊓ A (j p₂)).measure.toReal (S.1 g (A (j p₁)) ⊓ A (j p₂)).measure.toReal
      (S.1 g (U⁻¹ (A i₁)) ⊓ U⁻¹ (A i₂)).measure.toReal
    simp only [Real.dist_eq] at htri4; linarith
  have hsum_le :
      ∑ i₁ ∈ Finset.range (m + 1), ∑ i₂ ∈ Finset.range (m + 1),
        (1 / 2 : ℝ) ^ (i₁ + 1) * (1 / 2 : ℝ) ^ (i₂ + 1) *
          |((conjMixingAction U T).1 g (A i₁) ⊓ A i₂).measure.toReal -
            ((conjMixingAction U S).1 g (A i₁) ⊓ A i₂).measure.toReal| ≤
      (∑ i₁ ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (i₁ + 1)) *
        ((∑ i₂ ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (i₂ + 1)) * (ε / 2)) := by
    calc _ ≤ ∑ i₁ ∈ Finset.range (m + 1), ∑ i₂ ∈ Finset.range (m + 1),
            (1 / 2 : ℝ) ^ (i₁ + 1) * (1 / 2 : ℝ) ^ (i₂ + 1) * (ε / 2) :=
          Finset.sum_le_sum fun i₁ hi₁ ↦ Finset.sum_le_sum fun i₂ hi₂ ↦ hterm_m i₁ hi₁ i₂ hi₂
      _ = _ := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  exact hsum_le.trans (double_sum_half_pow_mul_le m (div_nonneg hε.le zero_le_two))

end ConjugationContinuity

/-! ### 3. Diagonal Products of `Γ`-Mixing Actions -/

section DiagonalProducts

variable {G : Type*} [Group G] [TopologicalSpace G]

omit [Group G] [TopologicalSpace G] in
private lemma tendsto_measure_inter_right_of_generateFrom_piSystem {Y : Type*}
    [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] (φ : G → MeasureAlgebraAut ν)
    (l : Filter G) (a : MeasureAlgebra ν) {C : Set (Set Y)}
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (hC : ∀ s ∈ C, ∀ (hs : MeasurableSet s),
      Tendsto (fun g : G ↦ (φ g a ⊓ MeasureAlgebra.mk ν s hs).measure.toReal) l
        (𝓝 (a.measure.toReal * (MeasureAlgebra.mk ν s hs).measure.toReal)))
    (b : MeasureAlgebra ν) :
    Tendsto (fun g : G ↦ (φ g a ⊓ b).measure.toReal) l
      (𝓝 (a.measure.toReal * b.measure.toReal)) := by
  induction b using MeasureAlgebra.ind with | _ B hB =>
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ B hB
  · simp only [MeasureAlgebra.mk_empty, inf_bot_eq, MeasureAlgebra.measure_bot, ENNReal.toReal_zero,
      mul_zero]
    exact tendsto_const_nhds
  · intro s hs
    exact hC s hs (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs)
  · intro s hs ih
    have heq_lhs : (fun g : G ↦ (φ g a ⊓ MeasureAlgebra.mk ν sᶜ hs.compl).measure.toReal) =
        fun g : G ↦ a.measure.toReal - (φ g a ⊓ MeasureAlgebra.mk ν s hs).measure.toReal := by
      ext g
      induction hφ : φ g a using MeasureAlgebra.ind with | _ E hE =>
      have hEa : a.measure.toReal = ν.real E := by
        rw [← (φ g).measure_apply, hφ, MeasureAlgebra.measure_mk, measureReal_def]
      rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
        MeasureAlgebra.measure_mk, ← measureReal_def, ← measureReal_def, hEa,
        ← measureReal_sdiff_add_inter (μ := ν) (s := E) hs (measure_ne_top ν E),
        Set.sdiff_eq_compl_inter, Set.inter_comm sᶜ E]
      ring
    have hcompl_real : ν.real sᶜ = 1 - ν.real s := by
      have h1 := measureReal_sdiff_add_inter (μ := ν) (s := univ) hs (measure_ne_top ν univ)
      rw [probReal_univ, Set.univ_inter, ← Set.compl_eq_univ_sdiff] at h1
      linarith
    have heq_rhs : a.measure.toReal * (MeasureAlgebra.mk ν sᶜ hs.compl).measure.toReal =
        a.measure.toReal - a.measure.toReal * (MeasureAlgebra.mk ν s hs).measure.toReal := by
      rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, ← measureReal_def,
        ← measureReal_def, hcompl_real]
      ring
    rw [heq_lhs, heq_rhs]
    exact tendsto_const_nhds.sub ih
  · intro f hdisj hfm ih
    let uN (N : ℕ) : MeasureAlgebra ν := MeasureAlgebra.mk ν (⋃ n < N, f n)
      (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hfm n)
    have hfin : ∀ N : ℕ,
        Tendsto (fun g : G ↦ (φ g a ⊓ uN N).measure.toReal) l
          (𝓝 (a.measure.toReal * (uN N).measure.toReal)) := by
      intro N
      induction N with
      | zero =>
        have h0 : uN 0 = ⊥ := by
          dsimp only [uN]
          have hemp : (⋃ n < 0, f n) = ∅ := by simp
          simp only [hemp, MeasureAlgebra.mk_empty]
        simp only [h0, inf_bot_eq, MeasureAlgebra.measure_bot, ENNReal.toReal_zero, mul_zero]
        exact tendsto_const_nhds
      | succ N ihN =>
        have hstep : (⋃ n < N + 1, f n) = (⋃ n < N, f n) ∪ f N := by
          ext y; simp only [mem_iUnion, mem_union, Nat.lt_succ_iff]
          exact ⟨fun ⟨n, hn, hy⟩ ↦ hn.lt_or_eq.elim (fun hlt ↦ Or.inl ⟨n, hlt, hy⟩)
              (fun heq ↦ Or.inr (heq ▸ hy)),
            fun h ↦ h.elim (fun ⟨n, hn, hy⟩ ↦ ⟨n, hn.le, hy⟩) (fun hy ↦ ⟨N, le_rfl, hy⟩)⟩
        have hdisj_N : Disjoint (⋃ n < N, f n) (f N) :=
          disjoint_iUnion_left.mpr fun n ↦ disjoint_iUnion_left.mpr fun hn ↦ hdisj (Nat.ne_of_lt hn)
        have heq_lhs : (fun g : G ↦ (φ g a ⊓ uN (N + 1)).measure.toReal) =
            fun g : G ↦ (φ g a ⊓ uN N).measure.toReal +
              (φ g a ⊓ MeasureAlgebra.mk ν (f N) (hfm N)).measure.toReal := by
          ext g
          induction φ g a using MeasureAlgebra.ind with | _ E hE =>
          dsimp only [uN]
          rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter,
            ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
            MeasureAlgebra.measure_mk, ← measureReal_def, ← measureReal_def, ← measureReal_def,
            hstep, Set.inter_union_distrib_left,
            measureReal_union (hdisj_N.mono Set.inter_subset_right Set.inter_subset_right)
              (hE.inter (hfm N))]
        have heq_rhs : a.measure.toReal * (uN (N + 1)).measure.toReal =
            a.measure.toReal * (uN N).measure.toReal +
            a.measure.toReal * (MeasureAlgebra.mk ν (f N) (hfm N)).measure.toReal := by
          dsimp only [uN]
          rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
            ← measureReal_def, ← measureReal_def, ← measureReal_def, hstep,
            measureReal_union hdisj_N (hfm N)]
          ring
        rw [heq_lhs, heq_rhs]
        exact ihN.add (ih N)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let bInf := MeasureAlgebra.mk ν (⋃ n, f n) (MeasurableSet.iUnion hfm)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (tendsto_biUnion_measureAlgebra (μ := ν) hfm) (ε / 3) (by positivity))
    have hN0 : dist (uN N) bInf < ε / 3 := hN N le_rfl
    filter_upwards [Metric.tendsto_nhds.mp (hfin N) (ε / 3) (by positivity)] with g hg
    rw [Real.dist_eq] at hg ⊢
    have h1 : |(φ g a ⊓ bInf).measure.toReal - (φ g a ⊓ uN N).measure.toReal| < ε / 3 :=
      (measure_inf_toReal_sub_right_le_dist _ _ _).trans_lt (by rwa [dist_comm])
    have h2 : |a.measure.toReal * (uN N).measure.toReal -
        a.measure.toReal * bInf.measure.toReal| < ε / 3 := by
      have ha_le : a.measure.toReal ≤ 1 := by
        have hm : a.measure ≤ (⊤ : MeasureAlgebra ν).measure := MeasureAlgebra.measure_mono le_top
        rw [MeasureAlgebra.measure_top, measure_univ] at hm
        exact ENNReal.toReal_mono ENNReal.one_ne_top hm
      have hb_diff : |(uN N).measure.toReal - bInf.measure.toReal| < ε / 3 := by
        have htop := measure_inf_toReal_sub_le_dist (uN N) bInf (⊤ : MeasureAlgebra ν)
        rw [inf_top_eq, inf_top_eq] at htop
        exact htop.trans_lt hN0
      calc |a.measure.toReal * (uN N).measure.toReal - a.measure.toReal * bInf.measure.toReal|
          = a.measure.toReal * |(uN N).measure.toReal - bInf.measure.toReal| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ 1 * |(uN N).measure.toReal - bInf.measure.toReal| :=
              mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
        _ < ε / 3 := by linarith
    have htri := dist_triangle4 (φ g a ⊓ bInf).measure.toReal (φ g a ⊓ uN N).measure.toReal
      (a.measure.toReal * (uN N).measure.toReal) (a.measure.toReal * bInf.measure.toReal)
    simp only [Real.dist_eq] at htri
    linarith

private lemma isGammaMixing_of_generateFrom_piSystem {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {Γ : Set G} {Φ : MeasureAction G ν}
    {C : Set (Set Y)} (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (hC : ∀ s₁ ∈ C, ∀ (hs₁ : MeasurableSet s₁), ∀ s₂ ∈ C, ∀ (hs₂ : MeasurableSet s₂),
      Tendsto (fun g : G ↦
        (Φ g (MeasureAlgebra.mk ν s₁ hs₁) ⊓ MeasureAlgebra.mk ν s₂ hs₂).measure.toReal)
        (cocompact G ⊓ 𝓟 Γ)
        (𝓝 ((MeasureAlgebra.mk ν s₁ hs₁).measure.toReal *
          (MeasureAlgebra.mk ν s₂ hs₂).measure.toReal))) :
    IsGammaMixing Γ Φ := by
  have hleft_C : ∀ s₁ ∈ C, ∀ (hs₁ : MeasurableSet s₁) (b : MeasureAlgebra ν),
      Tendsto (fun g : G ↦ (Φ g (MeasureAlgebra.mk ν s₁ hs₁) ⊓ b).measure.toReal)
        (cocompact G ⊓ 𝓟 Γ)
        (𝓝 ((MeasureAlgebra.mk ν s₁ hs₁).measure.toReal * b.measure.toReal)) :=
    fun s₁ hs₁_C hs₁ b ↦ tendsto_measure_inter_right_of_generateFrom_piSystem Φ
      (cocompact G ⊓ 𝓟 Γ) (MeasureAlgebra.mk ν s₁ hs₁) hgen hpi (hC s₁ hs₁_C hs₁) b
  have hswap (x y : MeasureAlgebra ν) :
      (fun g : G ↦ ((Φ g)⁻¹ x ⊓ y).measure.toReal) =
      fun g : G ↦ (Φ g y ⊓ x).measure.toReal := by
    ext g
    have h1 : (Φ g)⁻¹ x ⊓ y = (Φ g)⁻¹ (Φ g y ⊓ x) := by
      rw [MeasureAlgebraAut.map_inf, MeasureAlgebraAut.inv_apply_apply, inf_comm]
    rw [h1, MeasureAlgebraAut.measure_apply]
  intro a b
  have h_inv_C : ∀ s₁ ∈ C, ∀ (hs₁ : MeasurableSet s₁),
      Tendsto (fun g : G ↦ ((Φ g)⁻¹ b ⊓ MeasureAlgebra.mk ν s₁ hs₁).measure.toReal)
        (cocompact G ⊓ 𝓟 Γ)
        (𝓝 (b.measure.toReal * (MeasureAlgebra.mk ν s₁ hs₁).measure.toReal)) :=
    fun s₁ hs₁_C hs₁ ↦ by rw [hswap, mul_comm]; exact hleft_C s₁ hs₁_C hs₁ b
  rw [← hswap b a, mul_comm]
  exact tendsto_measure_inter_right_of_generateFrom_piSystem
    (fun g : G ↦ (Φ g)⁻¹) (cocompact G ⊓ 𝓟 Γ) b hgen hpi h_inv_C a

section BinaryProduct

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Diagonal binary product `T.prod S : MeasureAction G (μ₁.prod μ₂)` of continuous
measure-preserving `G`-actions on standard Borel probability spaces. -/
noncomputable def MeasureAction.prod (T : MeasureAction G μ₁) (S : MeasureAction G μ₂) :
    MeasureAction G (μ₁.prod μ₂) :=
  MeasureAction.ofContinuousHom
    { toFun := fun g ↦ (T g).prod (S g)
      map_one' := by simp [MeasureAction.map_one]
      map_mul' := fun g h ↦ by simp [MeasureAction.map_mul] }
    (MeasureAlgebraAut.continuous_prod.comp (T.continuous.prodMk S.continuous))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MeasureAction.prod`. -/
theorem MeasureAction.prod_def (T : MeasureAction G μ₁) (S : MeasureAction G μ₂) (g : G) :
    T.prod S g = (T g).prod (S g) := rfl

@[simp, grind =]
theorem MeasureAction.prod_apply (T : MeasureAction G μ₁) (S : MeasureAction G μ₂) (g : G)
    (a : MeasureAlgebra (μ₁.prod μ₂)) :
    (T.prod S) g a = ((T g).prod (S g)) a := rfl

/-- The diagonal binary product of two `Γ`-mixing actions is `Γ`-mixing. -/
theorem IsGammaMixing.prod {Γ : Set G} {T : MeasureAction G μ₁} {S : MeasureAction G μ₂}
    (hT : IsGammaMixing Γ T) (hS : IsGammaMixing Γ S) :
    IsGammaMixing Γ (T.prod S) := by
  refine isGammaMixing_of_generateFrom_piSystem generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ hAB₁ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ hAB₂
  let a₁ := MeasureAlgebra.mk μ₁ A₁ hA₁
  let b₁ := MeasureAlgebra.mk μ₂ B₁ hB₁
  let a₂ := MeasureAlgebra.mk μ₁ A₂ hA₂
  let b₂ := MeasureAlgebra.mk μ₂ B₂ hB₂
  change Tendsto (fun g : G ↦ ((T.prod S) g (MeasureAlgebra.prodClass a₁ b₁) ⊓
    MeasureAlgebra.prodClass a₂ b₂).measure.toReal) (cocompact G ⊓ 𝓟 Γ)
    (𝓝 ((MeasureAlgebra.prodClass a₁ b₁).measure.toReal *
      (MeasureAlgebra.prodClass a₂ b₂).measure.toReal))
  have heq : (fun g : G ↦
      ((T.prod S) g (MeasureAlgebra.prodClass a₁ b₁) ⊓
        MeasureAlgebra.prodClass a₂ b₂).measure.toReal) =
      fun g : G ↦ (T g a₁ ⊓ a₂).measure.toReal * (S g b₁ ⊓ b₂).measure.toReal := by
    ext g
    rw [MeasureAction.prod_apply, MeasureAlgebraAut.prod_apply_prodClass,
      ← MeasureAlgebra.prodClass_inf, MeasureAlgebra.measure_prodClass, ENNReal.toReal_mul]
  have hlim : (MeasureAlgebra.prodClass a₁ b₁).measure.toReal *
      (MeasureAlgebra.prodClass a₂ b₂).measure.toReal =
      (a₁.measure.toReal * a₂.measure.toReal) * (b₁.measure.toReal * b₂.measure.toReal) := by
    rw [MeasureAlgebra.measure_prodClass, MeasureAlgebra.measure_prodClass, ENNReal.toReal_mul,
      ENNReal.toReal_mul]
    ring
  rw [heq, hlim]
  exact (hT a₁ a₂).mul (hS b₁ b₂)

/-- Diagonal binary product of two `Γ`-mixing `G`-actions in `MixingAction`. -/
noncomputable def MixingAction.prod {Γ : Set G} (T : MixingAction G Γ μ₁)
    (S : MixingAction G Γ μ₂) : MixingAction G Γ (μ₁.prod μ₂) :=
  ⟨T.1.prod S.1, T.2.prod S.2⟩

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MixingAction.prod`. -/
theorem MixingAction.prod_def {Γ : Set G} (T : MixingAction G Γ μ₁) (S : MixingAction G Γ μ₂) :
    T.prod S = ⟨T.1.prod S.1, T.2.prod S.2⟩ := rfl

@[simp, grind =]
theorem MixingAction.prod_apply {Γ : Set G} (T : MixingAction G Γ μ₁) (S : MixingAction G Γ μ₂)
    (g : G) :
    (T.prod S).1 g = (T.1 g).prod (S.1 g) := rfl

end BinaryProduct

section CountableProduct

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Diagonal countable product `MeasureAction.infinitePi T` of continuous measure-preserving
`G`-actions on `Measure.infinitePi (fun _ : ι ↦ μ)`. -/
noncomputable def MeasureAction.infinitePi (T : ι → MeasureAction G μ) :
    MeasureAction G (Measure.infinitePi (fun _ : ι ↦ μ)) :=
  MeasureAction.ofContinuousHom
    { toFun := fun g ↦ MeasureAlgebraAut.infinitePi (fun i ↦ T i g)
      map_one' := by simp [MeasureAction.map_one]
      map_mul' := fun g h ↦ by simp [MeasureAction.map_mul] }
    (MeasureAlgebraAut.continuous_infinitePi.comp
      (continuous_pi fun i ↦ (T i).continuous))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MeasureAction.infinitePi`. -/
theorem MeasureAction.infinitePi_def (T : ι → MeasureAction G μ) (g : G) :
    MeasureAction.infinitePi T g = MeasureAlgebraAut.infinitePi (fun i ↦ T i g) := rfl

@[simp, grind =]
theorem MeasureAction.infinitePi_apply (T : ι → MeasureAction G μ) (g : G)
    (a : MeasureAlgebra (Measure.infinitePi (fun _ : ι ↦ μ))) :
    MeasureAction.infinitePi T g a = MeasureAlgebraAut.infinitePi (fun i ↦ T i g) a := rfl

omit [Countable ι] [StandardBorelSpace Ω] in
private lemma measure_finset_inf_evalClass (F : Finset ι) (c : ι → MeasureAlgebra μ) :
    (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (c i)).measure.toReal =
      ∏ i ∈ F, (c i).measure.toReal := by
  classical
  have hrep : ∀ i : ι, ∃ C : Set Ω, ∃ hC : MeasurableSet C, MeasureAlgebra.mk μ C hC = c i :=
    fun i ↦ ⟨(Quotient.out (c i)).1, (Quotient.out (c i)).2, Quotient.out_eq (c i)⟩
  choose C hC hCmk using hrep
  have hinf_eq : (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (c i)) =
      MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((F : Set ι).pi C)
        (MeasurableSet.pi (Finset.countable_toSet F) fun i _ ↦ hC i) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.inf_empty, Finset.coe_empty, empty_pi, MeasureAlgebra.mk_univ]
    | insert j F hjF ih =>
      have hset : ((insert j F : Finset ι) : Set ι).pi C =
          (Function.eval j ⁻¹' C j) ∩ (F : Set ι).pi C := by
        ext x
        simp only [Finset.coe_insert, Set.mem_pi, mem_inter_iff, mem_preimage, Function.eval]
        exact ⟨fun h ↦ ⟨h j (Or.inl rfl), fun k hk ↦ h k (Or.inr hk)⟩,
          fun ⟨hj, hF⟩ k hk ↦ hk.elim (fun h ↦ h ▸ hj) (hF k)⟩
      rw [Finset.inf_insert, ih, ← hCmk j, MeasureAlgebra.evalClass_mk, ← MeasureAlgebra.mk_inter]
      congr 1
      exact hset.symm
  rw [hinf_eq, MeasureAlgebra.measure_mk, Measure.infinitePi_pi _ (fun i _ ↦ hC i),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hCmk i, MeasureAlgebra.measure_mk]

/-- The diagonal countable product of a family of `Γ`-mixing `G`-actions is `Γ`-mixing. -/
theorem IsGammaMixing.infinitePi {Γ : Set G} {T : ι → MeasureAction G μ}
    (hT : ∀ i : ι, IsGammaMixing Γ (T i)) :
    IsGammaMixing Γ (MeasureAction.infinitePi T) := by
  classical
  have hpi : IsPiSystem (squareCylinders fun _ : ι ↦ {s : Set Ω | MeasurableSet s}) :=
    isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ MeasurableSet.univ)
  refine isGammaMixing_of_generateFrom_piSystem generateFrom_squareCylinders.symm hpi ?_
  rintro _ ⟨s₁, t₁, ht₁, rfl⟩ hS₁ _ ⟨s₂, t₂, ht₂, rfl⟩ hS₂
  simp only [Set.mem_univ_pi, mem_ofPred_eq] at ht₁ ht₂
  let F : Finset ι := s₁ ∪ s₂
  have hcyl (s : Finset ι) (t : ι → Set Ω) (ht : ∀ i, MeasurableSet (t i)) (hsF : s ⊆ F)
      (hS : MeasurableSet ((s : Set ι).pi t)) :
      MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((s : Set ι).pi t) hS =
        F.inf fun i ↦ MeasureAlgebra.evalClass μ i
          (if i ∈ s then MeasureAlgebra.mk μ (t i) (ht i) else ⊤) := by
    let c : ι → MeasureAlgebra μ := fun i ↦
      if i ∈ s then MeasureAlgebra.mk μ (t i) (ht i) else ⊤
    have hinf : (s.inf fun i ↦ MeasureAlgebra.evalClass μ i (MeasureAlgebra.mk μ (t i) (ht i))) =
        F.inf fun i ↦ MeasureAlgebra.evalClass μ i (c i) := by
      refine le_antisymm (Finset.le_inf fun i _ ↦ ?_) (Finset.le_inf fun i his ↦ ?_)
      · dsimp only [c]; split_ifs with his
        · exact Finset.inf_le his
        · rw [MeasureAlgebra.evalClass_top]; exact le_top
      · have h := Finset.inf_le (f := fun j ↦ MeasureAlgebra.evalClass μ j (c j)) (hsF his)
        dsimp only [c] at h
        rwa [ite_eq_left_iff.mpr fun hn ↦ (hn his).elim] at h
    rw [← hinf]
    simpa only [MeasureAlgebraAut.infinitePi_one, MeasureAlgebraAut.one_apply] using
      MeasureAlgebraAut.infinitePi_apply_pi (fun _ : ι ↦ (1 : MeasureAlgebraAut μ)) s t ht
  let a : ι → MeasureAlgebra μ := fun i ↦
    if i ∈ s₁ then MeasureAlgebra.mk μ (t₁ i) (ht₁ i) else ⊤
  let b : ι → MeasureAlgebra μ := fun i ↦
    if i ∈ s₂ then MeasureAlgebra.mk μ (t₂ i) (ht₂ i) else ⊤
  rw [hcyl s₁ t₁ ht₁ Finset.subset_union_left hS₁,
    hcyl s₂ t₂ ht₂ Finset.subset_union_right hS₂]
  have hinf_distrib :
      ∀ (s : Finset ι) (u v : ι → MeasureAlgebra (Measure.infinitePi fun _ : ι ↦ μ)),
      (s.inf u) ⊓ (s.inf v) = s.inf fun i ↦ u i ⊓ v i := by
    intro s; induction s using Finset.induction_on with
    | empty => intro u v; simp
    | insert j s hjs ih => intro u v; simp only [Finset.inf_insert]; rw [← ih]; ac_rfl
  have heq : (fun g : G ↦
      (MeasureAction.infinitePi T g (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (a i)) ⊓
        (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (b i))).measure.toReal) =
      fun g : G ↦ ∏ i ∈ F, (T i g (a i) ⊓ b i).measure.toReal := by
    ext g
    rw [MeasureAction.infinitePi_apply, map_finset_inf]
    simp_rw [Function.comp_def, MeasureAlgebraAut.infinitePi_apply_evalClass]
    rw [hinf_distrib]
    simp_rw [← MeasureAlgebra.evalClass_inf]
    exact measure_finset_inf_evalClass F (fun i ↦ T i g (a i) ⊓ b i)
  have hlim : (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (a i)).measure.toReal *
      (F.inf fun i ↦ MeasureAlgebra.evalClass μ i (b i)).measure.toReal =
      ∏ i ∈ F, (a i).measure.toReal * (b i).measure.toReal := by
    rw [measure_finset_inf_evalClass, measure_finset_inf_evalClass, ← Finset.prod_mul_distrib]
  rw [heq, hlim]
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | insert j F hjF ih =>
    simp_rw [Finset.prod_insert hjF]
    exact (hT j (a j) (b j)).mul ih

/-- Diagonal countable product of a countable family of `Γ`-mixing `G`-actions. -/
noncomputable def MixingAction.infinitePi {Γ : Set G} (T : ι → MixingAction G Γ μ) :
    MixingAction G Γ (Measure.infinitePi (fun _ : ι ↦ μ)) :=
  ⟨MeasureAction.infinitePi (fun i ↦ (T i).1), IsGammaMixing.infinitePi fun i ↦ (T i).2⟩

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MixingAction.infinitePi`. -/
theorem MixingAction.infinitePi_def {Γ : Set G} (T : ι → MixingAction G Γ μ) :
    MixingAction.infinitePi T =
      ⟨MeasureAction.infinitePi (fun i ↦ (T i).1), IsGammaMixing.infinitePi fun i ↦ (T i).2⟩ := rfl

@[simp, grind =]
theorem MixingAction.infinitePi_apply {Γ : Set G} (T : ι → MixingAction G Γ μ) (g : G) :
    (MixingAction.infinitePi T).1 g = MeasureAlgebraAut.infinitePi (fun i ↦ (T i).1 g) := rfl

end CountableProduct

end DiagonalProducts

end Papers.arxiv_2412_12352
