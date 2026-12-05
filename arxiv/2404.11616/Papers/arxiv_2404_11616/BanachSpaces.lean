module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.AlmostAutomorphicProps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Banach Spaces `AA` and `AAA` and Periodic Bi-Almost Automorphic Remark

Formalization of the function-space and periodicity remarks from `arXiv:2404.11616v1`:

1. **Banach space `AA(𝕋, Y)`** (`main.tex:269–270`): closure operations,
   `AlmostAutomorphicSubmodule` inside `BoundedRdContinuous 𝕋 Y`, closedness and completeness
   (`CompleteSpace`) when `Y` is complete, plus a non-constant witness `Real.sin` on
   `TimeScale.real`.
2. **Banach space `AAA(𝕋^+, Y)`** (`main.tex:313–315`): `CrdZeroSubmodule`, `AAASpace` equipped
   with the decomposition norm `‖g‖ + ‖φ‖` under `IsTranslationInvariant 𝕋`, completeness
   (`CompleteSpace`), a non-constant witness on `TimeScale.real`, and a sharpness witness
   `remark_aaa_norm_not_well_defined_of_singleton` on `𝕋 = {0}`.
3. **Bi-almost automorphic periodic remark** (`main.tex:464–466`): joint continuity and
   `(T, T)`-periodicity (`T ≠ 0`) yield `IsBiAlmostAutomorphic 𝕋 H`, while separate `rd`-continuity
   alone fails (`remark_periodic_separate_rdContinuous_counterexample`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `main.tex` (remarks at lines 269–270, 313–315, and 464–466).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Set Metric TimeScale
open scoped Topology

/-! ### 1. The Banach Space `AA(𝕋, Y)` (`main.tex:269–270`) -/

section BanachAA

private lemma isRdContinuous_congr_on_aux {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (heq : ∀ t ∈ 𝕋, f t = g t) :
    𝕋.IsRdContinuous g := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_mem : t ∈ 𝕋 := (TimeScale.isRightDense_iff_forall_exists.mp ht).1
    have hlim := (hf.continuousWithinAt_of_isRightDense ht).tendsto
    rw [heq t ht_mem] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx)
  · obtain ⟨l, hl⟩ := hf.exists_tendsto_left_of_isLeftDense ht
    exact ⟨l, hl.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ heq x hx.1)⟩

/-- Congruence on `𝕋` for almost automorphy `IsAlmostAutomorphic 𝕋`. -/
theorem isAlmostAutomorphic_congr_on {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f g : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) (heq : ∀ t ∈ 𝕋, f t = g t) :
    IsAlmostAutomorphic 𝕋 g := by
  rw [isAlmostAutomorphic_iff] at hf ⊢
  refine ⟨isRdContinuous_congr_on_aux hf.1 heq, fun s hs ↦ ?_⟩
  obtain ⟨φ, fbar, hφ, hfwd, hbwd⟩ := hf.2 s hs
  refine ⟨φ, fbar, hφ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (hfwd t ht).congr fun n ↦ ?_
    exact heq _ (mem_translationPeriods.mp (hs (φ n)) t ht).1
  · rw [← heq t ht]
    exact hbwd t ht

/-- Any constant function on `𝕋` is almost automorphic. -/
theorem isAlmostAutomorphic_const (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y] (c : Y) :
    IsAlmostAutomorphic 𝕋 (fun _ : ℝ ↦ c) := by
  rw [isAlmostAutomorphic_iff]
  exact ⟨TimeScale.isRdContinuous_const 𝕋 c, fun _ _ ↦
    ⟨id, fun _ ↦ c, strictMono_id, fun _ _ ↦ tendsto_const_nhds,
      fun _ _ ↦ tendsto_const_nhds⟩⟩

/-- Zero function is almost automorphic on any time scale `𝕋`. -/
theorem isAlmostAutomorphic_zero (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y] [Zero Y] :
    IsAlmostAutomorphic 𝕋 (0 : ℝ → Y) :=
  isAlmostAutomorphic_const 𝕋 0

/-- Almost automorphic functions into a normed space are closed under negation. -/
theorem IsAlmostAutomorphic.neg {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    IsAlmostAutomorphic 𝕋 (-f) := by
  rw [isAlmostAutomorphic_iff] at hf ⊢
  refine ⟨hf.1.neg, fun s hs ↦ ?_⟩
  obtain ⟨φ, fbar, hφ, hfwd, hbwd⟩ := hf.2 s hs
  exact ⟨φ, -fbar, hφ, fun t ht ↦ (hfwd t ht).neg, fun t ht ↦ (hbwd t ht).neg⟩

/-- Almost automorphic functions into a normed space are closed under scalar multiplication. -/
theorem IsAlmostAutomorphic.smul {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (c : ℝ) {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    IsAlmostAutomorphic 𝕋 (fun t ↦ c • f t) := by
  rw [isAlmostAutomorphic_iff] at hf ⊢
  refine ⟨hf.1.const_smul c, fun s hs ↦ ?_⟩
  obtain ⟨φ, fbar, hφ, hfwd, hbwd⟩ := hf.2 s hs
  exact ⟨φ, (fun t ↦ c • fbar t), hφ, fun t ht ↦ (hfwd t ht).const_smul c,
    fun t ht ↦ (hbwd t ht).const_smul c⟩

/-- Almost automorphic functions into a normed group are closed under addition. -/
theorem IsAlmostAutomorphic.add {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {f g : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) (hg : IsAlmostAutomorphic 𝕋 g) :
    IsAlmostAutomorphic 𝕋 (fun t ↦ f t + g t) := by
  rw [isAlmostAutomorphic_iff] at hf hg ⊢
  refine ⟨hf.1.add hg.1, fun s hs ↦ ?_⟩
  obtain ⟨φ₁, fbar, hφ₁, hff, hfb⟩ := hf.2 s hs
  obtain ⟨φ₂, gbar, hφ₂, hgf, hgb⟩ := hg.2 (s ∘ φ₁) (fun n ↦ hs (φ₁ n))
  refine ⟨φ₁ ∘ φ₂, (fun t ↦ fbar t + gbar t), hφ₁.comp hφ₂, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hff t ht).comp hφ₂.tendsto_atTop).add (hgf t ht)
  · exact ((hfb t ht).comp hφ₂.tendsto_atTop).add (hgb t ht)

/-- Almost automorphic functions into a normed group are closed under subtraction. -/
theorem IsAlmostAutomorphic.sub {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {f g : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) (hg : IsAlmostAutomorphic 𝕋 g) :
    IsAlmostAutomorphic 𝕋 (fun t ↦ f t - g t) := by
  rw [show (fun t ↦ f t - g t) = fun t ↦ f t + (-g) t from funext fun _ ↦ sub_eq_add_neg _ _]
  exact hf.add hg.neg

private lemma isAlmostAutomorphic_diag_seq (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (u : ℕ → BoundedRdContinuous 𝕋 Y)
    (hu : ∀ k, IsAlmostAutomorphic 𝕋 (𝕋.extendZero (u k)))
    (s : ℕ → ℝ) (hs : ∀ n, s n ∈ translationPeriods 𝕋) :
    ∃ (diag : ℕ → ℕ) (ubar : ℕ → ℝ → Y), StrictMono diag ∧
      ∀ k,
        (∀ t ∈ 𝕋, Tendsto (fun n ↦ 𝕋.extendZero (u k) (t + s (diag n)))
          atTop (𝓝 (ubar k t))) ∧
        (∀ t ∈ 𝕋, Tendsto (fun n ↦ ubar k (t - s (diag n)))
          atTop (𝓝 (𝕋.extendZero (u k) t))) := by
  have h0 := (isAlmostAutomorphic_iff.mp (hu 0)).2 s hs
  have hstep : ∀ (k : ℕ) (ρ : ℕ → ℕ),
      ∃ (η : ℕ → ℕ) (ubar : ℝ → Y), StrictMono η ∧
        (∀ t ∈ 𝕋, Tendsto (fun n ↦ 𝕋.extendZero (u (k + 1)) (t + s (ρ (η n))))
          atTop (𝓝 (ubar t))) ∧
        (∀ t ∈ 𝕋, Tendsto (fun n ↦ ubar (t - s (ρ (η n))))
          atTop (𝓝 (𝕋.extendZero (u (k + 1)) t))) := fun k ρ ↦
    (isAlmostAutomorphic_iff.mp (hu (k + 1))).2 (s ∘ ρ) (fun n ↦ hs (ρ n))
  let init : (ℕ → ℕ) × (ℕ → ℕ) × (ℝ → Y) :=
    (Classical.choose h0, Classical.choose h0, Classical.choose (Classical.choose_spec h0))
  let next : ℕ → (ℕ → ℕ) × (ℕ → ℕ) × (ℝ → Y) → (ℕ → ℕ) × (ℕ → ℕ) × (ℝ → Y) := fun k acc ↦
    (acc.1 ∘ Classical.choose (hstep k acc.1),
      Classical.choose (hstep k acc.1),
      Classical.choose (Classical.choose_spec (hstep k acc.1)))
  let recData : ℕ → (ℕ → ℕ) × (ℕ → ℕ) × (ℝ → Y) := Nat.rec init next
  let ρ : ℕ → ℕ → ℕ := fun k ↦ (recData k).1
  let η : ℕ → ℕ → ℕ := fun k ↦ (recData k).2.1
  let ubar : ℕ → ℝ → Y := fun k ↦ (recData k).2.2
  have hρ_succ : ∀ k, ρ (k + 1) = ρ k ∘ η (k + 1) := fun _ ↦ rfl
  have hη_mono : ∀ k, StrictMono (η (k + 1)) := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (hstep k (ρ k)))).1
  have hρ_mono : ∀ k, StrictMono (ρ k) := by
    intro k
    induction k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).1
    | succ m ih => rw [hρ_succ m]; exact ih.comp (hη_mono m)
  have hρ_fwd : ∀ k, ∀ t ∈ 𝕋,
      Tendsto (fun n ↦ 𝕋.extendZero (u k) (t + s (ρ k n))) atTop (𝓝 (ubar k t)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).2.1
    | succ m => exact (Classical.choose_spec (Classical.choose_spec (hstep m (ρ m)))).2.1
  have hρ_bwd : ∀ k, ∀ t ∈ 𝕋,
      Tendsto (fun n ↦ ubar k (t - s (ρ k n))) atTop (𝓝 (𝕋.extendZero (u k) t)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec h0)).2.2
    | succ m => exact (Classical.choose_spec (Classical.choose_spec (hstep m (ρ m)))).2.2
  let tail : ℕ → ℕ → ℕ → ℕ := fun k ↦ Nat.rec id (fun m acc ↦ acc ∘ η (k + m + 1))
  have htail_eq : ∀ k m j, ρ (k + m) j = ρ k (tail k m j) := by
    intro k m
    induction m with
    | zero => intro j; rfl
    | succ m ih =>
      intro j
      change ρ (k + m + 1) j = ρ k (tail k m (η (k + m + 1) j))
      rw [hρ_succ (k + m)]
      exact ih (η (k + m + 1) j)
  have htail_ge : ∀ k m j, j ≤ tail k m j := by
    intro k m
    induction m with
    | zero => intro j; exact le_rfl
    | succ m ih =>
      intro j
      change j ≤ tail k m (η (k + m + 1) j)
      exact ((hη_mono (k + m)).id_le j).trans (ih (η (k + m + 1) j))
  let diag : ℕ → ℕ := fun n ↦ ρ n n
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change ρ n n < ρ (n + 1) (n + 1)
    rw [hρ_succ n]
    exact (hρ_mono n) (lt_of_lt_of_le (Nat.lt_succ_self n) ((hη_mono n).id_le (n + 1)))
  refine ⟨diag, ubar, hdiag_mono, fun k ↦ ?_⟩
  let idx : ℕ → ℕ := fun n ↦ if k ≤ n then tail k (n - k) n else 0
  have hidx_eq : ∀ n, k ≤ n → diag n = ρ k (idx n) := fun n hn ↦ by
    have hkn : k + (n - k) = n := Nat.add_sub_of_le hn
    dsimp [diag, idx]
    split_ifs
    rw [← htail_eq k (n - k) n, hkn]
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max k b, fun n hn ↦ ?_⟩
    have hk_le : k ≤ n := (le_max_left k b).trans hn
    dsimp [idx]
    split_ifs
    exact ((le_max_right k b).trans hn).trans (htail_ge k (n - k) n)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine ((hρ_fwd k t ht).comp hidx_top).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    dsimp only [Function.comp_apply]
    rw [hidx_eq n hn]
  · refine ((hρ_bwd k t ht).comp hidx_top).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    dsimp only [Function.comp_apply]
    rw [hidx_eq n hn]

/-- The real linear subspace `AA(𝕋, Y)` inside `BoundedRdContinuous 𝕋 Y`. -/
def AlmostAutomorphicSubmodule (𝕋 : TimeScale) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (BoundedRdContinuous 𝕋 Y) where
  carrier := {f | IsAlmostAutomorphic 𝕋 (𝕋.extendZero f)}
  zero_mem' := by
    refine isAlmostAutomorphic_congr_on (isAlmostAutomorphic_zero 𝕋) fun t ht ↦ ?_
    simp [ht]
  add_mem' {f g} hf hg := by
    refine isAlmostAutomorphic_congr_on (hf.add hg) fun t ht ↦ ?_
    simp [ht]
  smul_mem' c {f} hf := by
    refine isAlmostAutomorphic_congr_on (hf.smul c) fun t ht ↦ ?_
    simp [ht]

/-- Membership characterization for `AlmostAutomorphicSubmodule`. -/
@[simp]
theorem mem_almostAutomorphicSubmodule {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : BoundedRdContinuous 𝕋 Y} :
    f ∈ AlmostAutomorphicSubmodule 𝕋 Y ↔ IsAlmostAutomorphic 𝕋 (𝕋.extendZero f) :=
  Iff.rfl

/-- `AlmostAutomorphicSubmodule 𝕋 Y` is closed in the uniform supremum topology of
`BoundedRdContinuous 𝕋 Y` whenever `Y` is complete (`main.tex:269–270`). -/
theorem isClosed_almostAutomorphicSubmodule (𝕋 : TimeScale) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed (AlmostAutomorphicSubmodule 𝕋 Y : Set (BoundedRdContinuous 𝕋 Y)) := by
  refine IsSeqClosed.isClosed fun u f hu huf ↦ ?_
  change IsAlmostAutomorphic 𝕋 (𝕋.extendZero f)
  rw [isAlmostAutomorphic_iff]
  refine ⟨f.isRdContinuous, fun s hs ↦ ?_⟩
  obtain ⟨diag, ubar, hdiag_mono, hdiag_lim⟩ :=
    isAlmostAutomorphic_diag_seq 𝕋 u (fun k ↦ hu k) s hs
  have hshift : ∀ (t : ℝ) (n : ℕ), t ∈ 𝕋 → t + s (diag n) ∈ 𝕋 ∧ t - s (diag n) ∈ 𝕋 :=
    fun t n ht ↦ mem_translationPeriods.mp (hs (diag n)) t ht
  have hubar_cauchy_bd : ∀ t ∈ 𝕋, ∀ j k : ℕ, dist (ubar j t) (ubar k t) ≤ dist (u j) (u k) := by
    intro t ht j k
    have hlim_dist : Tendsto (fun n ↦ dist (𝕋.extendZero (u j) (t + s (diag n)))
        (𝕋.extendZero (u k) (t + s (diag n)))) atTop (𝓝 (dist (ubar j t) (ubar k t))) :=
      ((hdiag_lim j).1 t ht).dist ((hdiag_lim k).1 t ht)
    refine le_of_tendsto hlim_dist (Filter.Eventually.of_forall fun n ↦ ?_)
    have hmem := (hshift t n ht).1
    rw [extendZero_of_mem _ _ hmem, extendZero_of_mem _ _ hmem, dist_eq_norm]
    exact BoundedRdContinuous.norm_apply_sub_le_dist (u j) (u k) ⟨t + s (diag n), hmem⟩
  have hcauchy_u : CauchySeq u := huf.cauchySeq
  have hbar_exists : ∀ t : ℝ, ∃ y : Y, t ∈ 𝕋 → Tendsto (fun k ↦ ubar k t) atTop (𝓝 y) := by
    intro t
    by_cases ht : t ∈ 𝕋
    · have hct : CauchySeq (fun k ↦ ubar k t) := by
        rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy_u ε hε
        exact ⟨N, fun j hj k hk ↦ (hubar_cauchy_bd t ht j k).trans_lt (hN j hj k hk)⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hct
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun ht' ↦ absurd ht' ht⟩
  let fbar : ℝ → Y := fun t ↦ Classical.choose (hbar_exists t)
  have hfbar_lim : ∀ t ∈ 𝕋, Tendsto (fun k ↦ ubar k t) atTop (𝓝 (fbar t)) := fun t ht ↦
    Classical.choose_spec (hbar_exists t) ht
  have hfbar_unif : ∀ t ∈ 𝕋, ∀ k : ℕ, dist (fbar t) (ubar k t) ≤ dist f (u k) := by
    intro t ht k
    have hlim_l : Tendsto (fun j ↦ dist (ubar j t) (ubar k t)) atTop
        (𝓝 (dist (fbar t) (ubar k t))) :=
      (hfbar_lim t ht).dist tendsto_const_nhds
    have hlim_r : Tendsto (fun j ↦ dist (u j) (u k)) atTop (𝓝 (dist f (u k))) :=
      huf.dist tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.Eventually.of_forall fun j ↦ hubar_cauchy_bd t ht j k)
  refine ⟨diag, fbar, hdiag_mono, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk_all⟩ := Metric.tendsto_atTop.mp huf (ε / 3) (by positivity)
    have hk : dist (u k) f < ε / 3 := hk_all k le_rfl
    have hk_sym : dist f (u k) < ε / 3 := by simpa [dist_comm] using hk
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hdiag_lim k).1 t ht) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem := (hshift t n ht).1
    have h1 : dist (𝕋.extendZero f (t + s (diag n))) (𝕋.extendZero (u k) (t + s (diag n))) <
        ε / 3 := by
      rw [extendZero_of_mem _ _ hmem, extendZero_of_mem _ _ hmem, dist_eq_norm]
      exact (BoundedRdContinuous.norm_apply_sub_le_dist f (u k)
        ⟨t + s (diag n), hmem⟩).trans_lt hk_sym
    have h2 : dist (𝕋.extendZero (u k) (t + s (diag n))) (ubar k t) < ε / 3 := hN n hn
    have h3 : dist (ubar k t) (fbar t) < ε / 3 := by
      rw [dist_comm]
      exact (hfbar_unif t ht k).trans_lt hk_sym
    calc dist (𝕋.extendZero f (t + s (diag n))) (fbar t)
        ≤ dist (𝕋.extendZero f (t + s (diag n))) (𝕋.extendZero (u k) (t + s (diag n))) +
            dist (𝕋.extendZero (u k) (t + s (diag n))) (fbar t) := dist_triangle _ _ _
      _ ≤ dist (𝕋.extendZero f (t + s (diag n))) (𝕋.extendZero (u k) (t + s (diag n))) +
            (dist (𝕋.extendZero (u k) (t + s (diag n))) (ubar k t) +
              dist (ubar k t) (fbar t)) := add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk_all⟩ := Metric.tendsto_atTop.mp huf (ε / 3) (by positivity)
    have hk : dist (u k) f < ε / 3 := hk_all k le_rfl
    have hk_sym : dist f (u k) < ε / 3 := by simpa [dist_comm] using hk
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hdiag_lim k).2 t ht) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem := (hshift t n ht).2
    have h1 : dist (fbar (t - s (diag n))) (ubar k (t - s (diag n))) < ε / 3 :=
      (hfbar_unif _ hmem k).trans_lt hk_sym
    have h2 : dist (ubar k (t - s (diag n))) (𝕋.extendZero (u k) t) < ε / 3 := hN n hn
    have h3 : dist (𝕋.extendZero (u k) t) (𝕋.extendZero f t) < ε / 3 := by
      rw [extendZero_of_mem _ _ ht, extendZero_of_mem _ _ ht, dist_eq_norm]
      exact (BoundedRdContinuous.norm_apply_sub_le_dist (u k) f ⟨t, ht⟩).trans_lt hk
    calc dist (fbar (t - s (diag n))) (𝕋.extendZero f t)
        ≤ dist (fbar (t - s (diag n))) (ubar k (t - s (diag n))) +
            dist (ubar k (t - s (diag n))) (𝕋.extendZero f t) := dist_triangle _ _ _
      _ ≤ dist (fbar (t - s (diag n))) (ubar k (t - s (diag n))) +
            (dist (ubar k (t - s (diag n))) (𝕋.extendZero (u k) t) +
              dist (𝕋.extendZero (u k) t) (𝕋.extendZero f t)) :=
            add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring

/-- Under `[CompleteSpace Y]`, `AlmostAutomorphicSubmodule 𝕋 Y` equipped with the supremum norm
is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceAlmostAutomorphicSubmodule (𝕋 : TimeScale) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (AlmostAutomorphicSubmodule 𝕋 Y) :=
  (isClosed_almostAutomorphicSubmodule 𝕋 Y).completeSpace_coe

/-- Embed any `f : ℝ → Y` satisfying `IsAlmostAutomorphic 𝕋 f` into
`AlmostAutomorphicSubmodule 𝕋 Y` under the paper's standing time-scale conditions
`(0 : ℝ) ∈ 𝕋`, `IsSymmetricTimeScale 𝕋`, and `IsSemigroupTimeScale 𝕋`. -/
noncomputable def toAlmostAutomorphicSubmodule {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) :
    AlmostAutomorphicSubmodule 𝕋 Y :=
  let b : BoundedRdContinuous 𝕋 Y :=
    { toFun := fun t ↦ f t.1
      isRdContinuous' := isRdContinuous_congr_on_aux (isAlmostAutomorphic_iff.mp hf).1
        fun t ht ↦ (𝕋.extendZero_of_mem (fun s : 𝕋 ↦ f s.1) ht).symm
      bounded' := by
        obtain ⟨C, _, hC⟩ := isAlmostAutomorphic_exists_bound h0 hsym hsemi hf
        exact ⟨C, fun t ↦ hC t.1 t.2⟩ }
  ⟨b, isAlmostAutomorphic_congr_on hf fun t ht ↦ (𝕋.extendZero_of_mem b ht).symm⟩

/-- Pointwise evaluation of `toAlmostAutomorphicSubmodule`. -/
@[simp]
theorem toAlmostAutomorphicSubmodule_apply {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hf : IsAlmostAutomorphic 𝕋 f) (t : 𝕋) :
    (toAlmostAutomorphicSubmodule h0 hsym hsemi hf).1 t = f t.1 := by
  rw [toAlmostAutomorphicSubmodule]
  rfl

private lemma isAlmostAutomorphic_sin_real : IsAlmostAutomorphic TimeScale.real Real.sin := by
  rw [isAlmostAutomorphic_iff]
  refine ⟨TimeScale.continuousOn_isRdContinuous Real.continuous_sin.continuousOn, fun s _ ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ 2 * Real.pi * Int.fract (s n / (2 * Real.pi))
  have hr_mem : ∀ n, r n ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun n ↦
    ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
      mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩
  obtain ⟨r₀, _, φ, hφ, hlim⟩ :=
    (CompactIccSpace.isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).tendsto_subseq hr_mem
  have hdecomp : ∀ n, s (φ n) = (⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n) := by
    intro n
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hfl := Int.floor_add_fract (s (φ n) / (2 * Real.pi))
    calc s (φ n) = (s (φ n) / (2 * Real.pi)) * (2 * Real.pi) := (div_mul_cancel₀ _ h2pi).symm
      _ = ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) + Int.fract (s (φ n) / (2 * Real.pi))) *
          (2 * Real.pi) := by rw [hfl]
      _ = (⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n) := by dsimp [r]; ring
  refine ⟨φ, (fun t ↦ Real.sin (t + r₀)), hφ, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hcongr : (fun n ↦ Real.sin (t + s (φ n))) = fun n ↦ Real.sin (t + r (φ n)) := by
      ext n
      rw [hdecomp n, show t + ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) =
        (t + r (φ n)) + (⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    rw [hcongr]
    exact (Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt.tendsto.comp
      hlim
  · have hcongr : (fun n ↦ Real.sin (t - s (φ n) + r₀)) =
        fun n ↦ Real.sin (t - r (φ n) + r₀) := by
      ext n
      rw [hdecomp n, show t - ((⌊s (φ n) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + r (φ n)) + r₀ =
        (t - r (φ n) + r₀) + ((-⌊s (φ n) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi]
    rw [hcongr]
    have hlim_sub : Tendsto (fun n ↦ Real.sin (t - r (φ n) + r₀)) atTop
        (𝓝 (Real.sin (t - r₀ + r₀))) :=
      (Real.continuous_sin.comp
        ((continuous_const.sub continuous_id).add continuous_const)).continuousAt.tendsto.comp
        hlim
    rwa [sub_add_cancel] at hlim_sub

/-- Non-constant inhabitant witness `Real.sin ∈ AA(ℝ, ℝ)` inside `AlmostAutomorphicSubmodule`. -/
theorem exists_nonconstant_almostAutomorphicSubmodule_real :
    ∃ f : AlmostAutomorphicSubmodule TimeScale.real ℝ,
      f ≠ 0 ∧ f.1 ⟨0, TimeScale.mem_real 0⟩ ≠
        f.1 ⟨Real.pi / 2, TimeScale.mem_real (Real.pi / 2)⟩ :=
  ⟨toAlmostAutomorphicSubmodule (TimeScale.mem_real 0)
      (isSymmetricTimeScale_iff.mpr fun _ _ ↦ TimeScale.mem_real _)
      (isSemigroupTimeScale_iff.mpr fun _ _ _ _ _ ↦ TimeScale.mem_real _)
      isAlmostAutomorphic_sin_real,
    fun h0 ↦ by
      have hval := congrArg (fun g : AlmostAutomorphicSubmodule TimeScale.real ℝ ↦
        g.1 ⟨Real.pi / 2, TimeScale.mem_real (Real.pi / 2)⟩) h0
      simp at hval,
    by simp⟩

end BanachAA

/-! ### 2. The Banach Space `AAA(𝕋^+, Y)` (`main.tex:313–315`) -/

section BanachAAA

private lemma isCrdZero_exists_bound_nonneg {𝕋 : TimeScale}
    (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty)
    {Y : Type*} [NormedAddCommGroup Y] {φ : ℝ → Y} (hφ : IsCrdZero 𝕋 φ) :
    ∃ C : ℝ, ∀ t : 𝕋.nonneg hne, ‖φ t.1‖ ≤ C := by
  rw [isCrdZero_iff] at hφ
  obtain ⟨hφ_rd, hφ_lim⟩ := hφ hne
  have hev : ∀ᶠ s in atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0), ‖φ s‖ < 1 := by
    have ht := Metric.tendsto_nhds.mp hφ_lim 1 zero_lt_one
    filter_upwards [ht] with s hs
    simpa [Real.dist_eq, abs_norm] using hs
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_inf_principal.mp hev)
  have ⟨t₀, ht₀⟩ := hne
  let R : ℝ := max M t₀
  have hnonneg_closed : IsClosed (𝕋.nonneg hne : Set ℝ) := by
    rw [TimeScale.nonneg_def]
    exact 𝕋.isClosed.inter isClosed_Ici
  have hnonneg_ne : (𝕋.nonneg hne : Set ℝ).Nonempty := ⟨t₀, ht₀⟩
  have hnonneg_bddBelow : BddBelow (𝕋.nonneg hne : Set ℝ) :=
    ⟨0, fun _ hx ↦ (TimeScale.mem_nonneg.mp hx).2⟩
  let a : ℝ := sInf (𝕋.nonneg hne : Set ℝ)
  have ha_mem : a ∈ 𝕋.nonneg hne := hnonneg_closed.csInf_mem hnonneg_ne hnonneg_bddBelow
  let S_R : Set ℝ := (𝕋.nonneg hne : Set ℝ) ∩ Set.Iic R
  have hSR_closed : IsClosed S_R := hnonneg_closed.inter isClosed_Iic
  have hSR_ne : S_R.Nonempty := ⟨t₀, ht₀, le_max_right M t₀⟩
  have hSR_bddAbove : BddAbove S_R := ⟨R, fun _ hx ↦ hx.2⟩
  let b : ℝ := sSup S_R
  have hb_SR : b ∈ S_R := hSR_closed.csSup_mem hSR_ne hSR_bddAbove
  have hb_mem : b ∈ 𝕋.nonneg hne := hb_SR.1
  obtain ⟨C₀, hC₀⟩ := hφ_rd.exists_bound_on_Icc ha_mem hb_mem
  refine ⟨max C₀ 1, fun t ↦ ?_⟩
  by_cases htR : t.1 ≤ R
  · have ht_Icc : t.1 ∈ (𝕋.nonneg hne).Icc a b :=
      TimeScale.mem_Icc.mpr ⟨csInf_le hnonneg_bddBelow t.2, le_csSup hSR_bddAbove ⟨t.2, htR⟩, t.2⟩
    exact (hC₀ t.1 ht_Icc).trans (le_max_left _ _)
  · have hMt : M ≤ t.1 := (le_max_left M t₀).trans (lt_of_not_ge htR).le
    exact ((hM t.1 hMt t.2).le).trans (le_max_right _ _)

/-- The closed submodule `C_{rd_0}(𝕋^+, Y)` inside `BoundedRdContinuous (𝕋.nonneg hne) Y`. -/
def CrdZeroSubmodule (𝕋 : TimeScale) (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (BoundedRdContinuous (𝕋.nonneg hne) Y) where
  carrier := {φ | Tendsto (fun s ↦ ‖(𝕋.nonneg hne).extendZero φ s‖)
    (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)}
  zero_mem' := by
    have hcongr : ∀ s ∈ (𝕋 : Set ℝ) ∩ Set.Ici 0,
        ‖(𝕋.nonneg hne).extendZero (0 : BoundedRdContinuous (𝕋.nonneg hne) Y) s‖ = 0 := by
      intro s hs
      rw [extendZero_of_mem _ _ (TimeScale.mem_nonneg.mpr hs), BoundedRdContinuous.zero_apply,
        norm_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
    exact (hcongr s hs).symm
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h₁.add h₂) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
    have hs' : s ∈ 𝕋.nonneg hne := TimeScale.mem_nonneg.mpr hs
    rw [extendZero_of_mem _ _ hs', extendZero_of_mem _ _ hs', extendZero_of_mem _ _ hs',
      BoundedRdContinuous.add_apply]
    exact norm_add_le _ _
  smul_mem' c {φ} hφ := by
    have hmul : Tendsto (fun s ↦ ‖c‖ * ‖(𝕋.nonneg hne).extendZero φ s‖)
        (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 (‖c‖ * 0)) := tendsto_const_nhds.mul hφ
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
    have hs' : s ∈ 𝕋.nonneg hne := TimeScale.mem_nonneg.mpr hs
    rw [extendZero_of_mem _ _ hs', extendZero_of_mem _ _ hs', BoundedRdContinuous.smul_apply,
      norm_smul]

/-- Membership characterization for `CrdZeroSubmodule`. -/
@[simp]
theorem mem_crdZeroSubmodule {𝕋 : TimeScale} {hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : BoundedRdContinuous (𝕋.nonneg hne) Y} :
    φ ∈ CrdZeroSubmodule 𝕋 hne Y ↔
      Tendsto (fun s ↦ ‖(𝕋.nonneg hne).extendZero φ s‖)
        (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) :=
  Iff.rfl

/-- `φ ∈ CrdZeroSubmodule 𝕋 hne Y` if and only if its zero extension satisfies `IsCrdZero 𝕋`. -/
theorem mem_crdZeroSubmodule_iff_isCrdZero {𝕋 : TimeScale}
    {hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : BoundedRdContinuous (𝕋.nonneg hne) Y} :
    φ ∈ CrdZeroSubmodule 𝕋 hne Y ↔ IsCrdZero 𝕋 ((𝕋.nonneg hne).extendZero φ) := by
  rw [mem_crdZeroSubmodule, isCrdZero_iff]
  refine ⟨fun hlim hne' ↦ ?_, fun h ↦ (h hne).2⟩
  obtain rfl : hne' = hne := Subsingleton.elim _ _
  exact ⟨φ.isRdContinuous, hlim⟩

/-- `CrdZeroSubmodule 𝕋 hne Y` is closed in `BoundedRdContinuous (𝕋.nonneg hne) Y`. -/
theorem isClosed_crdZeroSubmodule (𝕋 : TimeScale)
    (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsClosed (CrdZeroSubmodule 𝕋 hne Y : Set (BoundedRdContinuous (𝕋.nonneg hne) Y)) := by
  refine IsSeqClosed.isClosed fun u φ hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_crdZeroSubmodule, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN_all⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  have hN : dist (u N) φ < ε / 2 := hN_all N le_rfl
  have hev_u : ∀ᶠ s in atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0),
      ‖(𝕋.nonneg hne).extendZero (u N) s‖ < ε / 2 := by
    have ht := Metric.tendsto_nhds.mp (hu N) (ε / 2) (half_pos hε)
    filter_upwards [ht] with s hs
    simpa [Real.dist_eq, abs_norm] using hs
  filter_upwards [hev_u, mem_inf_of_right (mem_principal_self _)] with s hs_u hs_mem
  have hs' : s ∈ 𝕋.nonneg hne := TimeScale.mem_nonneg.mpr hs_mem
  have hdiff : ‖(𝕋.nonneg hne).extendZero φ s - (𝕋.nonneg hne).extendZero (u N) s‖ < ε / 2 := by
    rw [extendZero_of_mem _ _ hs', extendZero_of_mem _ _ hs']
    rw [dist_comm] at hN
    exact (BoundedRdContinuous.norm_apply_sub_le_dist φ (u N) ⟨s, hs'⟩).trans_lt hN
  have hnorm : ‖(𝕋.nonneg hne).extendZero φ s‖ < ε := calc
    ‖(𝕋.nonneg hne).extendZero φ s‖
        ≤ ‖(𝕋.nonneg hne).extendZero φ s - (𝕋.nonneg hne).extendZero (u N) s‖ +
            ‖(𝕋.nonneg hne).extendZero (u N) s‖ := norm_le_norm_sub_add _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hs_u
    _ = ε := add_halves ε
  simpa [Real.dist_eq, abs_norm] using hnorm

/-- Under `[CompleteSpace Y]`, `CrdZeroSubmodule 𝕋 hne Y` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceCrdZeroSubmodule (𝕋 : TimeScale)
    (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (CrdZeroSubmodule 𝕋 hne Y) :=
  (isClosed_crdZeroSubmodule 𝕋 hne Y).completeSpace_coe

/-- The Banach space `AAA(𝕋^+, Y)` of asymptotically almost automorphic functions `f : 𝕋^+ → Y`
with decomposition `f = g + φ` (`g ∈ AA(𝕋, Y)`, `φ ∈ C_{rd_0}(𝕋^+, Y)`) (`main.tex:313–315`),
for a translation-invariant time scale `𝕋` ensuring uniqueness of the decomposition. -/
structure AAASpace (𝕋 : TimeScale) (h𝕋 : IsTranslationInvariant 𝕋)
    (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The underlying function on `𝕋^+`. -/
  toFun : 𝕋.nonneg hne → Y
  /-- Existence of an `AA + C_{rd_0}` decomposition on `𝕋^+`. -/
  exists_decomp' : ∃ (g : AlmostAutomorphicSubmodule 𝕋 Y) (φ : CrdZeroSubmodule 𝕋 hne Y),
    ∀ t : 𝕋.nonneg hne,
      toFun t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t

namespace AAASpace

section

variable {𝕋 : TimeScale} {h𝕋 : IsTranslationInvariant 𝕋}
  {hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty} {Y : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance instFunLike : FunLike (AAASpace 𝕋 h𝕋 hne Y) (𝕋.nonneg hne) Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : AAASpace 𝕋 h𝕋 hne Y} (h : ∀ t : 𝕋.nonneg hne, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Construct an element of `AAASpace 𝕋 h𝕋 hne Y` from `g ∈ AA(𝕋, Y)` and
`φ ∈ C_{rd_0}(𝕋^+, Y)`. -/
def ofDecomp (g : AlmostAutomorphicSubmodule 𝕋 Y) (φ : CrdZeroSubmodule 𝕋 hne Y) :
    AAASpace 𝕋 h𝕋 hne Y where
  toFun t := g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t
  exists_decomp' := ⟨g, φ, fun _ ↦ rfl⟩

@[simp]
theorem ofDecomp_apply (g : AlmostAutomorphicSubmodule 𝕋 Y) (φ : CrdZeroSubmodule 𝕋 hne Y)
    (t : 𝕋.nonneg hne) :
    ofDecomp (h𝕋 := h𝕋) g φ t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t := by
  rw [ofDecomp]
  rfl

instance instZero : Zero (AAASpace 𝕋 h𝕋 hne Y) where
  zero :=
    { toFun := 0
      exists_decomp' := ⟨0, 0, fun _ ↦ by simp⟩ }

theorem coe_zero : ((0 : AAASpace 𝕋 h𝕋 hne Y) : 𝕋.nonneg hne → Y) = 0 := rfl

@[simp]
theorem zero_apply (t : 𝕋.nonneg hne) : (0 : AAASpace 𝕋 h𝕋 hne Y) t = 0 := rfl

instance instAdd : Add (AAASpace 𝕋 h𝕋 hne Y) where
  add f₁ f₂ :=
    { toFun := f₁ + f₂
      exists_decomp' := by
        obtain ⟨g₁, φ₁, h₁⟩ := f₁.exists_decomp'
        obtain ⟨g₂, φ₂, h₂⟩ := f₂.exists_decomp'
        refine ⟨g₁ + g₂, φ₁ + φ₂, fun t ↦ ?_⟩
        change f₁ t + f₂ t = _
        have e₁ : f₁ t = g₁.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ₁.1 t := h₁ t
        have e₂ : f₂ t = g₂.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ₂.1 t := h₂ t
        rw [e₁, e₂]
        simp only [Submodule.coe_add, BoundedRdContinuous.add_apply]
        abel }

theorem coe_add (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) :
    ((f₁ + f₂ : AAASpace 𝕋 h𝕋 hne Y) : 𝕋.nonneg hne → Y) = f₁ + f₂ := rfl

@[simp]
theorem add_apply (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) (t : 𝕋.nonneg hne) :
    (f₁ + f₂) t = f₁ t + f₂ t := rfl

instance instNeg : Neg (AAASpace 𝕋 h𝕋 hne Y) where
  neg f :=
    { toFun := -f
      exists_decomp' := by
        obtain ⟨g, φ, h⟩ := f.exists_decomp'
        refine ⟨-g, -φ, fun t ↦ ?_⟩
        change -f t = _
        have e : f t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t := h t
        rw [e]
        simp only [Submodule.coe_neg, BoundedRdContinuous.neg_apply]
        abel }

theorem coe_neg (f : AAASpace 𝕋 h𝕋 hne Y) :
    ((-f : AAASpace 𝕋 h𝕋 hne Y) : 𝕋.nonneg hne → Y) = -f := rfl

@[simp]
theorem neg_apply (f : AAASpace 𝕋 h𝕋 hne Y) (t : 𝕋.nonneg hne) : (-f) t = -f t := rfl

instance instSub : Sub (AAASpace 𝕋 h𝕋 hne Y) where
  sub f₁ f₂ :=
    { toFun := f₁ - f₂
      exists_decomp' := by
        obtain ⟨g₁, φ₁, h₁⟩ := f₁.exists_decomp'
        obtain ⟨g₂, φ₂, h₂⟩ := f₂.exists_decomp'
        refine ⟨g₁ - g₂, φ₁ - φ₂, fun t ↦ ?_⟩
        change f₁ t - f₂ t = _
        have e₁ : f₁ t = g₁.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ₁.1 t := h₁ t
        have e₂ : f₂ t = g₂.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ₂.1 t := h₂ t
        rw [e₁, e₂]
        simp only [Submodule.coe_sub, BoundedRdContinuous.sub_apply]
        abel }

theorem coe_sub (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) :
    ((f₁ - f₂ : AAASpace 𝕋 h𝕋 hne Y) : 𝕋.nonneg hne → Y) = f₁ - f₂ := rfl

@[simp]
theorem sub_apply (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) (t : 𝕋.nonneg hne) :
    (f₁ - f₂) t = f₁ t - f₂ t := rfl

instance instNSMul : SMul ℕ (AAASpace 𝕋 h𝕋 hne Y) where
  smul n f :=
    { toFun := n • (f : 𝕋.nonneg hne → Y)
      exists_decomp' := by
        obtain ⟨g, φ, h⟩ := f.exists_decomp'
        refine ⟨(n : ℝ) • g, (n : ℝ) • φ, fun t ↦ ?_⟩
        change n • f t = _
        have e : f t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t := h t
        rw [e]
        simp only [SetLike.val_smul, BoundedRdContinuous.smul_apply, smul_add]
        norm_cast }

instance instZSMul : SMul ℤ (AAASpace 𝕋 h𝕋 hne Y) where
  smul n f :=
    { toFun := n • (f : 𝕋.nonneg hne → Y)
      exists_decomp' := by
        obtain ⟨g, φ, h⟩ := f.exists_decomp'
        refine ⟨(n : ℝ) • g, (n : ℝ) • φ, fun t ↦ ?_⟩
        change n • f t = _
        have e : f t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t := h t
        rw [e]
        simp only [SetLike.val_smul, BoundedRdContinuous.smul_apply, smul_add]
        norm_cast }

instance instAddCommGroup : AddCommGroup (AAASpace 𝕋 h𝕋 hne Y) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMul : SMul ℝ (AAASpace 𝕋 h𝕋 hne Y) where
  smul c f :=
    { toFun := c • (f : 𝕋.nonneg hne → Y)
      exists_decomp' := by
        obtain ⟨g, φ, h⟩ := f.exists_decomp'
        refine ⟨c • g, c • φ, fun t ↦ ?_⟩
        change c • f t = _
        have e : f t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t := h t
        rw [e]
        simp only [SetLike.val_smul, BoundedRdContinuous.smul_apply, smul_add] }

theorem coe_smul (c : ℝ) (f : AAASpace 𝕋 h𝕋 hne Y) :
    ((c • f : AAASpace 𝕋 h𝕋 hne Y) : 𝕋.nonneg hne → Y) = c • (f : 𝕋.nonneg hne → Y) := rfl

@[simp]
theorem smul_apply (c : ℝ) (f : AAASpace 𝕋 h𝕋 hne Y) (t : 𝕋.nonneg hne) :
    (c • f) t = c • f t := rfl

instance instModule : Module ℝ (AAASpace 𝕋 h𝕋 hne Y) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f ↦ (f : 𝕋.nonneg hne → Y)
      map_zero' := coe_zero
      map_add' := coe_add }
    coe_smul

/-- Canonical principal `AA(𝕋, Y)` component of `f : AAASpace 𝕋 h𝕋 hne Y`. -/
noncomputable def principal (f : AAASpace 𝕋 h𝕋 hne Y) : AlmostAutomorphicSubmodule 𝕋 Y :=
  Classical.choose f.exists_decomp'

/-- Canonical corrective `C_{rd_0}(𝕋^+, Y)` component of `f : AAASpace 𝕋 h𝕋 hne Y`. -/
noncomputable def corrective (f : AAASpace 𝕋 h𝕋 hne Y) : CrdZeroSubmodule 𝕋 hne Y :=
  Classical.choose (Classical.choose_spec f.exists_decomp')

theorem decomp_apply (f : AAASpace 𝕋 h𝕋 hne Y) (t : 𝕋.nonneg hne) :
    f t = f.principal.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + f.corrective.1 t :=
  Classical.choose_spec (Classical.choose_spec f.exists_decomp') t

theorem decomp_unique {f : AAASpace 𝕋 h𝕋 hne Y}
    {g : AlmostAutomorphicSubmodule 𝕋 Y} {φ : CrdZeroSubmodule 𝕋 hne Y}
    (h : ∀ t : 𝕋.nonneg hne,
      f t = g.1 ⟨t.1, (TimeScale.mem_nonneg.mp t.2).1⟩ + φ.1 t) :
    g = f.principal ∧ φ = f.corrective := by
  have huniq := aaa_decomposition_unique h𝕋 (mem_almostAutomorphicSubmodule.mp g.2)
    (mem_almostAutomorphicSubmodule.mp f.principal.2)
    (mem_crdZeroSubmodule_iff_isCrdZero.mp φ.2)
    (mem_crdZeroSubmodule_iff_isCrdZero.mp f.corrective.2)
    fun s hs hs0 ↦ by
      have hs' : s ∈ 𝕋.nonneg hne := TimeScale.mem_nonneg.mpr ⟨hs, hs0⟩
      rw [extendZero_of_mem _ _ hs, extendZero_of_mem _ _ hs,
        extendZero_of_mem _ _ hs', extendZero_of_mem _ _ hs']
      exact (h ⟨s, hs'⟩).symm.trans (f.decomp_apply ⟨s, hs'⟩)
  refine ⟨Subtype.ext (BoundedRdContinuous.ext fun t ↦ ?_),
    Subtype.ext (BoundedRdContinuous.ext fun t ↦ ?_)⟩
  · have ht := huniq.1 t.1 t.2
    rwa [extendZero_of_mem _ _ t.2, extendZero_of_mem _ _ t.2] at ht
  · have ht' := TimeScale.mem_nonneg.mp t.2
    have ht := huniq.2 t.1 ht'.1 ht'.2
    rwa [extendZero_of_mem _ _ t.2, extendZero_of_mem _ _ t.2] at ht

theorem principal_ofDecomp (g : AlmostAutomorphicSubmodule 𝕋 Y)
    (φ : CrdZeroSubmodule 𝕋 hne Y) :
    (ofDecomp (h𝕋 := h𝕋) g φ).principal = g :=
  (decomp_unique (f := ofDecomp (h𝕋 := h𝕋) g φ) (g := g) (φ := φ)
    fun t ↦ ofDecomp_apply g φ t).1.symm

theorem corrective_ofDecomp (g : AlmostAutomorphicSubmodule 𝕋 Y)
    (φ : CrdZeroSubmodule 𝕋 hne Y) :
    (ofDecomp (h𝕋 := h𝕋) g φ).corrective = φ :=
  (decomp_unique (f := ofDecomp (h𝕋 := h𝕋) g φ) (g := g) (φ := φ)
    fun t ↦ ofDecomp_apply g φ t).2.symm

theorem principal_zero :
    (0 : AAASpace 𝕋 h𝕋 hne Y).principal = 0 :=
  (decomp_unique (f := (0 : AAASpace 𝕋 h𝕋 hne Y)) (g := 0) (φ := 0)
    fun _ ↦ by simp).1.symm

theorem corrective_zero :
    (0 : AAASpace 𝕋 h𝕋 hne Y).corrective = 0 :=
  (decomp_unique (f := (0 : AAASpace 𝕋 h𝕋 hne Y)) (g := 0) (φ := 0)
    fun _ ↦ by simp).2.symm

theorem principal_add (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) :
    (f₁ + f₂).principal = f₁.principal + f₂.principal :=
  (decomp_unique (f := f₁ + f₂) (g := f₁.principal + f₂.principal)
      (φ := f₁.corrective + f₂.corrective) fun t ↦ by
    rw [add_apply, f₁.decomp_apply t, f₂.decomp_apply t]
    simp only [Submodule.coe_add, BoundedRdContinuous.add_apply]
    abel).1.symm

theorem corrective_add (f₁ f₂ : AAASpace 𝕋 h𝕋 hne Y) :
    (f₁ + f₂).corrective = f₁.corrective + f₂.corrective :=
  (decomp_unique (f := f₁ + f₂) (g := f₁.principal + f₂.principal)
      (φ := f₁.corrective + f₂.corrective) fun t ↦ by
    rw [add_apply, f₁.decomp_apply t, f₂.decomp_apply t]
    simp only [Submodule.coe_add, BoundedRdContinuous.add_apply]
    abel).2.symm

theorem principal_neg (f : AAASpace 𝕋 h𝕋 hne Y) :
    (-f).principal = -f.principal :=
  (decomp_unique (f := -f) (g := -f.principal) (φ := -f.corrective) fun t ↦ by
    rw [neg_apply, f.decomp_apply t]
    simp only [Submodule.coe_neg, BoundedRdContinuous.neg_apply]
    abel).1.symm

theorem corrective_neg (f : AAASpace 𝕋 h𝕋 hne Y) :
    (-f).corrective = -f.corrective :=
  (decomp_unique (f := -f) (g := -f.principal) (φ := -f.corrective) fun t ↦ by
    rw [neg_apply, f.decomp_apply t]
    simp only [Submodule.coe_neg, BoundedRdContinuous.neg_apply]
    abel).2.symm

theorem principal_smul (c : ℝ) (f : AAASpace 𝕋 h𝕋 hne Y) :
    (c • f).principal = c • f.principal :=
  (decomp_unique (f := c • f) (g := c • f.principal) (φ := c • f.corrective) fun t ↦ by
    rw [smul_apply, f.decomp_apply t]
    simp only [SetLike.val_smul, BoundedRdContinuous.smul_apply, smul_add]).1.symm

theorem corrective_smul (c : ℝ) (f : AAASpace 𝕋 h𝕋 hne Y) :
    (c • f).corrective = c • f.corrective :=
  (decomp_unique (f := c • f) (g := c • f.principal) (φ := c • f.corrective) fun t ↦ by
    rw [smul_apply, f.decomp_apply t]
    simp only [SetLike.val_smul, BoundedRdContinuous.smul_apply, smul_add]).2.symm

/-- Decomposition norm `‖f‖ = ‖principal f‖ + ‖corrective f‖` on `AAASpace 𝕋 h𝕋 hne Y`
(`main.tex:314`). -/
noncomputable instance instNorm : Norm (AAASpace 𝕋 h𝕋 hne Y) where
  norm f := ‖f.principal‖ + ‖f.corrective‖

theorem norm_def (f : AAASpace 𝕋 h𝕋 hne Y) :
    ‖f‖ = ‖f.principal‖ + ‖f.corrective‖ := rfl

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (AAASpace 𝕋 h𝕋 hne Y) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, principal_zero, corrective_zero, norm_zero, norm_zero, add_zero]
      add_le' := fun f₁ f₂ ↦ by
        rw [norm_def, norm_def, norm_def, principal_add, corrective_add]
        exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq (by ring)
      neg' := fun f ↦ by
        rw [norm_def, norm_def, principal_neg, corrective_neg, norm_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def] at hf
        have hgp : ‖f.principal‖ = 0 := by
          linarith [norm_nonneg f.principal, norm_nonneg f.corrective]
        have hφp : ‖f.corrective‖ = 0 := by
          linarith [norm_nonneg f.principal, norm_nonneg f.corrective]
        ext t
        rw [f.decomp_apply t, norm_eq_zero.mp hgp, norm_eq_zero.mp hφp]
        simp }

instance instNormedSpace : NormedSpace ℝ (AAASpace 𝕋 h𝕋 hne Y) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, principal_smul, corrective_smul, norm_smul, norm_smul]
    linarith

/-- `(AAA(𝕋^+, Y), ‖·‖)` is a Banach space (`CompleteSpace`) under `IsTranslationInvariant 𝕋`
and `[CompleteSpace Y]` (`main.tex:313–315`). -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (AAASpace 𝕋 h𝕋 hne Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcp : CauchySeq (fun n ↦ (u n).principal) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [dist_eq_norm, norm_def, show (u m - u n).principal = (u m).principal - (u n).principal by
      rw [sub_eq_add_neg, principal_add, principal_neg, ← sub_eq_add_neg]] at hlt
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hlt
  have hcc : CauchySeq (fun n ↦ (u n).corrective) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [dist_eq_norm, norm_def,
      show (u m - u n).corrective = (u m).corrective - (u n).corrective by
        rw [sub_eq_add_neg, corrective_add, corrective_neg, ← sub_eq_add_neg]] at hlt
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hlt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcp
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hcc
  refine ⟨ofDecomp g φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hφ (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, sub_eq_add_neg, principal_add, principal_neg,
    corrective_add, corrective_neg, principal_ofDecomp,
    corrective_ofDecomp, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have h1 : ‖(u n).principal - g‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : ‖(u n).corrective - φ‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn)
  linarith

/-- Canonical `Nonempty` witness for `𝕋 ∩ [0, ∞)` when `(0 : ℝ) ∈ 𝕋`. -/
theorem nonneg_nonempty_of_zero_mem {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋) :
    ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty :=
  ⟨0, h0, Set.mem_Ici.mpr le_rfl⟩

/-- Embed any `f : ℝ → Y` satisfying `IsAsymptoticallyAlmostAutomorphic 𝕋 f` into
`AAASpace 𝕋 h𝕋 (nonneg_nonempty_of_zero_mem h0) Y` under `(0 : ℝ) ∈ 𝕋`, `IsSymmetricTimeScale 𝕋`,
and `IsSemigroupTimeScale 𝕋`. -/
noncomputable def toAAASpace (h𝕋 : IsTranslationInvariant 𝕋) (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋) {f : ℝ → Y}
    (hf : IsAsymptoticallyAlmostAutomorphic 𝕋 f) :
    AAASpace 𝕋 h𝕋 (nonneg_nonempty_of_zero_mem h0) Y :=
  let hne' : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty := nonneg_nonempty_of_zero_mem h0
  let hex := isAsymptoticallyAlmostAutomorphic_iff.mp hf
  let g0 : ℝ → Y := Classical.choose hex
  let φ0 : ℝ → Y := Classical.choose (Classical.choose_spec hex)
  let hspec := Classical.choose_spec (Classical.choose_spec hex)
  let gSub : AlmostAutomorphicSubmodule 𝕋 Y :=
    toAlmostAutomorphicSubmodule h0 hsym hsemi hspec.1
  let φFun : 𝕋.nonneg hne' → Y := fun t ↦ φ0 t.1
  let φBrc : BoundedRdContinuous (𝕋.nonneg hne') Y :=
    { toFun := φFun
      isRdContinuous' := isRdContinuous_congr_on_aux ((isCrdZero_iff.mp hspec.2.1) hne').1
        fun t ht ↦ ((𝕋.nonneg hne').extendZero_of_mem φFun ht).symm
      bounded' := isCrdZero_exists_bound_nonneg hne' hspec.2.1 }
  let φSub : CrdZeroSubmodule 𝕋 hne' Y :=
    ⟨φBrc, by
      rw [mem_crdZeroSubmodule]
      refine ((isCrdZero_iff.mp hspec.2.1) hne').2.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
      rw [extendZero_of_mem _ _ (TimeScale.mem_nonneg.mpr hs)]
      rfl⟩
  { toFun := fun t ↦ f t.1
    exists_decomp' := ⟨gSub, φSub, fun t ↦ by
      have ht' := TimeScale.mem_nonneg.mp t.2
      exact hspec.2.2 t.1 ht'.1 ht'.2⟩ }

@[simp]
theorem toAAASpace_apply (h𝕋 : IsTranslationInvariant 𝕋) (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋) {f : ℝ → Y}
    (hf : IsAsymptoticallyAlmostAutomorphic 𝕋 f)
    (t : 𝕋.nonneg (nonneg_nonempty_of_zero_mem h0)) :
    toAAASpace h𝕋 h0 hsym hsemi hf t = f t.1 := by
  rw [toAAASpace]
  rfl

end

end AAASpace

private lemma isAsymptoticallyAlmostAutomorphic_sin_add_exp_real :
    IsAsymptoticallyAlmostAutomorphic TimeScale.real (fun s : ℝ ↦ Real.sin s + Real.exp (-s)) := by
  rw [isAsymptoticallyAlmostAutomorphic_iff]
  refine ⟨Real.sin, (fun s ↦ Real.exp (-s)), isAlmostAutomorphic_sin_real, ?_,
    fun _ _ _ ↦ rfl⟩
  rw [isCrdZero_iff]
  intro hne
  refine ⟨TimeScale.continuousOn_isRdContinuous
      (Real.continuous_exp.comp continuous_neg).continuousOn, ?_⟩
  have hlim_exp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun s : ℝ ↦ ‖Real.exp (-s)‖) atTop (𝓝 0) := by
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hlim_exp
  exact hlim.mono_left inf_le_left

/-- Non-constant inhabitant witness `Real.sin s + Real.exp (-s)` inside
`AAASpace TimeScale.real`. -/
theorem exists_nonconstant_aaaSpace_real :
    ∃ (h𝕋 : IsTranslationInvariant TimeScale.real)
      (f : AAASpace TimeScale.real h𝕋
        (AAASpace.nonneg_nonempty_of_zero_mem (TimeScale.mem_real 0)) ℝ),
      f ≠ 0 ∧
      f ⟨0, TimeScale.mem_nonneg.mpr ⟨TimeScale.mem_real 0, le_rfl⟩⟩ ≠
        f ⟨Real.pi, TimeScale.mem_nonneg.mpr ⟨TimeScale.mem_real Real.pi, Real.pi_pos.le⟩⟩ := by
  have h𝕋 : IsTranslationInvariant TimeScale.real :=
    isTranslationInvariant_iff.mpr ⟨1, by simp [TimeScale.mem_real], one_ne_zero⟩
  let f : AAASpace TimeScale.real h𝕋
      (AAASpace.nonneg_nonempty_of_zero_mem (TimeScale.mem_real 0)) ℝ :=
    AAASpace.toAAASpace h𝕋 (TimeScale.mem_real 0)
      (isSymmetricTimeScale_iff.mpr fun _ _ ↦ TimeScale.mem_real _)
      (isSemigroupTimeScale_iff.mpr fun _ _ _ _ _ ↦ TimeScale.mem_real _)
      isAsymptoticallyAlmostAutomorphic_sin_add_exp_real
  refine ⟨h𝕋, f, fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have hval := congrArg (fun g : AAASpace TimeScale.real h𝕋 _ ℝ ↦
      g ⟨0, TimeScale.mem_nonneg.mpr ⟨TimeScale.mem_real 0, le_rfl⟩⟩) h0
    simp [f] at hval
  · simp only [f, AAASpace.toAAASpace_apply, Real.sin_zero, neg_zero, Real.exp_zero, zero_add,
      Real.sin_pi] at heq
    have hexp : Real.exp (-Real.pi) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos)
    linarith

/-- **Sharpness witness for `main.tex:313–315`**: without nontriviality (hence without
`IsTranslationInvariant 𝕋`), the decomposition `f = g + φ` on `𝕋 = {0}` is not unique, so
`sup_{t ∈ 𝕋} ‖g(t)‖ + sup_{t ∈ 𝕋^+} ‖φ(t)‖` is not well-defined as a norm on `AAA(𝕋^+, Y)`. -/
theorem remark_aaa_norm_not_well_defined_of_singleton :
    ∃ (𝕋 : TimeScale) (h0 : (0 : ℝ) ∈ 𝕋) (g₁ g₂ φ₁ φ₂ : ℝ → ℝ),
      IsSymmetricTimeScale 𝕋 ∧ IsSemigroupTimeScale 𝕋 ∧
      IsAlmostAutomorphic 𝕋 g₁ ∧ IsAlmostAutomorphic 𝕋 g₂ ∧
      IsCrdZero 𝕋 φ₁ ∧ IsCrdZero 𝕋 φ₂ ∧
      (∀ s ∈ 𝕋, 0 ≤ s → g₁ s + φ₁ s = g₂ s + φ₂ s) ∧
      sSup (Set.range fun t : 𝕋 ↦ ‖g₁ t.1‖) +
        sSup (Set.range fun t : 𝕋.nonneg ⟨0, h0, le_rfl⟩ ↦ ‖φ₁ t.1‖) ≠
      sSup (Set.range fun t : 𝕋 ↦ ‖g₂ t.1‖) +
        sSup (Set.range fun t : 𝕋.nonneg ⟨0, h0, le_rfl⟩ ↦ ‖φ₂ t.1‖) := by
  let 𝕋₀ : TimeScale := ⟨{0}, ⟨0, rfl⟩, isClosed_singleton⟩
  have h0 : (0 : ℝ) ∈ 𝕋₀ := Set.mem_singleton 0
  have : Nonempty 𝕋₀ := ⟨⟨0, h0⟩⟩
  have : Nonempty (𝕋₀.nonneg ⟨0, h0, le_rfl⟩) :=
    ⟨⟨0, TimeScale.mem_nonneg.mpr ⟨h0, le_rfl⟩⟩⟩
  have hT_eq : ∀ t ∈ 𝕋₀, t = 0 := fun t ht ↦ Set.mem_singleton_iff.mp ht
  have h_no_rd : ∀ (hne : ((𝕋₀ : Set ℝ) ∩ Set.Ici 0).Nonempty) (t : ℝ),
      ¬ (𝕋₀.nonneg hne).IsRightDense t := by
    intro hne t ht
    rw [TimeScale.isRightDense_iff_forall_exists] at ht
    obtain ⟨ht_mem, hex⟩ := ht
    obtain ⟨s, hs_mem, hts, _⟩ := hex 1 zero_lt_one
    have ht0 : t = 0 := hT_eq t (TimeScale.mem_nonneg.mp ht_mem).1
    have hs0 : s = 0 := hT_eq s (TimeScale.mem_nonneg.mp hs_mem).1
    linarith
  have h_no_ld : ∀ (hne : ((𝕋₀ : Set ℝ) ∩ Set.Ici 0).Nonempty) (t : ℝ),
      ¬ (𝕋₀.nonneg hne).IsLeftDense t := by
    intro hne t ht
    rw [TimeScale.isLeftDense_iff_forall_exists] at ht
    obtain ⟨ht_mem, hex⟩ := ht
    obtain ⟨s, hs_mem, _, hst⟩ := hex 1 zero_lt_one
    have ht0 : t = 0 := hT_eq t (TimeScale.mem_nonneg.mp ht_mem).1
    have hs0 : s = 0 := hT_eq s (TimeScale.mem_nonneg.mp hs_mem).1
    linarith
  have hbot : atTop ⊓ 𝓟 ((𝕋₀ : Set ℝ) ∩ Set.Ici 0) = ⊥ := by
    rw [Filter.inf_eq_bot_iff]
    refine ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop 1, (𝕋₀ : Set ℝ) ∩ Set.Ici 0,
      Filter.mem_principal_self _, ?_⟩
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht1 htT _
    have ht0 : t = 0 := hT_eq t htT
    linarith
  have hcrd_const : ∀ c : ℝ, IsCrdZero 𝕋₀ (fun _ ↦ c) := by
    intro c
    rw [isCrdZero_iff]
    intro hne
    refine ⟨⟨fun t ht ↦ absurd ht (h_no_rd hne t), fun t ht ↦ absurd ht (h_no_ld hne t)⟩, ?_⟩
    rw [hbot]
    exact tendsto_bot
  refine ⟨𝕋₀, h0, (fun _ ↦ 1), (fun _ ↦ 0), (fun _ ↦ -1), (fun _ ↦ 0), ?_, ?_,
    isAlmostAutomorphic_const 𝕋₀ 1, isAlmostAutomorphic_const 𝕋₀ 0,
    hcrd_const (-1), hcrd_const 0, fun _ _ _ ↦ by ring, ?_⟩
  · rw [isSymmetricTimeScale_iff]
    intro t ht
    rcases Set.mem_singleton_iff.mp ht with rfl
    simpa using h0
  · rw [isSemigroupTimeScale_iff]
    intro a b ha hb hlt
    rcases Set.mem_singleton_iff.mp ha with rfl
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact absurd hlt (lt_irrefl 0)
  · have hr1 : Set.range (fun _ : 𝕋₀ ↦ ‖(1 : ℝ)‖) = {1} := by simp
    have hr2 : Set.range (fun _ : 𝕋₀.nonneg ⟨0, h0, le_rfl⟩ ↦ ‖(-1 : ℝ)‖) = {1} := by simp
    have hr3 : Set.range (fun _ : 𝕋₀ ↦ ‖(0 : ℝ)‖) = {0} := by simp
    have hr4 : Set.range (fun _ : 𝕋₀.nonneg ⟨0, h0, le_rfl⟩ ↦ ‖(0 : ℝ)‖) = {0} := by simp
    simp only [hr1, hr2, hr3, hr4, csSup_singleton]
    norm_num

end BanachAAA

/-! ### 3. Bi-Almost Automorphic Periodic Remark (`main.tex:464–466`) -/

section PeriodicBiAA

private lemma periodic_zsmul {Y : Type*} {H : ℝ → ℝ → Y} {T : ℝ}
    (hper : ∀ s t : ℝ, H (s + T) (t + T) = H s t) :
    ∀ (k : ℤ) (s t : ℝ), H (s + (k : ℝ) * T) (t + (k : ℝ) * T) = H s t := by
  have hnat : ∀ (n : ℕ) (s t : ℝ), H (s + (n : ℝ) * T) (t + (n : ℝ) * T) = H s t := by
    intro n
    induction n with
    | zero => intro s t; simp
    | succ m ih =>
      intro s t
      push_cast
      rw [show s + ((m : ℝ) + 1) * T = (s + (m : ℝ) * T) + T by ring,
        show t + ((m : ℝ) + 1) * T = (t + (m : ℝ) * T) + T by ring, hper, ih]
  intro k s t
  cases k with
  | ofNat n => simpa using hnat n s t
  | negSucc n =>
    have h := hnat (n + 1) (s + ((Int.negSucc n : ℤ) : ℝ) * T)
      (t + ((Int.negSucc n : ℤ) : ℝ) * T)
    have hid1 : s + ((Int.negSucc n : ℤ) : ℝ) * T + ((n + 1 : ℕ) : ℝ) * T = s := by
      simp only [Int.cast_negSucc]
      push_cast
      ring
    have hid2 : t + ((Int.negSucc n : ℤ) : ℝ) * T + ((n + 1 : ℕ) : ℝ) * T = t := by
      simp only [Int.cast_negSucc]
      push_cast
      ring
    rw [hid1, hid2] at h
    exact h.symm

/-- **Remark on periodic kernels (`main.tex:464–466`)**: under joint continuity and
`(T, T)`-periodicity (`T ≠ 0`), `H` is bi-almost automorphic on any time scale `𝕋`. -/
theorem remark_periodic_isBiAlmostAutomorphic {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {H : ℝ → ℝ → Y} {T : ℝ} (hT : T ≠ 0)
    (hcont : Continuous (Function.uncurry H))
    (hper : ∀ s t : ℝ, H (s + T) (t + T) = H s t) :
    IsBiAlmostAutomorphic 𝕋 H := by
  rw [isBiAlmostAutomorphic_iff]
  refine ⟨continuous_isRdContinuous2 𝕋 hcont, fun s _ ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ Int.fract (s n / T) * T
  have hr_mem : ∀ n, r n ∈ Set.Icc (-|T|) |T| := fun n ↦ by
    have hf0 : 0 ≤ Int.fract (s n / T) := Int.fract_nonneg _
    have hf1 : Int.fract (s n / T) ≤ 1 := (Int.fract_lt_one _).le
    have habs : |r n| ≤ |T| := by
      dsimp [r]
      rw [abs_mul, abs_of_nonneg hf0]
      exact mul_le_of_le_one_left (abs_nonneg T) hf1
    exact abs_le.mp habs
  obtain ⟨r₀, _, φ, hφ, hlim⟩ :=
    (CompactIccSpace.isCompact_Icc (a := -|T|) (b := |T|)).tendsto_subseq hr_mem
  have hdecomp : ∀ n, s (φ n) = (⌊s (φ n) / T⌋ : ℝ) * T + r (φ n) := fun n ↦ by
    have hfl := Int.floor_add_fract (s (φ n) / T)
    calc s (φ n) = (s (φ n) / T) * T := (div_mul_cancel₀ _ hT).symm
      _ = ((⌊s (φ n) / T⌋ : ℝ) + Int.fract (s (φ n) / T)) * T := by rw [hfl]
      _ = (⌊s (φ n) / T⌋ : ℝ) * T + r (φ n) := by dsimp [r]; ring
  let Htilde : ℝ → ℝ → Y := fun u v ↦ H (u + r₀) (v + r₀)
  refine ⟨φ, Htilde, hφ, fun u _ v _ ↦ ?_, fun u _ v _ ↦ ?_⟩
  · have hcongr : (fun n ↦ H (u + s (φ n)) (v + s (φ n))) =
        fun n ↦ H (u + r (φ n)) (v + r (φ n)) := by
      ext n
      rw [hdecomp n, show u + ((⌊s (φ n) / T⌋ : ℝ) * T + r (φ n)) =
        (u + r (φ n)) + (⌊s (φ n) / T⌋ : ℤ) * T by ring,
        show v + ((⌊s (φ n) / T⌋ : ℝ) * T + r (φ n)) =
        (v + r (φ n)) + (⌊s (φ n) / T⌋ : ℤ) * T by ring,
        periodic_zsmul hper]
    rw [hcongr]
    have hmap : Continuous (fun x : ℝ ↦ H (u + x) (v + x)) :=
      hcont.comp ((continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id))
    exact hmap.continuousAt.tendsto.comp hlim
  · have hcongr : (fun n ↦ Htilde (u - s (φ n)) (v - s (φ n))) =
        fun n ↦ H (u - r (φ n) + r₀) (v - r (φ n) + r₀) := by
      ext n
      dsimp only [Htilde]
      rw [hdecomp n, show u - ((⌊s (φ n) / T⌋ : ℝ) * T + r (φ n)) + r₀ =
        (u - r (φ n) + r₀) + ((-⌊s (φ n) / T⌋ : ℤ) : ℝ) * T by push_cast; ring,
        show v - ((⌊s (φ n) / T⌋ : ℝ) * T + r (φ n)) + r₀ =
        (v - r (φ n) + r₀) + ((-⌊s (φ n) / T⌋ : ℤ) : ℝ) * T by push_cast; ring,
        periodic_zsmul hper]
    rw [hcongr]
    have hmap : Continuous (fun x : ℝ ↦ H (u - x + r₀) (v - x + r₀)) :=
      hcont.comp (((continuous_const.sub continuous_id).add continuous_const).prodMk
        ((continuous_const.sub continuous_id).add continuous_const))
    have hlim_sub : Tendsto (fun n ↦ H (u - r (φ n) + r₀) (v - r (φ n) + r₀)) atTop
        (𝓝 (H (u - r₀ + r₀) (v - r₀ + r₀))) :=
      hmap.continuousAt.tendsto.comp hlim
    rwa [sub_add_cancel, sub_add_cancel] at hlim_sub

private noncomputable def sepRdCounterH (s t : ℝ) : ℝ :=
  if Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 = 0 then 0
  else (2 * Real.sin (Real.pi * s) * Real.sin (Real.pi * t)) /
    (Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2)

/-- **Counterexample to `remark_periodic_isBiAlmostAutomorphic` without joint
continuity**: `(2 sin(π s) sin(π t)) / (sin²(π s) + sin²(π t))` satisfies
`IsRdContinuous2 TimeScale.real H` (separately continuous and bounded by `1`) and is
`(1, 1)`-periodic, yet fails `IsBiAlmostAutomorphic TimeScale.real H`. -/
theorem remark_periodic_separate_rdContinuous_counterexample :
    ∃ H : ℝ → ℝ → ℝ,
      IsRdContinuous2 TimeScale.real H ∧
      (∀ s t : ℝ, H (s + 1) (t + 1) = H s t) ∧
      ¬ IsBiAlmostAutomorphic TimeScale.real H := by
  refine ⟨sepRdCounterH, ?_, ?_, ?_⟩
  · have hcont_t : ∀ s : ℝ, Continuous (fun t ↦ sepRdCounterH s t) := by
      intro s
      by_cases hs : Real.sin (Real.pi * s) = 0
      · have heq : (fun t ↦ sepRdCounterH s t) = fun _ ↦ 0 := by
          ext t
          dsimp [sepRdCounterH]
          split_ifs <;> simp [hs]
        rw [heq]
        exact continuous_const
      · have hden_pos : ∀ t : ℝ,
            Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 ≠ 0 := fun t heq ↦ by
          have hs2 : 0 < Real.sin (Real.pi * s) ^ 2 := sq_pos_of_ne_zero hs
          linarith [sq_nonneg (Real.sin (Real.pi * t))]
        have heq : (fun t ↦ sepRdCounterH s t) = fun t ↦
            (2 * Real.sin (Real.pi * s) * Real.sin (Real.pi * t)) /
              (Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by
          ext t
          dsimp [sepRdCounterH]
          split_ifs with h
          · exact absurd h (hden_pos t)
          · rfl
        rw [heq]
        exact ((continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).div
          (continuous_const.add ((Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).pow 2)) hden_pos)
    have hsym : ∀ s t : ℝ, sepRdCounterH s t = sepRdCounterH t s := fun s t ↦ by
      dsimp [sepRdCounterH]
      rw [add_comm (Real.sin (Real.pi * s) ^ 2) (Real.sin (Real.pi * t) ^ 2)]
      split_ifs
      · rfl
      · ring
    have hcont_s : ∀ t : ℝ, Continuous (fun s ↦ sepRdCounterH s t) := fun t ↦ by
      simpa only [hsym] using hcont_t t
    rw [isRdContinuous2_iff]
    refine ⟨fun s _ ↦ TimeScale.continuousOn_isRdContinuous (hcont_t s).continuousOn,
      fun t _ ↦ TimeScale.continuousOn_isRdContinuous (hcont_s t).continuousOn,
      fun a b _ _ ↦ ⟨1, fun s _ t _ ↦ ?_⟩⟩
    dsimp [sepRdCounterH]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      have htri : |2 * Real.sin (Real.pi * s) * Real.sin (Real.pi * t)| ≤
          Real.sin (Real.pi * s) ^ 2 + Real.sin (Real.pi * t) ^ 2 := by
        rw [show 2 * Real.sin (Real.pi * s) * Real.sin (Real.pi * t) =
            2 * (Real.sin (Real.pi * s) * Real.sin (Real.pi * t)) by ring,
          abs_mul, abs_two, abs_mul]
        nlinarith [sq_nonneg (|Real.sin (Real.pi * s)| - |Real.sin (Real.pi * t)|),
          sq_abs (Real.sin (Real.pi * s)), sq_abs (Real.sin (Real.pi * t))]
      exact htri
  · intro s t
    have hs : Real.sin (Real.pi * (s + 1)) = -Real.sin (Real.pi * s) := by
      rw [mul_add, mul_one, Real.sin_add_pi]
    have ht : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
      rw [mul_add, mul_one, Real.sin_add_pi]
    simp only [sepRdCounterH, hs, ht, neg_sq, mul_neg, neg_mul, neg_neg]
  · intro hbaa
    rw [isBiAlmostAutomorphic_iff] at hbaa
    let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    obtain ⟨φ, Htilde, hφ, hfwd, hbwd⟩ :=
      hbaa.2 s (fun _ ↦ by simp [TimeScale.mem_real])
    have hdiag_one : ∀ x : ℝ, -1 / 2 < x → x < 0 → sepRdCounterH x x = 1 := by
      intro x hx1 hx2
      have hsin_neg : Real.sin (Real.pi * x) < 0 := by
        have hpos : 0 < Real.sin (Real.pi * (-x)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
            (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
        have hneg : Real.sin (Real.pi * (-x)) = -Real.sin (Real.pi * x) := by
          rw [mul_neg, Real.sin_neg]
        linarith
      have hden_ne : Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 ≠ 0 := by
        have hsq : 0 < Real.sin (Real.pi * x) ^ 2 := sq_pos_of_neg hsin_neg
        linarith
      rw [show sepRdCounterH x x = (2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * x)) /
          (Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2) by
        dsimp [sepRdCounterH]
        split_ifs with h
        · exact absurd h hden_ne
        · rfl]
      have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := hsin_neg.ne
      field_simp [hden_ne, hsin_ne]
      ring
    have htilde_one : ∀ m : ℕ, Htilde (-s (φ m)) (-s (φ m)) = 1 := by
      intro m
      have hlim := hfwd (-s (φ m)) (TimeScale.mem_real _) (-s (φ m)) (TimeScale.mem_real _)
      have hev : ∀ᶠ k in atTop, sepRdCounterH (-s (φ m) + s (φ k)) (-s (φ m) + s (φ k)) = 1 := by
        refine Filter.eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩
        have hlt_idx : φ m < φ k := hφ (by omega)
        have hm3 : (3 : ℝ) ≤ (φ m : ℝ) + 3 := by
          linarith [show (0 : ℝ) ≤ (φ m : ℝ) by positivity]
        have hs_m_lt : s (φ m) < 1 / 2 := by
          dsimp [s]
          rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
          linarith
        have hs_k_lt : s (φ k) < s (φ m) := by
          dsimp [s]
          refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
          have hcast : (φ m : ℝ) < (φ k : ℝ) := Nat.cast_lt.mpr hlt_idx
          linarith
        have hs_k_pos : 0 < s (φ k) := by dsimp [s]; positivity
        exact hdiag_one (-s (φ m) + s (φ k)) (by linarith) (by linarith)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hbwd0 := hbwd 0 (TimeScale.mem_real 0) 0 (TimeScale.mem_real 0)
    have hcongr0 : (fun m ↦ Htilde (0 - s (φ m)) (0 - s (φ m))) = fun _ ↦ (1 : ℝ) := by
      ext m
      rw [zero_sub, htilde_one m]
    rw [hcongr0] at hbwd0
    have hzero : sepRdCounterH 0 0 = 0 := by simp [sepRdCounterH]
    rw [hzero] at hbwd0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hbwd0)

end PeriodicBiAA

end Papers.arxiv_2404_11616
