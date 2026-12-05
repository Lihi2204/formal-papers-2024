module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov and Feng Shao,
"Fekete's lemma in Banach spaces", arXiv:2411.17380 (v1), https://arxiv.org/abs/2411.17380v1.
Original paper copyright (c) 2024 Aleksei Kulikov and Feng Shao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2411_17380.MainTheorem

/-!
# Necessary and Sufficient Conditions for Fekete's Lemma in Banach Spaces

Formalization of the remaining results of Section 1 (finite-dimensional equivalence, non-convex
counterexample, and finite-dimensional characterization) and all of Section 5 (sequential
compactness, zero-term/subset-convexity sufficiency, normalized tail/sequence uniform convexity,
and the necessary and sufficient criterion in strictly convex Banach spaces) of Aleksei Kulikov
and Feng Shao, *Fekete's lemma in Banach spaces* (`arXiv:2411.17380v1`,
<https://arxiv.org/abs/2411.17380v1>):

1. **Relative sequential compactness implies subset uniform convexity**: in a strictly convex real
   normed space, any subset whose sequences admit convergent subsequences in the ambient space is
   uniformly convex (`isUniformConvexSet_of_seqCompact`).
2. **Finite-dimensional equivalence, non-convex counterexample & characterization**: equivalence of
   `StrictConvexSpace ℝ X` and `UniformConvexSpace X` in proper and finite-dimensional spaces, the
   explicit parity-alternating sequence `nonConvexCounterexampleSeq` witnessing norm additivity
   without `(n : ℝ)⁻¹ • w n` convergence whenever `¬ StrictConvexSpace ℝ X`, and the equivalence
   between strict convexity and Fekete's lemma in finite dimensions.
3. **Sufficient and necessary criteria via unit directions**: sufficiency when either some
   `v i = 0` (`1 ≤ i`) or all `v n ≠ 0` with `{‖v n‖⁻¹ • v n | 1 ≤ n}` uniformly convex;
   uniform convexity of normalized tails `{‖v n‖⁻¹ • v n | N₀ < n}` and full normalized sets when
   `(n : ℝ)⁻¹ • v n` converges to a nonzero limit; and the equivalence between convergence of
   `(n : ℝ)⁻¹ • v n` and uniform convexity of `{‖v n‖⁻¹ • v n | 1 ≤ n}` when `‖v n‖ / n → L > 0`.

## Main declarations

* `isUniformConvexSet_of_seqCompact`.
* `uniformConvexSpace_of_strictConvexSpace_proper`,
  `strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional`.
* `nonConvexCounterexampleSeq`, `norm_smul_add_smul_of_norm_add_eq_two`,
  `norm_nonConvexCounterexampleSeq`, `norm_nonConvexCounterexampleSeq_add`,
  `not_exists_tendsto_inv_smul_nonConvexCounterexampleSeq`,
  `exists_norm_add_eq_not_tendsto_of_not_strictConvexSpace`,
  `strictConvexSpace_iff_forall_fekete_of_finiteDimensional`,
  `prod_real_not_strictConvexSpace_fekete_counterexample`.
* `apply_mul_eq_zero_of_norm_add_le`,
  `feketeNormLim_eq_zero_of_exists_eq_zero`,
  `tendsto_inv_smul_zero_of_exists_eq_zero`,
  `exists_tendsto_inv_smul_of_zero_or_isUniformConvexSet`.
* `exists_tail_isUniformConvexSet_of_tendsto_ne_zero`,
  `isUniformConvexSet_unit_of_tendsto_ne_zero`,
  `tendsto_inv_smul_iff_isUniformConvexSet_of_feketeNormLim_pos`,
  `tendsto_inv_smul_iff_isUniformConvexSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17380v1`):

* **Section 1, finite-dimensional compactness equivalence (line 210)**:
  `uniformConvexSpace_of_strictConvexSpace_proper`,
  `strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional`.
* **Section 1, non-convex counterexample and Corollary 1.2 (lines 229–232)**:
  `nonConvexCounterexampleSeq`, `norm_smul_add_smul_of_norm_add_eq_two`,
  `norm_nonConvexCounterexampleSeq`, `norm_nonConvexCounterexampleSeq_add`,
  `not_exists_tendsto_inv_smul_nonConvexCounterexampleSeq`,
  `exists_norm_add_eq_not_tendsto_of_not_strictConvexSpace`,
  `strictConvexSpace_iff_forall_fekete_of_finiteDimensional`,
  `prod_real_not_strictConvexSpace_fekete_counterexample`.
* **Section 5, Corollary 5.2 and `\eqref{Eq.Fekete}` zero-term reduction (lines 402–418)**:
  `apply_mul_eq_zero_of_norm_add_le`,
  `feketeNormLim_eq_zero_of_exists_eq_zero`,
  `tendsto_inv_smul_zero_of_exists_eq_zero`,
  `exists_tendsto_inv_smul_of_zero_or_isUniformConvexSet`.
* **Section 5, Proposition 5.3 (lines 421–426)**:
  `isUniformConvexSet_of_seqCompact`.
* **Section 5, Corollary 5.4 (lines 429–433)**:
  `exists_tail_isUniformConvexSet_of_tendsto_ne_zero`,
  `isUniformConvexSet_unit_of_tendsto_ne_zero`.
* **Section 5, Theorem 5.5 (lines 436–438)**:
  `tendsto_inv_smul_iff_isUniformConvexSet_of_feketeNormLim_pos`,
  `tendsto_inv_smul_iff_isUniformConvexSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter NormedSpace Set
open scoped Topology

namespace Papers.arxiv_2411_17380

/-! ### 1. Relative sequential compactness implies subset uniform convexity -/

/-- In a strictly convex real normed space `X`, any subset `S` in which every sequence admits a
subsequence converging in `X` is uniformly convex. -/
theorem isUniformConvexSet_of_seqCompact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X] {S : Set X}
    (hS : ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 x)) :
    IsUniformConvexSet S := by
  by_contra hnot
  rw [isUniformConvexSet_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfail⟩ := hnot
  have hδ_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose u hu v hv hu1 hv1 hsep hadd using fun n : ℕ ↦ hfail (1 / ((n : ℝ) + 2)) (hδ_mem n)
  have hsum_lim : Tendsto (fun n : ℕ ↦ ‖u n + v n‖) atTop (𝓝 2) := by
    have hlow : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 2) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hadd n).le) (fun n ↦ ?_)
    exact (norm_add_le (u n) (v n)).trans (by rw [hu1 n, hv1 n]; norm_num)
  obtain ⟨u₀, φ, hφ, hu₀⟩ := hS u hu
  obtain ⟨v₀, ψ, hψ, hv₀⟩ := hS (v ∘ φ) (fun n ↦ hv (φ n))
  set θ : ℕ → ℕ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have huθ : Tendsto (u ∘ θ) atTop (𝓝 u₀) := hu₀.comp hψ.tendsto_atTop
  have hvθ : Tendsto (v ∘ θ) atTop (𝓝 v₀) := hv₀
  have hu₀_norm : ‖u₀‖ = 1 :=
    tendsto_nhds_unique huθ.norm (by simp [hu1])
  have hv₀_norm : ‖v₀‖ = 1 :=
    tendsto_nhds_unique hvθ.norm (by simp [hv1])
  have hsep₀ : ε ≤ ‖u₀ - v₀‖ :=
    ge_of_tendsto (huθ.sub hvθ).norm (Eventually.of_forall fun k ↦ hsep (θ k))
  have huv₀ : u₀ ≠ v₀ :=
    sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le hsep₀))
  have hsum₀ : ‖u₀ + v₀‖ = 2 :=
    tendsto_nhds_unique (huθ.add hvθ).norm (hsum_lim.comp hθ.tendsto_atTop)
  have hlt : ‖u₀ + v₀‖ < 2 :=
    (strictConvexSpace_iff_unit_sphere_norm_add_lt_two.mp inferInstance) u₀ v₀ huv₀
      hu₀_norm hv₀_norm
  linarith

private lemma isUniformConvexSet_of_subset_isCompact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {S K : Set X} (hK : IsCompact K) (hSK : S ⊆ K) :
    IsUniformConvexSet S := by
  refine isUniformConvexSet_of_seqCompact fun u hu ↦ ?_
  obtain ⟨x, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n ↦ hSK (hu n)
  exact ⟨x, φ, hφ, hlim⟩

/-! ### 2. Finite-dimensional equivalence, non-convex counterexample, and characterization -/

/-- Every proper strictly convex real normed space is uniformly convex. -/
theorem uniformConvexSpace_of_strictConvexSpace_proper
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [StrictConvexSpace ℝ X] :
    UniformConvexSpace X := by
  have hUC : IsUniformConvexSet (Metric.sphere (0 : X) 1) :=
    isUniformConvexSet_of_subset_isCompact (isCompact_sphere (0 : X) 1) Subset.rfl
  rw [uniformConvexSpace_iff_unit_sphere]
  intro ε hε
  obtain ⟨δ, hδ, huv⟩ := isUniformConvexSet_iff.mp hUC ε hε
  exact ⟨δ, hδ.1, fun u v hu hv hsep ↦
    huv u (mem_sphere_zero_iff_norm.mpr hu) v (mem_sphere_zero_iff_norm.mpr hv) hu hv hsep⟩

/-- A finite-dimensional real normed space is strictly convex if and only if it is uniformly
convex. -/
theorem strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    StrictConvexSpace ℝ X ↔ UniformConvexSpace X :=
  ⟨fun h ↦ @uniformConvexSpace_of_strictConvexSpace_proper X _ _ (FiniteDimensional.proper ℝ X) h,
    fun h ↦ @UniformConvexSpace.toStrictConvexSpace X _ _ h⟩

/-- Parity-alternating sequence `w n = n • v` for even `n` and `w n = n • u` for odd `n`,
witnessing failure of Fekete's lemma when `u ≠ v` are unit vectors with `‖u + v‖ = 2`. -/
noncomputable def nonConvexCounterexampleSeq {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) (n : ℕ) : X :=
  if Even n then (n : ℝ) • v else (n : ℝ) • u

/-- Definitional equality expanding `nonConvexCounterexampleSeq`. -/
theorem nonConvexCounterexampleSeq_def {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) (n : ℕ) :
    nonConvexCounterexampleSeq u v n = if Even n then (n : ℝ) • v else (n : ℝ) • u := rfl

/-- Value of `nonConvexCounterexampleSeq` at `0`. -/
@[simp, grind =]
theorem nonConvexCounterexampleSeq_zero {X : Type*} [AddCommMonoid X] [Module ℝ X] (u v : X) :
    nonConvexCounterexampleSeq u v 0 = 0 := by
  simp [nonConvexCounterexampleSeq_def]

/-- Value of `nonConvexCounterexampleSeq` on even indices `2 * k`. -/
@[simp, grind =]
theorem nonConvexCounterexampleSeq_two_mul {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) (k : ℕ) :
    nonConvexCounterexampleSeq u v (2 * k) = (2 * (k : ℝ)) • v := by
  rw [nonConvexCounterexampleSeq_def, ite_eq_left ⟨k, two_mul k⟩]
  push_cast
  rfl

/-- Value of `nonConvexCounterexampleSeq` on odd indices `2 * k + 1`. -/
@[simp, grind =]
theorem nonConvexCounterexampleSeq_two_mul_add_one {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) (k : ℕ) :
    nonConvexCounterexampleSeq u v (2 * k + 1) = (2 * (k : ℝ) + 1) • u := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  rw [nonConvexCounterexampleSeq_def, ite_eq_right hodd]
  push_cast
  rfl

/-- Value of `nonConvexCounterexampleSeq` when `Even n`. -/
theorem nonConvexCounterexampleSeq_of_even {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) {n : ℕ} (hn : Even n) :
    nonConvexCounterexampleSeq u v n = (n : ℝ) • v := by
  rw [nonConvexCounterexampleSeq_def, ite_eq_left hn]

/-- Value of `nonConvexCounterexampleSeq` when `¬ Even n`. -/
theorem nonConvexCounterexampleSeq_of_not_even {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u v : X) {n : ℕ} (hn : ¬ Even n) :
    nonConvexCounterexampleSeq u v n = (n : ℝ) • u := by
  rw [nonConvexCounterexampleSeq_def, ite_eq_right hn]

private lemma norm_smul_add_smul_ge_of_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X}
    (hu : ‖u‖ = 1) (hadd : ‖u + v‖ = 2) {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) :
    a + b ≤ ‖a • u + b • v‖ := by
  have hsplit : b • (u + v) = (a • u + b • v) + (b - a) • u := by
    rw [smul_add, sub_smul]
    abel
  have h2b : 2 * b = ‖b • (u + v)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb, hadd]
    ring
  have htri : ‖b • (u + v)‖ ≤ ‖a • u + b • v‖ + (b - a) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab), hu, mul_one]
  linarith

/-- If unit vectors `u, v` in a real normed space satisfy `‖u + v‖ = 2`, then every conic
combination with `0 ≤ a, b` satisfies `‖a • u + b • v‖ = a + b`. -/
theorem norm_smul_add_smul_of_norm_add_eq_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hadd : ‖u + v‖ = 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • u + b • v‖ = a + b := by
  refine le_antisymm ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv, mul_one,
      mul_one]
  · rcases le_total a b with hab | hba
    · exact norm_smul_add_smul_ge_of_le hu hadd hab hb
    · have hcomm : b + a ≤ ‖b • v + a • u‖ :=
        norm_smul_add_smul_ge_of_le hv (by rwa [add_comm]) hba ha
      rwa [add_comm b a, add_comm (b • v) (a • u)] at hcomm

/-- For unit vectors `u, v`, `‖nonConvexCounterexampleSeq u v n‖ = n` for every `n : ℕ`. -/
theorem norm_nonConvexCounterexampleSeq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖nonConvexCounterexampleSeq u v n‖ = (n : ℝ) := by
  by_cases hn : Even n
  · rw [nonConvexCounterexampleSeq_of_even u v hn, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg n), hv, mul_one]
  · rw [nonConvexCounterexampleSeq_of_not_even u v hn, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg n), hu, mul_one]

/-- When unit vectors `u, v` satisfy `‖u + v‖ = 2`, `nonConvexCounterexampleSeq u v`
satisfies exact norm additivity `‖w (n + m)‖ = ‖w n + w m‖` for all `n, m : ℕ`. -/
theorem norm_nonConvexCounterexampleSeq_add
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hadd : ‖u + v‖ = 2) (n m : ℕ) :
    ‖nonConvexCounterexampleSeq u v (n + m)‖ =
      ‖nonConvexCounterexampleSeq u v n + nonConvexCounterexampleSeq u v m‖ := by
  rw [norm_nonConvexCounterexampleSeq hu hv (n + m), Nat.cast_add]
  by_cases hn : Even n <;> by_cases hm : Even m
  · rw [nonConvexCounterexampleSeq_of_even u v hn, nonConvexCounterexampleSeq_of_even u v hm,
      ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]
  · rw [nonConvexCounterexampleSeq_of_even u v hn, nonConvexCounterexampleSeq_of_not_even u v hm,
      add_comm ((n : ℝ) • v),
      norm_smul_add_smul_of_norm_add_eq_two hu hv hadd (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      add_comm]
  · rw [nonConvexCounterexampleSeq_of_not_even u v hn, nonConvexCounterexampleSeq_of_even u v hm,
      norm_smul_add_smul_of_norm_add_eq_two hu hv hadd (Nat.cast_nonneg n) (Nat.cast_nonneg m)]
  · rw [nonConvexCounterexampleSeq_of_not_even u v hn,
      nonConvexCounterexampleSeq_of_not_even u v hm, ← add_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]

/-- Whenever `u ≠ v`, `(n : ℝ)⁻¹ • nonConvexCounterexampleSeq u v n` has no limit in `X` as
`n → ∞`. -/
theorem not_exists_tendsto_inv_smul_nonConvexCounterexampleSeq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : X} (huv : u ≠ v) :
    ¬ ∃ l : X,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • nonConvexCounterexampleSeq u v n)
        Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hφ₁ : StrictMono (fun k : ℕ ↦ 2 * (k + 1)) := fun a b hab ↦ by dsimp only; omega
  have hφ₂ : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp only; omega
  have heven : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 l) := by
    refine (hl.comp hφ₁.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [nonConvexCounterexampleSeq_two_mul]
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, inv_smul_smul₀]
    positivity
  have hodd : Tendsto (fun _ : ℕ ↦ u) atTop (𝓝 l) := by
    refine (hl.comp hφ₂.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [nonConvexCounterexampleSeq_two_mul_add_one]
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast, inv_smul_smul₀]
    positivity
  have hvl : v = l := tendsto_nhds_unique tendsto_const_nhds heven
  have hul : u = l := tendsto_nhds_unique tendsto_const_nhds hodd
  exact huv (hul.trans hvl.symm)

/-- In any real normed space that is not strictly convex, there exists a sequence `w : ℕ → X`
satisfying `‖w (n + m)‖ = ‖w n + w m‖` for all `n, m : ℕ` such that `(n : ℝ)⁻¹ • w n` fails to
converge. -/
theorem exists_norm_add_eq_not_tendsto_of_not_strictConvexSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : ¬ StrictConvexSpace ℝ X) :
    ∃ w : ℕ → X, (∀ n m : ℕ, ‖w (n + m)‖ = ‖w n + w m‖) ∧
      ¬ ∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • w n) Filter.atTop (𝓝 l) := by
  rw [strictConvexSpace_iff_unit_sphere_norm_add_lt_two] at h
  push Not at h
  obtain ⟨u, v, huv, hu, hv, hge⟩ := h
  have hadd : ‖u + v‖ = 2 :=
    le_antisymm ((norm_add_le u v).trans (by rw [hu, hv]; norm_num)) hge
  exact ⟨nonConvexCounterexampleSeq u v, norm_nonConvexCounterexampleSeq_add hu hv hadd,
    not_exists_tendsto_inv_smul_nonConvexCounterexampleSeq huv⟩

/-- A finite-dimensional real normed space is strictly convex if and only if every sequence
`v : ℕ → X` satisfying `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m` admits a limit for
`(n : ℝ)⁻¹ • v n` as `n → ∞`. -/
theorem strictConvexSpace_iff_forall_fekete_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    StrictConvexSpace ℝ X ↔
      ∀ v : ℕ → X, (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) →
        ∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · have : UniformConvexSpace X :=
      strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional.mp h
    exact exists_tendsto_inv_smul_of_norm_add_le hv
  · by_contra hnot
    obtain ⟨w, hw_eq, hw_div⟩ := exists_norm_add_eq_not_tendsto_of_not_strictConvexSpace hnot
    exact hw_div (h w fun n m _ _ ↦ (hw_eq n m).le)

/-- Concrete finite-dimensional counterexample on `ℝ × ℝ` (with the `max` norm): `ℝ × ℝ` is not
strictly convex, and `nonConvexCounterexampleSeq (1, -1) (1, 1)` satisfies exact norm additivity
while `(n : ℝ)⁻¹ • w n` fails to converge. -/
theorem prod_real_not_strictConvexSpace_fekete_counterexample :
    let u : ℝ × ℝ := (1, -1)
    let v : ℝ × ℝ := (1, 1)
    let w : ℕ → ℝ × ℝ := nonConvexCounterexampleSeq u v
    ¬ StrictConvexSpace ℝ (ℝ × ℝ) ∧
      (∀ n m : ℕ, ‖w (n + m)‖ = ‖w n + w m‖) ∧
      ¬ ∃ l : ℝ × ℝ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • w n) Filter.atTop (𝓝 l) := by
  intro u v w
  have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
  have huv : u ≠ v := by
    intro h
    have := congrArg Prod.snd h
    dsimp only [u, v] at this
    norm_num at this
  have hadd : ‖u + v‖ = 2 := by norm_num [u, v, Prod.norm_def]
  have hnot_sc : ¬ StrictConvexSpace ℝ (ℝ × ℝ) := by
    rw [strictConvexSpace_iff_unit_sphere_norm_add_lt_two]
    intro h
    linarith [h u v huv hu hv]
  exact ⟨hnot_sc, norm_nonConvexCounterexampleSeq_add hu hv hadd,
    not_exists_tendsto_inv_smul_nonConvexCounterexampleSeq huv⟩

/-! ### 3. Sufficient criterion with zero terms or uniformly convex unit directions -/

/-- If `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m` and `v i = 0` for
some `1 ≤ i`, then `v (k * i) = 0` for every `1 ≤ k`. -/
theorem apply_mul_eq_zero_of_norm_add_le
    {X : Type*} [NormedAddCommGroup X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    {i : ℕ} (hi : 1 ≤ i) (hvi : v i = 0) {k : ℕ} (hk : 1 ≤ k) :
    v (k * i) = 0 := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [one_mul] using hvi
  | succ m hm ih =>
    have hmi : 1 ≤ m * i := Nat.mul_pos hm hi
    have hnorm : ‖v ((m + 1) * i)‖ ≤ 0 := by
      rw [Nat.add_one_mul]
      exact (hv (m * i) i hmi hi).trans (by simp [ih, hvi])
    exact norm_le_zero_iff.mp hnorm

/-- If `v i = 0` for some `1 ≤ i`, then `feketeNormLim v = 0`. -/
theorem feketeNormLim_eq_zero_of_exists_eq_zero
    {X : Type*} [SeminormedAddCommGroup X] {v : ℕ → X}
    (hzero : ∃ i : ℕ, 1 ≤ i ∧ v i = 0) :
    feketeNormLim v = 0 := by
  obtain ⟨i, hi, hvi⟩ := hzero
  by_contra hne
  have hpos : 0 < feketeNormLim v :=
    lt_of_le_of_ne (feketeNormLim_nonneg v) (Ne.symm hne)
  exact ne_zero_of_feketeNormLim_pos hpos hi hvi

private lemma tendsto_inv_smul_zero_of_feketeNormLim_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hzero : feketeNormLim v = 0) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [hzero] using tendsto_norm_div_feketeNormLim hv
  refine hlim.congr fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), div_eq_inv_mul]

/-- If `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m` and `v i = 0` for
some `1 ≤ i`, then `(n : ℝ)⁻¹ • v n` converges to `0`. -/
theorem tendsto_inv_smul_zero_of_exists_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hzero : ∃ i : ℕ, 1 ≤ i ∧ v i = 0) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 0) :=
  tendsto_inv_smul_zero_of_feketeNormLim_eq_zero hv (feketeNormLim_eq_zero_of_exists_eq_zero hzero)

/-- In a Banach space `X`, if `v : ℕ → X` satisfies `‖v (n + m)‖ ≤ ‖v n + v m‖` for all
`1 ≤ n, m` and either some `v i = 0` (`1 ≤ i`) or all `v n ≠ 0` (`1 ≤ n`) with
`{‖v n‖⁻¹ • v n | 1 ≤ n}` uniformly convex, then `(n : ℝ)⁻¹ • v n` converges in `X`. -/
theorem exists_tendsto_inv_smul_of_zero_or_isUniformConvexSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hcond : (∃ i : ℕ, 1 ≤ i ∧ v i = 0) ∨
      ((∀ n : ℕ, 1 ≤ n → v n ≠ 0) ∧
        IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1))) :
    ∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) := by
  rcases hcond with hzero | hUC
  · exact ⟨0, tendsto_inv_smul_zero_of_exists_eq_zero hv hzero⟩
  · rcases eq_or_lt_of_le (feketeNormLim_nonneg v) with hlim0 | hpos
    · exact ⟨0, tendsto_inv_smul_zero_of_feketeNormLim_eq_zero hv hlim0.symm⟩
    · exact exists_tendsto_inv_smul_of_isUniformConvexSet hv hpos hUC.2

/-! ### 4. Uniform convexity of normalized tails and sequences -/

private lemma tendsto_inv_norm_smul_of_tendsto_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : ℕ → X} {l : X} (hl : l ≠ 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l)) :
    Filter.Tendsto (fun n : ℕ ↦ ‖v n‖⁻¹ • v n) Filter.atTop (𝓝 (‖l‖⁻¹ • l)) := by
  have hl_norm : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl
  have hunit : Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • v n‖⁻¹ • ((n : ℝ)⁻¹ • v n)) atTop
      (𝓝 (‖l‖⁻¹ • l)) :=
    (hlim.norm.inv₀ hl_norm).smul hlim
  refine hunit.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  dsimp only
  by_cases hvn : v n = 0
  · simp [hvn]
  · rw [norm_smul, Real.norm_of_nonneg hn_pos.le, smul_smul]
    congr 1
    field_simp [hn_pos.ne', (norm_ne_zero_iff.mpr hvn)]

/-- In a strictly convex real normed space `X`, if `(n : ℝ)⁻¹ • v n` converges to a nonzero
vector `l`, then there exists `N₀ : ℕ` such that `v n ≠ 0` for all `N₀ < n` and the normalized
tail `{‖v n‖⁻¹ • v n | N₀ < n}` is a uniformly convex subset of `X`. -/
theorem exists_tail_isUniformConvexSet_of_tendsto_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {v : ℕ → X} {l : X} (hl : l ≠ 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l)) :
    ∃ N₀ : ℕ, (∀ n : ℕ, N₀ < n → v n ≠ 0) ∧
      IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ioi N₀) := by
  have hl_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hlim.norm.eventually (Ioi_mem_nhds hl_pos))
  have hne : ∀ n : ℕ, N₀ < n → v n ≠ 0 := by
    intro n hn hv0
    have hpos : 0 < ‖(n : ℝ)⁻¹ • v n‖ := hN₀ n hn.le
    simp [hv0] at hpos
  have hunit := tendsto_inv_norm_smul_of_tendsto_ne_zero hl hlim
  have hshift : Tendsto (fun k : ℕ ↦ ‖v (k + (N₀ + 1))‖⁻¹ • v (k + (N₀ + 1))) atTop
      (𝓝 (‖l‖⁻¹ • l)) :=
    hunit.comp (tendsto_add_atTop_nat (N₀ + 1))
  refine ⟨N₀, hne, isUniformConvexSet_of_subset_isCompact hshift.isCompact_insert_range ?_⟩
  rintro _ ⟨n, hn : N₀ < n, rfl⟩
  have hk : n - (N₀ + 1) + (N₀ + 1) = n := by omega
  exact Set.mem_insert_of_mem _ ⟨n - (N₀ + 1), by simp only [hk]⟩

/-- In a strictly convex real normed space `X`, if `(n : ℝ)⁻¹ • v n` converges to a nonzero
vector `l` and `v n ≠ 0` for all `1 ≤ n`, then `{‖v n‖⁻¹ • v n | 1 ≤ n}` is a uniformly convex
subset of `X`. -/
theorem isUniformConvexSet_unit_of_tendsto_ne_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {v : ℕ → X} {l : X} (hl : l ≠ 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l))
    (hne : ∀ n : ℕ, 1 ≤ n → v n ≠ 0) :
    IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1) := by
  have hl_norm : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl
  have hshift_lim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ • v (k + 1)) atTop (𝓝 l) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hunit_shift : Tendsto (fun k : ℕ ↦ ‖v (k + 1)‖⁻¹ • v (k + 1)) atTop (𝓝 (‖l‖⁻¹ • l)) := by
    refine ((hshift_lim.norm.inv₀ hl_norm).smul hshift_lim).congr fun k ↦ ?_
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hv_norm : ‖v (k + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne (k + 1) (Nat.le_add_left 1 k))
    rw [norm_smul, Real.norm_of_nonneg hk_pos.le, smul_smul]
    congr 1
    exact eq_inv_of_mul_eq_one_left
      (by rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hk_pos.ne' hv_norm)])
  refine isUniformConvexSet_of_subset_isCompact hunit_shift.isCompact_insert_range ?_
  rintro _ ⟨n, hn : 1 ≤ n, rfl⟩
  have hk : n - 1 + 1 = n := by omega
  exact Set.mem_insert_of_mem _ ⟨n - 1, by simp only [hk]⟩

/-! ### 5. Necessary and sufficient criterion in strictly convex Banach spaces -/

/-- In a strictly convex Banach space `X`, for any sequence `v : ℕ → X` satisfying
`‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m` and `0 < feketeNormLim v`, the sequence
`(n : ℝ)⁻¹ • v n` converges in `X` if and only if `{‖v n‖⁻¹ • v n | 1 ≤ n}` is a uniformly convex
subset of `X`. -/
theorem tendsto_inv_smul_iff_isUniformConvexSet_of_feketeNormLim_pos
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [StrictConvexSpace ℝ X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    (hpos : 0 < feketeNormLim v) :
    (∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l)) ↔
      IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1) := by
  refine ⟨?_, exists_tendsto_inv_smul_of_isUniformConvexSet hv hpos⟩
  rintro ⟨l, hl_lim⟩
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) atTop (𝓝 ‖l‖) := by
    refine hl_lim.norm.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]
  have hnorm_eq : ‖l‖ = feketeNormLim v :=
    (feketeNormLim_eq_of_tendsto hv hnorm_lim).symm
  have hl_ne : l ≠ 0 := norm_pos_iff.mp (hnorm_eq ▸ hpos)
  exact isUniformConvexSet_unit_of_tendsto_ne_zero hl_ne hl_lim
    (fun n hn ↦ ne_zero_of_feketeNormLim_pos hpos hn)

/-- In a strictly convex Banach space `X`, for any sequence `v : ℕ → X` satisfying
`‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m` and `‖v n‖ / n → L` with `0 < L`, the sequence
`(n : ℝ)⁻¹ • v n` converges in `X` if and only if `{‖v n‖⁻¹ • v n | 1 ≤ n}` is a uniformly convex
subset of `X`. -/
theorem tendsto_inv_smul_iff_isUniformConvexSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [StrictConvexSpace ℝ X] {v : ℕ → X}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖)
    {L : ℝ} (hL : 0 < L)
    (hlim_norm : Filter.Tendsto (fun n : ℕ ↦ ‖v n‖ / (n : ℝ)) Filter.atTop (𝓝 L)) :
    (∃ l : X, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l)) ↔
      IsUniformConvexSet ((fun n : ℕ ↦ ‖v n‖⁻¹ • v n) '' Set.Ici 1) := by
  have hpos : 0 < feketeNormLim v := (feketeNormLim_eq_of_tendsto hv hlim_norm).symm ▸ hL
  exact tendsto_inv_smul_iff_isUniformConvexSet_of_feketeNormLim_pos hv hpos

end Papers.arxiv_2411_17380
