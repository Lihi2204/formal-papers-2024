module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2412_11319.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Dynamical, Topological, and Cyclotomic Lemmas for Ultimately Periodic Shifts

This module supplies the shared analytic, topological, and quadratic-cyclotomic foundations used to
prove the trichotomy theorem for ultimately periodic binary shift sequences
(`Theorem 6.5` / `\label{period}`) and its Kepler-set consequence (`Remark 6.6`) in Section 6 of
Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`).

## Main declarations

* `periodPreperiod`, `periodPreperiod_of_all_one`, `periodPreperiod_spec_of_exists_zero`: the
  preperiod index `t` from `\label{period}`.
* `keplerSet`, `keplerSet_def`, `mem_keplerSet_iff`: the Kepler set of partial limits of
  `projRatioSeq f` in `OnePoint ℝ`.
* `projRatioSeq_eq_of_mul_const`, `finite_realSeqRatioSet_of_eventually_periodic`,
  `finite_realSeqRatioSet_of_eventually_zero`: scaling invariance and finiteness criteria for
  projective and guarded real consecutive ratios.
* `accPtSetOnePoint_union`, `accPtSetOnePoint_of_finite`, `accPtSetOnePoint_iUnion_fin`,
  `accPtSetOnePoint_subset_singleton_of_tendsto`, `tendsto_projRatio_onePoint`:
  accumulation-point calculus and projective limits in `OnePoint ℝ`.
* `keplerSet_eq_univ_of_dense`, `keplerSet_ncard_le_of_tendsto_mod`,
  `keplerSet_ncard_le_of_eventually_periodic`: Kepler-set bounds across the three regimes.
* `dense_real_of_trig_ratio_perturb`: density in `ℝ` of perturbed trigonometric ratio sequences
  under irrational rotations on `AddCircle (2 * Real.pi)`.
* `quadratic_trace_sq_cases_of_rat_angle`: cyclotomic integrality constraint ruling out
  non-crystallographic root ratios for integer `2 × 2` matrices.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 495–600) and Remark 6.6
  (lines 602–604).

## Formalization notes

None.
-/

public section

open scoped OnePoint Topology

namespace Papers.arxiv_2412_11319

/-! ### 1. Preperiod index, Kepler set, and projective scaling -/

/-- The preperiod index `t` attached to a binary shift sequence `u : ℕ → Fin 2` and preperiod `m`:
the least `n ≥ m - 2` with `u (n + 2) = 0` when such an `n` exists, and `m - 3` otherwise. -/
noncomputable def periodPreperiod (u : ℕ → Fin 2) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, m - 2 ≤ n ∧ u (n + 2) = 0 then Nat.find h else m - 3

/-- Definitional unfolding of `periodPreperiod`. -/
theorem periodPreperiod_def (u : ℕ → Fin 2) (m : ℕ)
    [d : Decidable (∃ n, m - 2 ≤ n ∧ u (n + 2) = 0)] :
    periodPreperiod u m =
      if h : ∃ n : ℕ, m - 2 ≤ n ∧ u (n + 2) = 0 then Nat.find h else m - 3 := by
  classical
  unfold periodPreperiod
  split_ifs with h
  · apply le_antisymm
    · exact Nat.find_min' h (Nat.find_spec h)
    · exact Nat.find_min' h (Nat.find_spec h)
  · rfl

/-- When `u n = 1` for all `n ≥ m`, `periodPreperiod u m = m - 3`. -/
theorem periodPreperiod_of_all_one {u : ℕ → Fin 2} {m : ℕ} (h1 : ∀ n ≥ m, u n = 1) :
    periodPreperiod u m = m - 3 := by
  classical
  rw [periodPreperiod_def, dite_eq_right]
  rintro ⟨n, hn, h0⟩
  have hge : m ≤ n + 2 := by omega
  rw [h1 (n + 2) hge] at h0
  exact absurd h0 (by decide)

/-- When `u` is ultimately periodic of period `l > 0` and preperiod `m` and takes the value `0`
at some index `≥ m`, `periodPreperiod u m` is the least `n ≥ m - 2` with `u (n + 2) = 0`. -/
theorem periodPreperiod_spec_of_exists_zero {u : ℕ → Fin 2} {m l : ℕ} (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (hz : ∃ k ≥ m, u k = 0) :
    m - 2 ≤ periodPreperiod u m ∧
      u (periodPreperiod u m + 2) = 0 ∧
      ∀ n : ℕ, m - 2 ≤ n → u (n + 2) = 0 → periodPreperiod u m ≤ n := by
  classical
  obtain ⟨k, hkm, hk0⟩ := hz
  have hex : ∃ n : ℕ, m - 2 ≤ n ∧ u (n + 2) = 0 := by
    refine ⟨k + 2 * l - 2, by omega, ?_⟩
    have hshift1 : u (k + l) = u k := hper k hkm
    have hshift2 : u (k + l + l) = u (k + l) := hper (k + l) (by omega)
    rw [show k + 2 * l - 2 + 2 = k + l + l by omega, hshift2, hshift1, hk0]
  rw [periodPreperiod_def, dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun n hn hu ↦ Nat.find_min' hex ⟨hn, hu⟩⟩

/-- The Kepler set of an integer sequence `f : ℕ → ℤ`, defined as the set of all partial
(subsequential / cluster) limits of `projRatioSeq f` in `OnePoint ℝ = ℝ ∪ {∞}`. -/
def keplerSet (f : ℕ → ℤ) : Set (OnePoint ℝ) :=
  {p : OnePoint ℝ | MapClusterPt p Filter.atTop (projRatioSeq f)}

/-- Definitional unfolding of `keplerSet`. -/
theorem keplerSet_def (f : ℕ → ℤ) :
    keplerSet f = {p : OnePoint ℝ | MapClusterPt p Filter.atTop (projRatioSeq f)} := by
  unfold keplerSet; rfl

@[simp, grind =] theorem mem_keplerSet_iff (f : ℕ → ℤ) (p : OnePoint ℝ) :
    p ∈ keplerSet f ↔ MapClusterPt p Filter.atTop (projRatioSeq f) := by
  rw [keplerSet_def]; rfl

/-- Multiplying two consecutive values of `f` by the same nonzero integer leaves `projRatioSeq`
unchanged. -/
theorem projRatioSeq_eq_of_mul_const {f : ℕ → ℤ} {n p : ℕ} {c : ℤ} (hc : c ≠ 0)
    (h0 : f (n + p) = c * f n) (h1 : f (n + p + 1) = c * f (n + 1)) :
    projRatioSeq f (n + p) = projRatioSeq f n := by
  rw [projRatioSeq_def, projRatioSeq_def, h0, h1]
  by_cases hfn : f n = 0
  · simp only [hfn, mul_zero, ↓reduceIte, mul_eq_zero, hc, false_or]
  · have hcfn : c * f n ≠ 0 := mul_ne_zero hc hfn
    simp only [hcfn, hfn, ↓reduceIte]
    congr 1
    push_cast
    exact mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hc)

/-- If `projRatioSeq f` is eventually periodic with positive period `p`, then both
`realSeqRatioSet f` and `seqRatioSet f` are finite. -/
theorem finite_realSeqRatioSet_of_eventually_periodic {f : ℕ → ℤ} {N p : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ N, projRatioSeq f (n + p) = projRatioSeq f n) :
    (realSeqRatioSet f).Finite ∧ (seqRatioSet f).Finite := by
  have hmod : ∀ n : ℕ, ∃ k < N + p, projRatioSeq f n = projRatioSeq f k := by
    intro n
    by_cases hlt : n < N + p
    · exact ⟨n, hlt, rfl⟩
    · set q := (n - N) / p
      set r := (n - N) % p
      have hdecomp : n = N + r + q * p := by
        have hdm : p * q + r = n - N := Nat.div_add_mod (n - N) p
        have hmul : q * p = p * q := Nat.mul_comm q p
        omega
      have hstep : ∀ j : ℕ, projRatioSeq f (N + r + j * p) = projRatioSeq f (N + r) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show N + r + (j + 1) * p = N + r + j * p + p by ring, hper _ (by omega), ih]
      exact ⟨N + r, by have := Nat.mod_lt (n - N) hp; omega, hdecomp ▸ hstep q⟩
  have hsub : (((↑) : ℝ → OnePoint ℝ) '' realSeqRatioSet f) ⊆
      projRatioSeq f '' (Set.Iio (N + p)) := by
    rintro _ ⟨x, ⟨n, hfn, rfl⟩, rfl⟩
    obtain ⟨k, hk, hkn⟩ := hmod n
    exact ⟨k, hk, by rw [← hkn, projRatioSeq_of_ne_zero hfn]⟩
  have hfin_img : ((((↑) : ℝ → OnePoint ℝ) '' realSeqRatioSet f)).Finite :=
    ((Set.finite_Iio (N + p)).image (projRatioSeq f)).subset hsub
  have hfin_real : (realSeqRatioSet f).Finite :=
    Set.Finite.of_finite_image hfin_img OnePoint.coe_injective.injOn
  have hfin_rat : (seqRatioSet f).Finite := (finite_realSeqRatioSet_iff f).mp hfin_real
  exact ⟨hfin_real, hfin_rat⟩

/-- If `f n = 0` for all `n ≥ N`, then `realSeqRatioSet f` and `seqRatioSet f` are finite and
`projRatioSeq f n = 0` for all `n ≥ N`. -/
theorem finite_realSeqRatioSet_of_eventually_zero {f : ℕ → ℤ} {N : ℕ}
    (hzero : ∀ n ≥ N, f n = 0) :
    (realSeqRatioSet f).Finite ∧ (seqRatioSet f).Finite ∧
      ∀ n ≥ N, projRatioSeq f n = ((0 : ℝ) : OnePoint ℝ) := by
  have hproj : ∀ n ≥ N, projRatioSeq f n = ((0 : ℝ) : OnePoint ℝ) := fun n hn ↦ by
    rw [projRatioSeq_def, ite_eq_left (hzero n hn), ite_eq_left (hzero (n + 1) (by omega))]
  have hfin := finite_realSeqRatioSet_of_eventually_periodic (N := N) (p := 1) one_pos
    fun n hn ↦ by rw [hproj (n + 1) (by omega), hproj n hn]
  exact ⟨hfin.1, hfin.2, hproj⟩

/-! ### 2. Accumulation points, projective limits, and Kepler sets in `OnePoint ℝ` -/

/-- Accumulation points in `OnePoint ℝ` distribute over binary unions. -/
theorem accPtSetOnePoint_union (S T : Set ℝ) :
    accPtSetOnePoint (S ∪ T) = accPtSetOnePoint S ∪ accPtSetOnePoint T := by
  ext p
  simp only [mem_accPtSetOnePoint_iff, Set.mem_union, Set.image_union, ← Filter.sup_principal,
    accPt_sup]

/-- Every finite subset of `ℝ` has empty accumulation-point set in `OnePoint ℝ`. -/
theorem accPtSetOnePoint_of_finite {S : Set ℝ} (hS : S.Finite) :
    accPtSetOnePoint S = ∅ := by
  ext p
  simp only [mem_accPtSetOnePoint_iff, Set.mem_empty_iff_false, iff_false]
  rw [accPt_principal_iff_nhdsWithin]
  have hfin : ((((↑) : ℝ → OnePoint ℝ) '' S) \ {p}).Finite := (hS.image _).sdiff
  have hclosed : IsClosed ((((↑) : ℝ → OnePoint ℝ) '' S) \ {p}) := hfin.isClosed
  have hbot : 𝓝[(((↑) : ℝ → OnePoint ℝ) '' S) \ {p}] p = ⊥ :=
    notMem_closure_iff_nhdsWithin_eq_bot.mp (by rw [hclosed.closure_eq]; exact fun h ↦ h.2 rfl)
  simp [hbot]

/-- Accumulation points in `OnePoint ℝ` distribute over `Fin l`-indexed unions. -/
theorem accPtSetOnePoint_iUnion_fin {l : ℕ} (S : Fin l → Set ℝ) :
    accPtSetOnePoint (⋃ i : Fin l, S i) = ⋃ i : Fin l, accPtSetOnePoint (S i) := by
  induction l with
  | zero =>
    simp [accPtSetOnePoint_of_finite Set.finite_empty]
  | succ l ih =>
    have hunion : (⋃ i : Fin (l + 1), S i) = S 0 ∪ ⋃ i : Fin l, S i.succ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j, hi⟩
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    have hunion' : (⋃ i : Fin (l + 1), accPtSetOnePoint (S i)) =
        accPtSetOnePoint (S 0) ∪ ⋃ i : Fin l, accPtSetOnePoint (S i.succ) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j, hi⟩
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    rw [hunion, hunion', accPtSetOnePoint_union, ih]

/-- If every element of `S ⊆ ℝ` embeds into `OnePoint ℝ` as a term of a sequence `a` converging to
`p`, then `accPtSetOnePoint S ⊆ {p}`. -/
theorem accPtSetOnePoint_subset_singleton_of_tendsto {S : Set ℝ} {a : ℕ → OnePoint ℝ}
    {p : OnePoint ℝ} (ha : Filter.Tendsto a Filter.atTop (𝓝 p))
    (hS : ∀ x ∈ S, ∃ j : ℕ, ((x : ℝ) : OnePoint ℝ) = a j) :
    accPtSetOnePoint S ⊆ {p} := by
  intro q hq
  by_contra hqp
  obtain ⟨U, V, hUo, hVo, hqU, hpV, hUV⟩ := t2_separation hqp
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (ha (hVo.mem_nhds hpV))
  let F : Set (OnePoint ℝ) := (a '' Set.Iio J) \ {q}
  have hF_closed : IsClosed F := ((Set.finite_Iio J).image a).sdiff.isClosed
  have hW_mem : U ∩ Fᶜ ∈ 𝓝 q :=
    (hUo.inter hF_closed.isOpen_compl).mem_nhds ⟨hqU, fun h ↦ h.2 rfl⟩
  rw [mem_accPtSetOnePoint_iff, accPt_principal_iff_nhdsWithin] at hq
  have hbot : 𝓝[(((↑) : ℝ → OnePoint ℝ) '' S) \ {q}] q = ⊥ := by
    rw [Filter.empty_mem_iff_bot.symm, mem_nhdsWithin]
    refine ⟨U ∩ Fᶜ, hUo.inter hF_closed.isOpen_compl, ⟨hqU, fun h ↦ h.2 rfl⟩, ?_⟩
    rintro y ⟨⟨hyU, hyF⟩, ⟨⟨x, hxS, rfl⟩, hyq⟩⟩
    obtain ⟨j, hj⟩ := hS x hxS
    by_cases hjJ : j < J
    · exact hyF ⟨⟨j, hjJ, hj.symm⟩, hyq⟩
    · have hjV : ((x : ℝ) : OnePoint ℝ) ∈ V := hj ▸ hJ j (Nat.le_of_not_lt hjJ)
      exact Set.disjoint_left.mp hUV hyU hjV
  exact hq.ne hbot

/-- Projective limit of a ratio `num j / den j` in `OnePoint ℝ` when `num → L₁`, `den → L₂`, and
`(L₁, L₂) ≠ (0, 0)`. -/
theorem tendsto_projRatio_onePoint {num den : ℕ → ℝ} {L₁ L₂ : ℝ} (hL : L₁ ≠ 0 ∨ L₂ ≠ 0)
    (hnum : Filter.Tendsto num Filter.atTop (𝓝 L₁))
    (hden : Filter.Tendsto den Filter.atTop (𝓝 L₂))
    {seq : ℕ → OnePoint ℝ}
    (hseq_ne : ∀ j, den j ≠ 0 → seq j = (((num j / den j : ℝ) : OnePoint ℝ)))
    (hseq_zero : ∀ j, den j = 0 → num j ≠ 0 → seq j = ∞) :
    Filter.Tendsto seq Filter.atTop
      (𝓝 (if L₂ = 0 then (∞ : OnePoint ℝ) else (((L₁ / L₂ : ℝ) : OnePoint ℝ)))) := by
  by_cases hL2 : L₂ = 0
  · rw [ite_eq_left hL2]
    have hL1 : L₁ ≠ 0 := hL.resolve_right (not_not.mpr hL2)
    have hL1_pos : 0 < |L₁| := abs_pos.mpr hL1
    rw [Filter.tendsto_def]
    intro s hs
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map, Filter.mem_pure] at hs
    rcases hs with ⟨hs_coclosed, hs_inf⟩
    rw [Filter.mem_coclosedCompact_iff] at hs_coclosed
    obtain ⟨R, hKR⟩ := hs_coclosed.isBounded.subset_closedBall (0 : ℝ)
    set M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    have hnum_ev : ∀ᶠ j in Filter.atTop, |L₁| / 2 ≤ |num j| := by
      have hdist := Metric.tendsto_atTop.mp hnum (|L₁| / 2) (by linarith)
      filter_upwards [Filter.eventually_atTop.mpr hdist] with j hj
      rw [Real.dist_eq] at hj
      have htri : |L₁| - |num j| ≤ |num j - L₁| := by
        have := abs_sub_abs_le_abs_sub L₁ (num j)
        rwa [abs_sub_comm] at this
      linarith
    have hden_ev : ∀ᶠ j in Filter.atTop, |den j| < |L₁| / (2 * M) := by
      have hdist := Metric.tendsto_atTop.mp hden (|L₁| / (2 * M)) (by positivity)
      filter_upwards [Filter.eventually_atTop.mpr hdist] with j hj
      simpa [Real.dist_eq, hL2] using hj
    filter_upwards [hnum_ev, hden_ev] with j hnj hdj
    have hnj0 : num j ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hnj; linarith
    change seq j ∈ s
    by_cases hdj0 : den j = 0
    · rw [hseq_zero j hdj0 hnj0]; exact hs_inf
    · rw [hseq_ne j hdj0]
      by_contra hnot
      have hcl : num j / den j ∈ closure (((↑) : ℝ → OnePoint ℝ) ⁻¹' s)ᶜ :=
        subset_closure hnot
      have hleR : |num j / den j| ≤ R := by
        rw [abs_div]
        simpa [Metric.mem_closedBall, Real.dist_eq] using hKR hcl
      have hden_pos : 0 < |den j| := abs_pos.mpr hdj0
      have hgtM : M < |num j / den j| := by
        rw [abs_div, lt_div_iff₀ hden_pos]
        have hmul : M * |den j| < M * (|L₁| / (2 * M)) := mul_lt_mul_of_pos_left hdj hM_pos
        have hsimp : M * (|L₁| / (2 * M)) = |L₁| / 2 := by field_simp
        linarith
      have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
  · rw [ite_eq_right hL2]
    have hden_ne : ∀ᶠ j in Filter.atTop, den j ≠ 0 :=
      hden.eventually_ne hL2
    have hlim : Filter.Tendsto (fun j ↦ (((num j / den j : ℝ) : OnePoint ℝ)))
        Filter.atTop (𝓝 (((L₁ / L₂ : ℝ) : OnePoint ℝ))) :=
      (OnePoint.continuous_coe.tendsto (L₁ / L₂)).comp (hnum.div hden hL2)
    refine hlim.congr' ?_
    filter_upwards [hden_ne] with j hj
    exact (hseq_ne j hj).symm

/-- If `realSeqRatioSet f` is dense in `ℝ`, then the Kepler set `keplerSet f` is all of
`OnePoint ℝ`. -/
theorem keplerSet_eq_univ_of_dense {f : ℕ → ℤ} (hd : Dense (realSeqRatioSet f)) :
    keplerSet f = Set.univ := by
  ext p
  simp only [mem_keplerSet_iff, Set.mem_univ, iff_true, MapClusterPt, ClusterPt]
  rw [Filter.neBot_iff]
  intro hbot
  rw [Filter.inf_eq_bot_iff] at hbot
  obtain ⟨U, hU, V, hV, hUV⟩ := hbot
  obtain ⟨W, hW_sub, hWo, hpW⟩ := mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := Filter.mem_map.mp hV |> Filter.mem_atTop_sets.mp
  let S_pre : Set ℝ := ((↑) : ℝ → OnePoint ℝ) ⁻¹' W
  have hS_pre_open : IsOpen S_pre := hWo.preimage OnePoint.continuous_coe
  have hS_pre_nonempty : S_pre.Nonempty := by
    cases p with
    | infty =>
      have hW_mem : W ∈ 𝓝 (∞ : OnePoint ℝ) := hWo.mem_nhds hpW
      rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map,
        Filter.mem_coclosedCompact_iff] at hW_mem
      obtain ⟨R, hKR⟩ := hW_mem.1.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨R + 1, ?_⟩
      by_contra hnot
      have hcl : R + 1 ∈ closure ((((↑) : ℝ → OnePoint ℝ) ⁻¹' W)ᶜ) := subset_closure hnot
      have hle : |R + 1| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hKR hcl
      have := le_abs_self (R + 1)
      linarith
    | coe x => exact ⟨x, hpW⟩
  have hinf : (S_pre ∩ realSeqRatioSet f).Infinite := by
    obtain ⟨x₀, hx₀⟩ := hS_pre_nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_pre_open x₀ hx₀
    intro hfin
    obtain ⟨y, hy_ball, hy_not⟩ :
        ∃ y ∈ Metric.ball x₀ ε, y ∉ (S_pre ∩ realSeqRatioSet f) := by
      have hinf_ball : (Metric.ball x₀ ε).Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ ↦ x₀ + ε / (n + 2 : ℝ)) (fun m n hmn ↦ ?_) (fun n ↦ ?_)
        · have h1 : ε / (m + 2 : ℝ) = ε / (n + 2 : ℝ) := by linarith
          have h2 : (m + 2 : ℝ) = (n + 2 : ℝ) := by
            have hinv : (m + 2 : ℝ)⁻¹ = (n + 2 : ℝ)⁻¹ := mul_left_cancel₀ hε.ne' (by
              simpa [div_eq_mul_inv] using h1)
            exact inv_injective hinv
          exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos (by positivity : 0 < ε / (n + 2 : ℝ))]
          exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (hinf_ball.sdiff hfin).nonempty
    have hclosed_inter : IsClosed (S_pre ∩ realSeqRatioSet f) := hfin.isClosed
    have hopen_diff : IsOpen (Metric.ball x₀ ε \ (S_pre ∩ realSeqRatioSet f)) :=
      Metric.isOpen_ball.sdiff hclosed_inter
    obtain ⟨z, ⟨hz_ball, hz_not⟩, hz_mem⟩ :=
      hd.inter_open_nonempty _ hopen_diff ⟨y, hy_ball, hy_not⟩
    exact hz_not ⟨hball hz_ball, hz_mem⟩
  have hfin_lt : (projRatioSeq f '' Set.Iio N).Finite := (Set.finite_Iio N).image _
  have hfin_pre : (((↑) : ℝ → OnePoint ℝ) ⁻¹' (projRatioSeq f '' Set.Iio N)).Finite :=
    hfin_lt.preimage OnePoint.coe_injective.injOn
  obtain ⟨x, ⟨hxW, ⟨n, hfn, rfl⟩⟩, hx_not⟩ := (hinf.sdiff hfin_pre).nonempty
  have hnN : N ≤ n := by
    by_contra hlt
    exact hx_not ⟨n, Nat.lt_of_not_ge hlt, projRatioSeq_of_ne_zero hfn⟩
  have hmemU : projRatioSeq f n ∈ U := hW_sub (by rwa [projRatioSeq_of_ne_zero hfn])
  have hmemV : projRatioSeq f n ∈ V := hN n hnN
  exact Set.eq_empty_iff_forall_notMem.mp hUV (projRatioSeq f n) ⟨hmemU, hmemV⟩

/-- If each residue class `j ↦ projRatioSeq f (t + j * l + i)` (`i : Fin l`) converges to `p i`
in `OnePoint ℝ`, then `keplerSet f ⊆ Set.range p`, hence `(keplerSet f).Finite` and
`(keplerSet f).ncard ≤ l`. -/
theorem keplerSet_ncard_le_of_tendsto_mod {f : ℕ → ℤ} {t l : ℕ} (hl : 0 < l)
    {p : Fin l → OnePoint ℝ}
    (htend : ∀ i : Fin l, Filter.Tendsto (fun j ↦ projRatioSeq f (t + j * l + i.1))
      Filter.atTop (𝓝 (p i))) :
    keplerSet f ⊆ Set.range p ∧ (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ l := by
  have hsub : keplerSet f ⊆ Set.range p := by
    intro q hq
    by_contra hq_not
    have hsep : ∀ i : Fin l, ∃ U V : Set (OnePoint ℝ),
        IsOpen U ∧ IsOpen V ∧ q ∈ U ∧ p i ∈ V ∧ Disjoint U V := fun i ↦
      t2_separation fun h ↦ hq_not ⟨i, h.symm⟩
    choose U V hUo hVo hqU hpV hUV using hsep
    let W : Set (OnePoint ℝ) := ⋂ i : Fin l, U i
    have hWo : IsOpen W := isOpen_iInter_of_finite hUo
    have hqW : q ∈ W := Set.mem_iInter.mpr hqU
    have hJ : ∀ i : Fin l, ∃ J : ℕ, ∀ j ≥ J, projRatioSeq f (t + j * l + i.1) ∈ V i := fun i ↦
      Filter.eventually_atTop.mp (htend i ((hVo i).mem_nhds (hpV i)))
    choose J hJ using hJ
    let Jmax : ℕ := Finset.univ.sup J
    have hdisj : ∀ n ≥ t + Jmax * l, projRatioSeq f n ∉ W := by
      intro n hn hmemW
      set j := (n - t) / l
      set r := (n - t) % l
      have hr : r < l := Nat.mod_lt _ hl
      have hn_eq : n = t + j * l + r := by
        have hdm : l * j + r = n - t := Nat.div_add_mod (n - t) l
        have hmul : j * l = l * j := Nat.mul_comm j l
        omega
      have hj_ge : J ⟨r, hr⟩ ≤ j := by
        have hJle : J ⟨r, hr⟩ ≤ Jmax := Finset.le_sup (Finset.mem_univ (⟨r, hr⟩ : Fin l))
        have hmul : Jmax * l ≤ n - t := by omega
        have hdiv : Jmax ≤ (n - t) / l := (Nat.le_div_iff_mul_le hl).mpr hmul
        exact hJle.trans hdiv
      have hVmem := hJ ⟨r, hr⟩ j hj_ge
      rw [← hn_eq] at hVmem
      exact Set.disjoint_left.mp (hUV ⟨r, hr⟩) (Set.mem_iInter.mp hmemW ⟨r, hr⟩) hVmem
    rw [mem_keplerSet_iff, MapClusterPt, ClusterPt] at hq
    have hW_nhds : W ∈ 𝓝 q := hWo.mem_nhds hqW
    have hV_map : projRatioSeq f '' Set.Ici (t + Jmax * l) ∈
        Filter.map (projRatioSeq f) Filter.atTop :=
      Filter.image_mem_map (Filter.Ici_mem_atTop _)
    have hne : (W ∩ projRatioSeq f '' Set.Ici (t + Jmax * l)).Nonempty :=
      hq.nonempty_of_mem (Filter.inter_mem_inf hW_nhds hV_map)
    obtain ⟨_, hmemW, ⟨n, hn, rfl⟩⟩ := hne
    exact hdisj n hn hmemW
  have hfin : (keplerSet f).Finite := (Set.finite_range p).subset hsub
  have hcard : (keplerSet f).ncard ≤ l := by
    calc (keplerSet f).ncard ≤ (Set.range p).ncard := Set.ncard_le_ncard hsub (Set.finite_range p)
      _ ≤ Nat.card (Fin l) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
      _ = l := Nat.card_fin l
  exact ⟨hsub, hfin, hcard⟩

/-- If `projRatioSeq f` is eventually periodic with positive period `p`, then its Kepler set is
finite of cardinality at most `p`. -/
theorem keplerSet_ncard_le_of_eventually_periodic {f : ℕ → ℤ} {N p : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ N, projRatioSeq f (n + p) = projRatioSeq f n) :
    (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ p := by
  have htend : ∀ i : Fin p,
      Filter.Tendsto (fun j ↦ projRatioSeq f (N + j * p + i.1)) Filter.atTop
        (𝓝 (projRatioSeq f (N + i.1))) := fun i ↦ by
    have hconst : ∀ j : ℕ, projRatioSeq f (N + j * p + i.1) = projRatioSeq f (N + i.1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show N + (j + 1) * p + i.1 = N + j * p + i.1 + p by ring, hper _ (by omega), ih]
    exact Filter.Tendsto.congr (fun j ↦ (hconst j).symm) tendsto_const_nhds
  exact ⟨(keplerSet_ncard_le_of_tendsto_mod hp htend).2.1,
    (keplerSet_ncard_le_of_tendsto_mod hp htend).2.2⟩

/-! ### 3. Density of perturbed trigonometric ratio sequences under irrational rotations -/

private lemma exists_zsmul_close_mod_two_pi {θ : ℝ}
    (hdense : DenseRange (fun z : ℤ ↦ z • ((θ : ℝ) : AddCircle (2 * Real.pi))))
    (target : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z m : ℤ, ∃ w : ℝ, |w - target| < r ∧
      w = (z : ℝ) * θ - (m : ℝ) * (2 * Real.pi) := by
  let U : Set (AddCircle (2 * Real.pi)) :=
    ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Metric.ball target r
  have hUo : IsOpen U := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have hUne : U.Nonempty :=
    ⟨((target : ℝ) : AddCircle (2 * Real.pi)), target, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨_, ⟨w, hw_ball, hweq⟩, ⟨z, hz_eq⟩⟩ := hdense.inter_open_nonempty U hUo hUne
  have heq : (((z : ℝ) * θ : ℝ) : AddCircle (2 * Real.pi)) =
      ((w : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [hweq, ← hz_eq]
    change (((z : ℝ) * θ : ℝ) : AddCircle (2 * Real.pi)) =
      z • ((θ : ℝ) : AddCircle (2 * Real.pi))
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hm' : (m : ℝ) * (2 * Real.pi) = -((z : ℝ) * θ) + w := by
    simpa [zsmul_eq_mul] using hm
  refine ⟨z, -m, w, by simpa [Metric.mem_ball, Real.dist_eq] using hw_ball, ?_⟩
  push_cast
  linarith

private lemma exists_close_mod_two_pi {θ φ x₀ η : ℝ} (hirr : Irrational (θ / Real.pi))
    (hη : 0 < η) (K : ℕ) :
    ∃ k ≥ K, ∃ m : ℤ, |((k : ℝ) * θ + φ) - x₀ - (m : ℝ) * (2 * Real.pi)| < η := by
  have hirr2 : Irrational (θ / (2 * Real.pi)) := by
    rintro ⟨q, hq⟩
    apply hirr
    refine ⟨2 * q, ?_⟩
    push_cast
    have hq' : (q : ℝ) = θ / (2 * Real.pi) := hq
    rw [hq']
    field_simp [Real.pi_ne_zero]
  have hdense : DenseRange (fun z : ℤ ↦ z • ((θ : ℝ) : AddCircle (2 * Real.pi))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr2
  obtain ⟨z₀, m₀, w₀, hw₀_dist, hw₀_eq⟩ :=
    exists_zsmul_close_mod_two_pi hdense (x₀ - φ - (K : ℝ) * θ) (by positivity : 0 < η / 2)
  let q : ℕ := z₀.natAbs + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let δ : ℝ := η / (2 * (q : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let r₀ : ℝ := min (Real.pi / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  obtain ⟨z₁, m₁, w₁, hw₁_dist, hw₁_eq⟩ :=
    exists_zsmul_close_mod_two_pi hdense r₀ (by positivity : 0 < r₀ / 2)
  have hw₁_pos : 0 < w₁ := by
    have : -(r₀ / 2) < w₁ - r₀ := (abs_lt.mp hw₁_dist).1
    linarith
  have hw₁_lt_r : w₁ < 3 * r₀ / 2 := by
    have : w₁ - r₀ < r₀ / 2 := (abs_lt.mp hw₁_dist).2
    linarith
  have hw₁_lt_2pi : w₁ < 2 * Real.pi := by
    have hr_pi : r₀ ≤ Real.pi / 2 := min_le_left _ _
    linarith [Real.pi_pos]
  have hz₁_ne : z₁ ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero, zero_mul, zero_sub] at hw₁_eq
    have hneg_pos : 0 < -m₁ := by
      have hpos : (0 : ℝ) < ((-m₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith [hw₁_pos, hw₁_eq]
      exact Int.cast_pos.mp (pos_of_mul_pos_left hpos (by positivity))
    have hge1 : (1 : ℤ) ≤ -m₁ := hneg_pos
    have hge_r : (1 : ℝ) ≤ ((-m₁ : ℤ) : ℝ) := by exact_mod_cast hge1
    have hmul_ge : 2 * Real.pi ≤ ((-m₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      nlinarith [Real.pi_pos]
    push_cast at hmul_ge
    linarith
  let p : ℕ := z₁.natAbs
  have hp_pos : 1 ≤ p := Int.natAbs_pos.mpr hz₁_ne
  obtain ⟨m₁', hm₁'⟩ : ∃ m₁' : ℤ, |(p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi)| = |w₁| := by
    by_cases hz₁_nn : 0 ≤ z₁
    · refine ⟨m₁, ?_⟩
      have hp_eq : (p : ℤ) = z₁ := Int.natAbs_of_nonneg hz₁_nn
      have hp_r : (p : ℝ) = (z₁ : ℝ) := by exact_mod_cast hp_eq
      rw [hp_r, ← hw₁_eq]
    · refine ⟨-m₁, ?_⟩
      have hp_eq : (p : ℤ) = -z₁ := by dsimp [p]; omega
      have hp_r : (p : ℝ) = -(z₁ : ℝ) := by exact_mod_cast hp_eq
      rw [hp_r, Int.cast_neg, ← abs_neg]
      congr 1
      linarith [hw₁_eq]
  have hw₁_lt_δ : |w₁| < δ := by
    rw [abs_of_pos hw₁_pos]
    have hr_δ : r₀ ≤ δ / 2 := min_le_right _ _
    linarith
  have hj_nn : 0 ≤ (q : ℤ) * (p : ℤ) + z₀ := by
    have hqp : (q : ℤ) * 1 ≤ (q : ℤ) * (p : ℤ) :=
      Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hp_pos) (by positivity)
    dsimp [q] at hqp ⊢
    omega
  let j : ℕ := ((q : ℤ) * (p : ℤ) + z₀).toNat
  have hj_eq : (j : ℝ) = (q : ℝ) * (p : ℝ) + (z₀ : ℝ) := by
    have hj_int : (j : ℤ) = (q : ℤ) * (p : ℤ) + z₀ := Int.toNat_of_nonneg hj_nn
    exact_mod_cast hj_int
  refine ⟨K + j, Nat.le_add_right K j, (q : ℤ) * m₁' + m₀, ?_⟩
  have hid : ((K + j : ℕ) : ℝ) * θ + φ - x₀ - (((q : ℤ) * m₁' + m₀ : ℤ) : ℝ) * (2 * Real.pi) =
      (w₀ - (x₀ - φ - (K : ℝ) * θ)) +
        (q : ℝ) * ((p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi)) := by
    push_cast
    rw [hj_eq, hw₀_eq]
    ring
  rw [hid]
  have htri : |(w₀ - (x₀ - φ - (K : ℝ) * θ)) +
      (q : ℝ) * ((p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi))| ≤
      |w₀ - (x₀ - φ - (K : ℝ) * θ)| +
        (q : ℝ) * |(p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi)| := by
    calc |(_ : ℝ) + _| ≤ |_| + |(q : ℝ) * ((p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi))| :=
        abs_add_le _ _
      _ = |_| + (q : ℝ) * |_| := by rw [abs_mul, abs_of_pos hq_pos]
  have hqδ : (q : ℝ) * δ = η / 2 := by
    dsimp [δ]
    field_simp [hq_pos.ne']
  have hterm2 : (q : ℝ) * |(p : ℝ) * θ - (m₁' : ℝ) * (2 * Real.pi)| < (q : ℝ) * δ :=
    mul_lt_mul_of_pos_left (hm₁'.trans_lt hw₁_lt_δ) hq_pos
  linarith

/-- Density in `ℝ` of perturbed trigonometric ratio sequences
`R * (cos (k * θ + φ₀) + e₀ k) / (cos (k * θ + φ₁) + e₁ k)` whenever `R ≠ 0`, `θ / π` is
irrational, `sin (φ₀ - φ₁) ≠ 0`, and `e₀, e₁ → 0`. -/
theorem dense_real_of_trig_ratio_perturb {S : Set ℝ} {R θ φ₀ φ₁ : ℝ}
    (hR : R ≠ 0) (hirr : Irrational (θ / Real.pi)) (hsin : Real.sin (φ₀ - φ₁) ≠ 0)
    {e₀ e₁ : ℕ → ℝ} (he₀ : Filter.Tendsto e₀ Filter.atTop (𝓝 0))
    (he₁ : Filter.Tendsto e₁ Filter.atTop (𝓝 0))
    (hS : ∀ k : ℕ, Real.cos ((k : ℝ) * θ + φ₁) + e₁ k ≠ 0 →
      R * (Real.cos ((k : ℝ) * θ + φ₀) + e₀ k) / (Real.cos ((k : ℝ) * θ + φ₁) + e₁ k) ∈ S) :
    Dense S := by
  rw [Metric.dense_iff]
  intro y ε hε
  set δ := φ₀ - φ₁
  set x₀ := Real.arctan ((Real.cos δ - y / R) / Real.sin δ)
  have hcos_pos : 0 < Real.cos x₀ := Real.cos_arctan_pos _
  have hcos_ne : Real.cos x₀ ≠ 0 := hcos_pos.ne'
  have hval : R * (Real.cos (x₀ + δ) + 0) / (Real.cos x₀ + 0) = y := by
    rw [add_zero, add_zero, Real.cos_add]
    have htan : Real.sin x₀ / Real.cos x₀ = (Real.cos δ - y / R) / Real.sin δ := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hsin_x0 : Real.sin x₀ = Real.cos x₀ * ((Real.cos δ - y / R) / Real.sin δ) := by
      rw [← htan]; field_simp [hcos_ne]
    rw [hsin_x0]
    field_simp [hR, hsin, hcos_ne]
    ring
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ R * (Real.cos (p.1 + δ) + p.2.1) / (Real.cos p.1 + p.2.2)
  have hF_cont : ContinuousAt F (x₀, 0, 0) := by
    refine ContinuousAt.div ?_ ?_ (by simpa using hcos_ne)
    · exact continuousAt_const.mul
        ((Real.continuous_cos.continuousAt.comp (continuousAt_fst.add continuousAt_const)).add
          (continuousAt_fst.comp continuousAt_snd))
    · exact (Real.continuous_cos.continuousAt.comp continuousAt_fst).add
        (continuousAt_snd.comp continuousAt_snd)
  have hden_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.1 + p.2.2) (x₀, 0, 0) :=
    (Real.continuous_cos.continuousAt.comp continuousAt_fst).add
      (continuousAt_snd.comp continuousAt_snd)
  have hnhds1 : {p : ℝ × ℝ × ℝ | |F p - y| < ε} ∈ 𝓝 (x₀, (0 : ℝ), (0 : ℝ)) := by
    have hpre := hF_cont.preimage_mem_nhds (Metric.ball_mem_nhds (F (x₀, 0, 0)) hε)
    refine Filter.mem_of_superset hpre fun p hp ↦ ?_
    simpa [Metric.mem_ball, Real.dist_eq, F, hval] using hp
  have hnhds2 : {p : ℝ × ℝ × ℝ | Real.cos p.1 + p.2.2 ≠ 0} ∈ 𝓝 (x₀, (0 : ℝ), (0 : ℝ)) :=
    hden_cont.eventually_ne (by simpa using hcos_ne)
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp he₀ η hη
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he₁ η hη
  obtain ⟨k, hk, m, hm⟩ := exists_close_mod_two_pi (φ := φ₁) (x₀ := x₀) hirr hη (max K₀ K₁)
  set x' : ℝ := ((k : ℝ) * θ + φ₁) - (m : ℝ) * (2 * Real.pi)
  have hx'_dist : dist x' x₀ < η := by
    rw [Real.dist_eq]
    dsimp only [x']
    rwa [show (k : ℝ) * θ + φ₁ - (m : ℝ) * (2 * Real.pi) - x₀ =
      (k : ℝ) * θ + φ₁ - x₀ - (m : ℝ) * (2 * Real.pi) by ring]
  have he0_dist : dist (e₀ k) 0 < η := hK₀ k (le_trans (le_max_left _ _) hk)
  have he1_dist : dist (e₁ k) 0 < η := hK₁ k (le_trans (le_max_right _ _) hk)
  have hp_mem : (x', e₀ k, e₁ k) ∈ Metric.ball (x₀, (0 : ℝ), (0 : ℝ)) η := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt hx'_dist (max_lt he0_dist he1_dist)
  have ⟨hclose, hden_ne'⟩ := hη_ball hp_mem
  have hcos1 : Real.cos ((k : ℝ) * θ + φ₁) = Real.cos x' := by
    have : (k : ℝ) * θ + φ₁ = x' + (m : ℝ) * (2 * Real.pi) := by simp [x']
    rw [this, Real.cos_add_int_mul_two_pi]
  have hcos0 : Real.cos ((k : ℝ) * θ + φ₀) = Real.cos (x' + δ) := by
    have : (k : ℝ) * θ + φ₀ = x' + δ + (m : ℝ) * (2 * Real.pi) := by simp [x', δ]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hden_ne : Real.cos ((k : ℝ) * θ + φ₁) + e₁ k ≠ 0 := by rwa [hcos1]
  refine ⟨R * (Real.cos ((k : ℝ) * θ + φ₀) + e₀ k) / (Real.cos ((k : ℝ) * θ + φ₁) + e₁ k),
    ?_, hS k hden_ne⟩
  rw [Metric.mem_ball, Real.dist_eq, hcos0, hcos1]
  exact hclose

/-! ### 4. Cyclotomic integrality lemmas for quadratic and cubic root ratios -/

private lemma exists_pos_exp_pow_eq_one_of_rat {θ : ℝ} {q : ℚ} (hq : θ / Real.pi = (q : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (Complex.exp ((2 * θ : ℝ) * Complex.I)) ^ n = 1 := by
  refine ⟨q.den, q.pos, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hθ : θ = (q.num : ℝ) / (q.den : ℝ) * Real.pi := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast q.num_div_den.symm
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hq_eq] at hq
    field_simp [hpi] at hq ⊢
    linarith
  have harg : (q.den : ℂ) * ((2 * θ : ℝ) * Complex.I) =
      (q.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul : (q.den : ℝ) * (2 * θ) = (q.num : ℝ) * (2 * Real.pi) := by
      rw [hθ]; field_simp [hden_ne]
    have hmul_c : ((q.den : ℝ) * (2 * θ) : ℂ) = ((q.num : ℝ) * (2 * Real.pi) : ℂ) := by
      exact_mod_cast hmul
    push_cast at hmul_c ⊢
    linear_combination hmul_c * Complex.I
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

private lemma two_cos_eq_exp_add_inv (θ : ℝ) :
    ((2 * Real.cos (2 * θ) : ℝ) : ℂ) =
      Complex.exp ((2 * θ : ℝ) * Complex.I) + (Complex.exp ((2 * θ : ℝ) * Complex.I))⁻¹ := by
  have hcos : ((Real.cos (2 * θ) : ℝ) : ℂ) =
      (Complex.exp ((2 * θ : ℝ) * Complex.I) + Complex.exp (-((2 * θ : ℝ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    simp [neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hcos, ← Complex.exp_neg]
  ring

private lemma isIntegral_two_cos_of_rat {θ : ℝ} (hq : ∃ q : ℚ, θ / Real.pi = (q : ℝ)) :
    IsIntegral ℤ ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨n, hn, hpow⟩ := exists_pos_exp_pow_eq_one_of_rat hq
  set ζ : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hpow]
  have hζinv_int : IsIntegral ℤ ζ⁻¹ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [inv_pow, hpow]
  rw [two_cos_eq_exp_add_inv]
  exact hζ_int.add hζinv_int

/-- Niven's theorem for the elliptic angle of an integer `2 × 2` matrix with trace `τ`, positive
determinant `δ`, and `τ ^ 2 < 4 * δ`: if `arccos (τ / (2 √δ)) / π ∈ ℚ`, then
`τ ^ 2 ∈ {0, δ, 2 * δ, 3 * δ}`. -/
theorem quadratic_trace_sq_cases_of_rat_angle {τ δ : ℤ} (hδ : 0 < δ) (hΔ : τ ^ 2 < 4 * δ)
    (hrat : ∃ q : ℚ, Real.arccos ((τ : ℝ) / (2 * Real.sqrt (δ : ℝ))) / Real.pi = (q : ℝ)) :
    τ = 0 ∨ τ ^ 2 = δ ∨ τ ^ 2 = 2 * δ ∨ τ ^ 2 = 3 * δ := by
  set θ := Real.arccos ((τ : ℝ) / (2 * Real.sqrt (δ : ℝ)))
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Int.cast_pos.mpr hδ
  have hsqrt_pos : 0 < Real.sqrt (δ : ℝ) := Real.sqrt_pos.mpr hδ_pos
  have harg_le : |(τ : ℝ) / (2 * Real.sqrt (δ : ℝ))| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (δ : ℝ)),
      div_le_one (by positivity)]
    have hsq : ((τ : ℝ) ^ 2) < (2 * Real.sqrt (δ : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le]
      have : ((τ ^ 2 : ℤ) : ℝ) < ((4 * δ : ℤ) : ℝ) := Int.cast_lt.mpr hΔ
      push_cast at this; linarith
    nlinarith [sq_abs (τ : ℝ)]
  have hcos : Real.cos θ = (τ : ℝ) / (2 * Real.sqrt (δ : ℝ)) :=
    Real.cos_arccos (neg_le_of_abs_le harg_le) (le_of_abs_le harg_le)
  have h2cos : 2 * Real.cos (2 * θ) = ((τ : ℚ) ^ 2 / (δ : ℚ) - 2 : ℚ) := by
    rw [Real.cos_two_mul, hcos]
    push_cast
    rw [div_pow, mul_pow, Real.sq_sqrt hδ_pos.le]
    field_simp [hδ_pos.ne']
  have hint : IsIntegral ℤ (((((τ : ℚ) ^ 2 / (δ : ℚ) - 2 : ℚ) : ℝ) : ℂ)) := by
    rw [← h2cos]; exact isIntegral_two_cos_of_rat hrat
  have hint_q : IsIntegral ℤ ((((τ : ℚ) ^ 2 / (δ : ℚ) - 2 : ℚ) : ℂ)) := by
    simpa only [Complex.ofReal_ratCast] using hint
  obtain ⟨k, hk⟩ := hint_q.mem_range_ratCast_iff.mp ⟨(τ : ℚ) ^ 2 / (δ : ℚ) - 2, rfl⟩
  have hkq : (k : ℚ) = (τ : ℚ) ^ 2 / (δ : ℚ) - 2 := by exact_mod_cast hk
  have hdiv : (k + 2) * δ = τ ^ 2 := by
    have hδq : (δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hδ.ne'
    have hq' : ((k + 2 : ℤ) : ℚ) * (δ : ℚ) = (τ : ℚ) ^ 2 := by
      push_cast; rw [hkq]; field_simp [hδq]; ring
    exact_mod_cast hq'
  have hk_lo : -2 ≤ k := by nlinarith
  have hk_hi : k ≤ 1 := by nlinarith
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · left; nlinarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

end Papers.arxiv_2412_11319
