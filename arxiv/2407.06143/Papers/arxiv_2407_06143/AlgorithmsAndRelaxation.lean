module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v1),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_06143.Defs
public import Papers.arxiv_2407_06143.MipCorrectness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithms, Parabolic Relaxation, and Lookup Tables

Formalization of Section 3 (`method.tex`) and problem `(1)` (`introduction.tex`) of Göß, Burlacu,
and Martin (`arXiv:2407.06143v1`) under standard Lean axioms:

- **Binary Search (`alg:bin-search`)**: monotonicity of zero-objective MIP feasibility in `K`,
  exact floor-midpoint binary search `binSearchMin`, doubling warm-start `doublingUpperBound` /
  `doublingBinSearchMin`, and connection to `IsParabolicApprox`.
- **Practical Check Soundness (`alg:practice-para`)**: repaired `max` shift check
  `shiftParaboloids`, epigraph equivalence for `c_ε`, existence of attaining extrema on
  `BoxIntegral.Box.Icc D` for `ContinuousOn` functions, and full approximation soundness.
- **MINLP `(1)` and Parabolic Relaxation `(6)` (`prob:direct-approach-reformulated`,
  `subsec:para-relax`)**: mixed-integer domain `minlpMixedIntDomain` via `mixedIntPoints`,
  equivalent `max`/expanded relaxations, dual bound transfer (universal and `sInf`),
  `ε`-feasibility under `(C1)`, exact equivalence of the `both` strategy under `(C2)`, and
  auxiliary-variable two-sided relaxation for `f(x) ≤ 0`.
- **Lookup Tables & Unbounded Sine/Cosine (`subsec:lookup-table`, `re:unbounded-approx`)**: domain
  monotonicity, concatenation failure counterexample on overlapping domains, global `(C2)`
  propagation on `ℝ` from endpoint slopes, periodic concatenated approximations for `Real.sin`
  and `Real.cos`, and an explicit witness showing `quad < 0` alone does not suffice.
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open Set
open scoped NNReal

/-! ### Binary Search for Minimal Number of Paraboloids (`alg:bin-search`) -/

/-- Existence of a zero-objective feasible solution to the repaired MIP with `K` paraboloids. -/
def HasZeroObjApproxMip {n : ℕ} (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (L ε δ ν C : ℝ) (Δt Δd : Fin n → ℝ) (mt md : Fin n → ℕ) (M₁ M₂ : ℝ) (K : ℕ) : Prop :=
  ∃ (p : Fin K → Paraboloid n) (s v : Fin K → (Fin n → ℝ) → ℝ),
    IsApproxMipFeasible (n := n) (K := K) D f L ε δ ν C Δt Δd mt md M₁ M₂ p s v ∧
      approxMipObjective D Δd md v = 0

/-- Definitional equality for `HasZeroObjApproxMip`. -/
lemma hasZeroObjApproxMip_def {n : ℕ} (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (L ε δ ν C : ℝ) (Δt Δd : Fin n → ℝ) (mt md : Fin n → ℕ) (M₁ M₂ : ℝ) (K : ℕ) :
    HasZeroObjApproxMip D f L ε δ ν C Δt Δd mt md M₁ M₂ K =
      ∃ (p : Fin K → Paraboloid n) (s v : Fin K → (Fin n → ℝ) → ℝ),
        IsApproxMipFeasible (n := n) (K := K) D f L ε δ ν C Δt Δd mt md M₁ M₂ p s v ∧
          approxMipObjective D Δd md v = 0 := rfl

/-- Monotonicity of `HasZeroObjApproxMip` in `K` for `1 ≤ K₁ ≤ K₂`, obtained by duplicating
`(p 0, s 0, v 0)` onto indices `l ≥ K₁`. -/
theorem hasZeroObjApproxMip_mono {n : ℕ} {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ}
    {L ε δ ν C : ℝ} {Δt Δd : Fin n → ℝ} {mt md : Fin n → ℕ}
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    {M₁ M₂ : ℝ} {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (h : HasZeroObjApproxMip D f L ε δ ν C Δt Δd mt md M₁ M₂ K₁) :
    HasZeroObjApproxMip D f L ε δ ν C Δt Δd mt md M₁ M₂ K₂ := by
  classical
  obtain ⟨p, s, v, hfeas, hobj⟩ := h
  let l₀ : Fin K₁ := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hK₁⟩
  let idx : Fin K₂ → Fin K₁ := fun l ↦ if hl : (l : ℕ) < K₁ then ⟨l, hl⟩ else l₀
  have hidx_cast : ∀ j : Fin K₁, idx (Fin.castLE hK₁₂ j) = j := fun j ↦ by
    dsimp only [idx]; split_ifs with hl
    · rfl
    · exact absurd j.isLt hl
  refine ⟨fun l ↦ p (idx l), fun l ↦ s (idx l), fun l ↦ v (idx l),
    ⟨fun l ↦ hfeas.1 (idx l), fun t ht ↦ ?_, fun l ↦ hfeas.2.2.1 (idx l),
      fun l ↦ hfeas.2.2.2.1 (idx l), fun l ↦ hfeas.2.2.2.2.1 (idx l),
      fun l ↦ hfeas.2.2.2.2.2.1 (idx l), fun l ↦ hfeas.2.2.2.2.2.2.1 (idx l),
      fun l ↦ hfeas.2.2.2.2.2.2.2.1 (idx l), fun l ↦ hfeas.2.2.2.2.2.2.2.2 (idx l)⟩, ?_⟩
  · have hs_nn : ∀ l : Fin K₂, 0 ≤ s (idx l) t :=
      fun l ↦ (hfeas.2.2.2.2.2.2.2.1 (idx l) t ht).nonneg
    have hmap : ∑ j : Fin K₁, s j t =
        ∑ l ∈ Finset.univ.image (Fin.castLE hK₁₂), s (idx l) t := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hK₁₂ hab)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hidx_cast j]
    exact (hfeas.2.1 t ht).trans (hmap ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun l _ _ ↦ hs_nn l)
  · change ∑ l : Fin K₂, ∑ d ∈ gridHalfOpenFinset D Δd md, v (idx l) d = 0
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d hd ↦
      eq_zero_of_approxMipObjective_eq_zero hΔd hmd hfeas.2.2.2.2.2.2.2.2 hobj (idx l)
        ((mem_gridHalfOpenFinset_iff hΔd hmd).mp hd)

/-- Floor-midpoint binary search (`alg:bin-search`, `method.tex:33-53`) on `[lo, hi]`. -/
def binSearchMin (feasible : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (hi + lo) / 2
    if feasible mid then binSearchMin feasible lo mid else binSearchMin feasible (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

/-- Exactness and minimality of `binSearchMin`: when `lo ≤ hi`, `feasible hi = true`, and
`feasible` is monotone on `[lo, hi]`, `binSearchMin feasible lo hi` returns the minimal
`k* ∈ [lo, hi]` with `feasible k* = true`. -/
theorem binSearchMin_spec (feasible : ℕ → Bool) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : feasible hi = true)
    (hmono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → feasible a = true → feasible b = true) :
    let kStar := binSearchMin feasible lo hi
    lo ≤ kStar ∧ kStar ≤ hi ∧ feasible kStar = true ∧
      ∀ k, lo ≤ k → feasible k = true → kStar ≤ k := by
  dsimp only
  generalize hd : hi - lo = d
  induction d using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [binSearchMin]
    split_ifs with hlt
    · dsimp only
      have hmid_lo : lo ≤ (hi + lo) / 2 := by omega
      have hmid_hi : (hi + lo) / 2 < hi := by omega
      split_ifs with hmid
      · have hih := ih ((hi + lo) / 2 - lo) (by omega) hmid_lo hmid
          (fun a b ha hab hb ↦ hmono a b ha hab (hb.trans hmid_hi.le)) rfl
        refine ⟨hih.1, hih.2.1.trans hmid_hi.le, hih.2.2.1, fun k hk hk_t ↦ ?_⟩
        by_cases hk_le : k ≤ (hi + lo) / 2
        · exact hih.2.2.2 k hk hk_t
        · exact hih.2.1.trans (by omega)
      · have hmid_f : feasible ((hi + lo) / 2) = false := Bool.eq_false_iff.mpr hmid
        have hih := ih (hi - ((hi + lo) / 2 + 1)) (by omega) (by omega) hhi
          (fun a b ha hab hb ↦ hmono a b (hmid_lo.trans (by omega)) hab hb) rfl
        refine ⟨by omega, hih.2.1, hih.2.2.1, fun k hk hk_t ↦ ?_⟩
        by_cases hk_le : k ≤ (hi + lo) / 2
        · have hcontra := hmono k ((hi + lo) / 2) hk hk_le hmid_hi.le hk_t
          rw [hmid_f] at hcontra; cases hcontra
        · exact hih.2.2.2 k (by omega) hk_t
    · obtain rfl : lo = hi := by omega
      exact ⟨le_rfl, le_rfl, hhi, fun k hk _ ↦ hk⟩

/-- Doubling warm-start search (`method.tex:28-31`) from `k` up to `Kbar`. -/
def doublingUpperBound (feasible : ℕ → Bool) (k Kbar : ℕ) : ℕ :=
  if hk : 0 < k ∧ k < Kbar then
    if feasible k then k else doublingUpperBound feasible (min (2 * k) Kbar) Kbar
  else Kbar
termination_by Kbar - k
decreasing_by omega

/-- Specification of `doublingUpperBound`: under `1 ≤ k ≤ Kbar` and `feasible Kbar = true`, it
returns `kHi ∈ [k, Kbar]` with `feasible kHi = true`. -/
theorem doublingUpperBound_spec (feasible : ℕ → Bool) {k Kbar : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ Kbar) (hKbar : feasible Kbar = true) :
    let kHi := doublingUpperBound feasible k Kbar
    k ≤ kHi ∧ kHi ≤ Kbar ∧ feasible kHi = true := by
  dsimp only
  generalize hd : Kbar - k = d
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rw [doublingUpperBound]
    split_ifs with hcond hk
    · exact ⟨le_rfl, hk_le, hk⟩
    · have hstep := ih (Kbar - min (2 * k) Kbar) (by omega) (by omega) (min_le_right _ _) rfl
      exact ⟨le_trans (by omega) hstep.1, hstep.2.1, hstep.2.2⟩
    · obtain rfl : k = Kbar := by omega
      exact ⟨le_rfl, le_rfl, hKbar⟩

/-- Combined doubling warm-start and floor-midpoint binary search (`method.tex:28-53`). -/
def doublingBinSearchMin (feasible : ℕ → Bool) (Kbar : ℕ) : ℕ :=
  binSearchMin feasible 1 (doublingUpperBound feasible 1 Kbar)

/-- Specification and equivalence of `doublingBinSearchMin` with `binSearchMin`. -/
theorem doublingBinSearchMin_spec (feasible : ℕ → Bool) {Kbar : ℕ} (hKbar_pos : 1 ≤ Kbar)
    (hKbar : feasible Kbar = true)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ Kbar → feasible a = true → feasible b = true) :
    let kStar := doublingBinSearchMin feasible Kbar
    1 ≤ kStar ∧ kStar ≤ Kbar ∧ feasible kStar = true ∧
      (∀ k, 1 ≤ k → feasible k = true → kStar ≤ k) ∧
      kStar = binSearchMin feasible 1 Kbar := by
  dsimp only [doublingBinSearchMin]
  have hup := doublingUpperBound_spec feasible le_rfl hKbar_pos hKbar
  have hlo_up := binSearchMin_spec feasible hup.1 hup.2.2
    (fun a b ha hab hb ↦ hmono a b ha hab (hb.trans hup.2.1))
  have hlo_full := binSearchMin_spec feasible hKbar_pos hKbar hmono
  exact ⟨hlo_up.1, hlo_up.2.1.trans hup.2.1, hlo_up.2.2.1, hlo_up.2.2.2,
    le_antisymm (hlo_up.2.2.2 _ hlo_full.1 hlo_full.2.2.1)
      (hlo_full.2.2.2 _ hlo_up.1 hlo_up.2.2.1)⟩

/-- Connecting `binSearchMin` on `HasZeroObjApproxMip` to `IsApproxMipFeasible`,
`isParabolicApprox_of_isApproxMipFeasible_zeroObj`, and minimality of `kStar`. -/
theorem mipBinSearch_isParabolicApprox_and_minimal {n : ℕ} [NeZero n]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ ν C : ℝ} {Δt Δd : Fin n → ℝ} {mt md : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    (hΔd_bound : ∀ i, Δd i ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    {M₁ M₂ : ℝ} {Kbar : ℕ} (hKbar_pos : 1 ≤ Kbar)
    (hKbar_feas : HasZeroObjApproxMip D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ Kbar)
    (feasible : ℕ → Bool)
    (hfeas_iff : ∀ K, 1 ≤ K → K ≤ Kbar →
      (feasible K = true ↔ HasZeroObjApproxMip D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ K)) :
    let kStar := binSearchMin feasible 1 Kbar
    1 ≤ kStar ∧ kStar ≤ Kbar ∧
      (∃ (p : Fin kStar → Paraboloid n) (s v : Fin kStar → (Fin n → ℝ) → ℝ),
        IsApproxMipFeasible (n := n) (K := kStar)
          D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v ∧
        approxMipObjective D Δd md v = 0 ∧
        ∀ [NeZero kStar], IsParabolicApprox p f (BoxIntegral.Box.Icc D) ε) ∧
      ∀ K, 1 ≤ K → HasZeroObjApproxMip D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ K →
        kStar ≤ K := by
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ Kbar → feasible a = true → feasible b = true := by
    intro a b ha hab hb hfa
    rw [hfeas_iff b (ha.trans hab) hb]
    exact hasZeroObjApproxMip_mono hΔd hmd ha hab ((hfeas_iff a ha (hab.trans hb)).mp hfa)
  have hspec := binSearchMin_spec feasible hKbar_pos
    ((hfeas_iff Kbar hKbar_pos le_rfl).mpr hKbar_feas) hmono
  set kStar := binSearchMin feasible 1 Kbar
  obtain ⟨p, s, v, hfeas, hobj⟩ := (hfeas_iff kStar hspec.1 hspec.2.1).mp hspec.2.2.1
  refine ⟨hspec.1, hspec.2.1, ⟨p, s, v, hfeas, hobj, ?_⟩, fun K hK hKf ↦ ?_⟩
  · intro instK
    exact isParabolicApprox_of_isApproxMipFeasible_zeroObj hL hf hΔt hmt hΔt_sum
      hΔd hmd hΔd_bound hfeas hobj
  · by_cases hK_le : K ≤ Kbar
    · exact hspec.2.2.2 K hK ((hfeas_iff K hK hK_le).mpr hKf)
    · exact hspec.2.1.trans (le_of_not_ge hK_le)

/-! ### Practical Check Algorithm Soundness (`alg:practice-para`) -/

/-- Shift each paraboloid `p l` vertically by `-c l`, corresponding to `alg:practice-para:97`.
-/
def shiftParaboloids {n K : ℕ} (p : Fin K → Paraboloid n) (c : Fin K → ℝ) :
    Fin K → Paraboloid n :=
  fun l ↦ (p l).shift (-c l)

/-- Evaluating a shifted paraboloid subtracts `c l`. -/
@[simp]
lemma shiftParaboloids_apply {n K : ℕ} (p : Fin K → Paraboloid n) (c : Fin K → ℝ)
    (l : Fin K) (x : Fin n → ℝ) : shiftParaboloids p c l x = p l x - c l := by
  simp [shiftParaboloids, sub_eq_add_neg]

/-- Soundness of the repaired `max` check in `alg:practice-para:91`: if
`p l x - f x ≤ c l` for all `x ∈ D` and `l`, then `shiftParaboloids p c` satisfies `(C2)`. -/
theorem practicalCheck_max_shift_underestimator {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin K → ℝ} (hc : ∀ l : Fin K, ∀ x ∈ D, p l x - f x ≤ c l) :
    IsOneSidedUnderestimator (shiftParaboloids p c) f D :=
  isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ by
    rw [shiftParaboloids_apply]; linarith [hc l x hx]

/-- When `c l ≤ 0` (`T`-bound holds in `alg:practice-para`), `p` itself satisfies `(C2)` and
shifting by `-c l ≥ 0` tightens each paraboloid upward. -/
theorem practicalCheck_nonpos_shift_preserves {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin K → ℝ} (hc : ∀ l : Fin K, ∀ x ∈ D, p l x - f x ≤ c l)
    (hc_nonpos : ∀ l : Fin K, c l ≤ 0) :
    IsOneSidedUnderestimator p f D ∧ ∀ l : Fin K, ∀ x : Fin n → ℝ,
      p l x ≤ shiftParaboloids p c l x :=
  ⟨isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ by linarith [hc l x hx, hc_nonpos l],
    fun l x ↦ by rw [shiftParaboloids_apply]; linarith [hc_nonpos l]⟩

/-- Epigraph minimization equivalence for the `(C1)` check (`alg:practice-para:98`). -/
theorem isMinOn_epigraph_iff_isMinOn_maxParaboloid {n K : ℕ} [NeZero K]
    (p' : Fin K → Paraboloid n) (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ))
    (ε : ℝ) (xStar : Fin n → ℝ) :
    IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - (f q.1 - ε))
        {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, p' l q.1 ≤ q.2}
        (xStar, maxParaboloid p' xStar) ↔
      IsMinOn (fun x ↦ maxParaboloid p' x - (f x - ε)) D xStar := by
  constructor
  · intro hmin x hx
    have hmem : (x, maxParaboloid p' x) ∈
        {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, p' l q.1 ≤ q.2} :=
      ⟨hx, fun l ↦ le_maxParaboloid p' l x⟩
    exact hmin hmem
  · intro hmin q hq
    exact (hmin hq.1).trans (sub_le_sub_right (maxParaboloid_le_iff.mpr hq.2) _)

/-- Universal epigraph nonnegativity is equivalent to `(C1)` (`IsEpsBelowApprox`). -/
theorem practicalCheck_cEps_forall_iff {n K : ℕ} [NeZero K]
    (p' : Fin K → Paraboloid n) (f : (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) (ε : ℝ) :
    (∀ q ∈ {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, p' l q.1 ≤ q.2},
        0 ≤ q.2 - (f q.1 - ε)) ↔
      IsEpsBelowApprox p' f D ε := by
  refine ⟨fun h x hx ↦ ?_, fun h q hq ↦ ?_⟩
  · have hmem : (x, maxParaboloid p' x) ∈
        {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, p' l q.1 ≤ q.2} :=
      ⟨hx, fun l ↦ le_maxParaboloid p' l x⟩
    linarith [h (x, maxParaboloid p' x) hmem]
  · linarith [h q.1 hq.1, maxParaboloid_le_iff.mpr hq.2]

/-- Nonnegativity of an epigraph minimizer `c_ε = yMin - (f xMin - ε)` is equivalent to `(C1)`.
-/
theorem practicalCheck_cEps_iff {n K : ℕ} [NeZero K]
    {p' : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {ε : ℝ} {xMin : Fin n → ℝ} {yMin : ℝ}
    (hxMin : xMin ∈ D) (hyMin : ∀ l : Fin K, p' l xMin ≤ yMin)
    (hmin : IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - (f q.1 - ε))
      {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, p' l q.1 ≤ q.2} (xMin, yMin)) :
    0 ≤ yMin - (f xMin - ε) ↔ IsEpsBelowApprox p' f D ε := by
  rw [← practicalCheck_cEps_forall_iff]
  exact ⟨fun hc q hq ↦ hc.trans (hmin hq), fun h ↦ h (xMin, yMin) ⟨hxMin, hyMin⟩⟩

/-- On a nonempty compact box `BoxIntegral.Box.Icc D` with `ContinuousOn f (Box.Icc D)`, the
attaining extrema `c l` and `c_ε` in `alg:practice-para` exist, and `0 ≤ c_ε` characterizes
`(C1)` for the shifted paraboloids. -/
theorem exists_practicalCheck_bounds {n K : ℕ} [NeZero K]
    (D : BoxIntegral.Box (Fin n)) (p : Fin K → Paraboloid n) (f : (Fin n → ℝ) → ℝ)
    (hf : ContinuousOn f (BoxIntegral.Box.Icc D)) (ε : ℝ) :
    ∃ (c : Fin K → ℝ) (xMax : Fin K → Fin n → ℝ) (xMin : Fin n → ℝ) (cEps : ℝ),
      (∀ l : Fin K, xMax l ∈ BoxIntegral.Box.Icc D ∧
        IsMaxOn (fun x ↦ p l x - f x) (BoxIntegral.Box.Icc D) (xMax l) ∧
        c l = p l (xMax l) - f (xMax l)) ∧
      xMin ∈ BoxIntegral.Box.Icc D ∧
      IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - (f q.1 - ε))
          {q : (Fin n → ℝ) × ℝ | q.1 ∈ BoxIntegral.Box.Icc D ∧
            ∀ l, shiftParaboloids p c l q.1 ≤ q.2}
          (xMin, maxParaboloid (shiftParaboloids p c) xMin) ∧
      cEps = maxParaboloid (shiftParaboloids p c) xMin - (f xMin - ε) ∧
      (0 ≤ cEps ↔ IsEpsBelowApprox (shiftParaboloids p c) f (BoxIntegral.Box.Icc D) ε) := by
  have hcomp : IsCompact (BoxIntegral.Box.Icc D) := by
    rw [BoxIntegral.Box.Icc_def]
    exact isCompact_Icc
  have hne : (BoxIntegral.Box.Icc D).Nonempty := ⟨D.lower, BoxIntegral.Box.lower_mem_Icc D⟩
  choose xMax hxMax_mem hxMax_isMax using fun l : Fin K ↦
    hcomp.exists_isMaxOn hne ((p l).continuous.continuousOn.sub hf)
  let c : Fin K → ℝ := fun l ↦ p l (xMax l) - f (xMax l)
  let p' : Fin K → Paraboloid n := shiftParaboloids p c
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ := hcomp.exists_isMinOn hne
    ((continuous_maxParaboloid p').continuousOn.sub (hf.sub continuousOn_const))
  have hepi : IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - (f q.1 - ε))
      {q : (Fin n → ℝ) × ℝ | q.1 ∈ BoxIntegral.Box.Icc D ∧ ∀ l, p' l q.1 ≤ q.2}
      (xMin, maxParaboloid p' xMin) :=
    (isMinOn_epigraph_iff_isMinOn_maxParaboloid p' f (BoxIntegral.Box.Icc D) ε xMin).mpr hxMin_min
  refine ⟨c, xMax, xMin, maxParaboloid p' xMin - (f xMin - ε),
    fun l ↦ ⟨hxMax_mem l, hxMax_isMax l, rfl⟩, hxMin_mem, hepi, rfl,
    practicalCheck_cEps_iff hxMin_mem (fun l ↦ le_maxParaboloid p' l xMin) hepi⟩

/-- Overall soundness of `alg:practice-para`: whenever the repaired `max` shift and `c_ε ≥ 0`
checks succeed, `shiftParaboloids p c` is an `ε`-parabolic approximation on `D`. -/
theorem practicalAlg_soundness {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {ε : ℝ} {c : Fin K → ℝ} (hc : ∀ l : Fin K, ∀ x ∈ D, p l x - f x ≤ c l)
    {xMin : Fin n → ℝ} {yMin : ℝ} (hxMin : xMin ∈ D)
    (hyMin : ∀ l : Fin K, shiftParaboloids p c l xMin ≤ yMin)
    (hmin : IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ q.2 - (f q.1 - ε))
      {q : (Fin n → ℝ) × ℝ | q.1 ∈ D ∧ ∀ l, shiftParaboloids p c l q.1 ≤ q.2} (xMin, yMin))
    (hcEps : 0 ≤ yMin - (f xMin - ε)) :
    IsParabolicApprox (shiftParaboloids p c) f D ε :=
  ⟨(practicalCheck_cEps_iff hxMin hyMin hmin).mp hcEps,
    practicalCheck_max_shift_underestimator hc⟩

/-! ### MINLP `(1)` and Parabolic Relaxation `(6)` (`prob:direct-approach-reformulated`) -/

/-- Mixed-integer domain `Ω = [xLo, xHi] ∩ (ℤ^pInt × ℝ^(n - pInt))` in MINLP `(1)`. -/
def minlpMixedIntDomain {n : ℕ} (xLo xHi : Fin n → ℝ) (pInt : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc xLo xHi ∩ mixedIntPoints {i : Fin n | (i : ℕ) < pInt}

/-- Membership characterization for `minlpMixedIntDomain`. -/
@[simp]
lemma mem_minlpMixedIntDomain_iff {n : ℕ} {xLo xHi : Fin n → ℝ} {pInt : ℕ} {x : Fin n → ℝ} :
    x ∈ minlpMixedIntDomain xLo xHi pInt ↔
      x ∈ Set.Icc xLo xHi ∧ ∀ i : Fin n, (i : ℕ) < pInt → ∃ z : ℤ, (z : ℝ) = x i := by
  simp [minlpMixedIntDomain, mem_mixedIntPoints_iff]

/-- Every point of `minlpMixedIntDomain xLo xHi pInt` lies in `Set.Icc xLo xHi`. -/
lemma minlpMixedIntDomain_subset_Icc {n : ℕ} (xLo xHi : Fin n → ℝ) (pInt : ℕ) :
    minlpMixedIntDomain xLo xHi pInt ⊆ Set.Icc xLo xHi := Set.inter_subset_left

/-- Feasible set of the original MINLP `(1)` (`introduction.tex:6-15`). -/
def MinlpFeasible {n : ℕ} {J : Type*} (Ω : Set (Fin n → ℝ)) (yLo yHi : J → ℝ)
    (f : J → (Fin n → ℝ) → ℝ) : Set ((Fin n → ℝ) × (J → ℝ)) :=
  {xy | xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧ ∀ j : J, f j xy.1 ≤ xy.2 j}

/-- Membership characterization for `MinlpFeasible`. -/
@[simp]
lemma mem_minlpFeasible_iff {n : ℕ} {J : Type*} {Ω : Set (Fin n → ℝ)} {yLo yHi : J → ℝ}
    {f : J → (Fin n → ℝ) → ℝ} {xy : (Fin n → ℝ) × (J → ℝ)} :
    xy ∈ MinlpFeasible Ω yLo yHi f ↔
      xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧ ∀ j : J, f j xy.1 ≤ xy.2 j := Iff.rfl

/-- Feasible set of the un-reformulated max-paraboloid relaxation (`method.tex:120-124`). -/
def ParabolicMaxRelaxFeasible {n : ℕ} {J : Type*} (Ω : Set (Fin n → ℝ)) (yLo yHi : J → ℝ)
    {K : J → ℕ} [∀ j, NeZero (K j)] (p : ∀ j : J, Fin (K j) → Paraboloid n) :
    Set ((Fin n → ℝ) × (J → ℝ)) :=
  {xy | xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧ ∀ j : J, maxParaboloid (p j) xy.1 ≤ xy.2 j}

/-- Membership characterization for `ParabolicMaxRelaxFeasible`. -/
@[simp]
lemma mem_parabolicMaxRelaxFeasible_iff {n : ℕ} {J : Type*} {Ω : Set (Fin n → ℝ)}
    {yLo yHi : J → ℝ} {K : J → ℕ} [∀ j, NeZero (K j)]
    {p : ∀ j : J, Fin (K j) → Paraboloid n} {xy : (Fin n → ℝ) × (J → ℝ)} :
    xy ∈ ParabolicMaxRelaxFeasible Ω yLo yHi p ↔
      xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧ ∀ j : J, maxParaboloid (p j) xy.1 ≤ xy.2 j :=
  Iff.rfl

/-- Feasible set of the reformulated parabolic relaxation `(6)`
(`prob:direct-approach-reformulated`, `method.tex:126-133`). -/
def ParabolicRelaxFeasible {n : ℕ} {J : Type*} (Ω : Set (Fin n → ℝ)) (yLo yHi : J → ℝ)
    {K : J → ℕ} (p : ∀ j : J, Fin (K j) → Paraboloid n) :
    Set ((Fin n → ℝ) × (J → ℝ)) :=
  {xy | xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧ ∀ j : J, ∀ l : Fin (K j), p j l xy.1 ≤ xy.2 j}

/-- Membership characterization for `ParabolicRelaxFeasible`. -/
@[simp]
lemma mem_parabolicRelaxFeasible_iff {n : ℕ} {J : Type*} {Ω : Set (Fin n → ℝ)}
    {yLo yHi : J → ℝ} {K : J → ℕ} {p : ∀ j : J, Fin (K j) → Paraboloid n}
    {xy : (Fin n → ℝ) × (J → ℝ)} :
    xy ∈ ParabolicRelaxFeasible Ω yLo yHi p ↔
      xy.1 ∈ Ω ∧ xy.2 ∈ Set.Icc yLo yHi ∧
        ∀ j : J, ∀ l : Fin (K j), p j l xy.1 ≤ xy.2 j := Iff.rfl

/-- Feasible set of the `both` strategy (`method.tex:144`), keeping both `f_j(x) ≤ y_j` and
all parabolic inequalities `p_j^l(x) ≤ y_j`. -/
def ParabolicBothFeasible {n : ℕ} {J : Type*} (Ω : Set (Fin n → ℝ)) (yLo yHi : J → ℝ)
    (f : J → (Fin n → ℝ) → ℝ) {K : J → ℕ} (p : ∀ j : J, Fin (K j) → Paraboloid n) :
    Set ((Fin n → ℝ) × (J → ℝ)) :=
  {xy | xy ∈ MinlpFeasible Ω yLo yHi f ∧ ∀ j : J, ∀ l : Fin (K j), p j l xy.1 ≤ xy.2 j}

/-- Membership characterization for `ParabolicBothFeasible`. -/
@[simp]
lemma mem_parabolicBothFeasible_iff {n : ℕ} {J : Type*} {Ω : Set (Fin n → ℝ)}
    {yLo yHi : J → ℝ} {f : J → (Fin n → ℝ) → ℝ} {K : J → ℕ}
    {p : ∀ j : J, Fin (K j) → Paraboloid n} {xy : (Fin n → ℝ) × (J → ℝ)} :
    xy ∈ ParabolicBothFeasible Ω yLo yHi f p ↔
      xy ∈ MinlpFeasible Ω yLo yHi f ∧ ∀ j : J, ∀ l : Fin (K j), p j l xy.1 ≤ xy.2 j :=
  Iff.rfl

/-- Equivalence between the max-formulation and the expanded formulation `(6)`
(`method.tex:125`). -/
theorem parabolicMaxRelaxFeasible_iff_parabolicRelaxFeasible {n : ℕ} {J : Type*}
    (Ω : Set (Fin n → ℝ)) (yLo yHi : J → ℝ) {K : J → ℕ} [∀ j, NeZero (K j)]
    (p : ∀ j : J, Fin (K j) → Paraboloid n) (xy : (Fin n → ℝ) × (J → ℝ)) :
    xy ∈ ParabolicMaxRelaxFeasible Ω yLo yHi p ↔ xy ∈ ParabolicRelaxFeasible Ω yLo yHi p := by
  simp only [mem_parabolicMaxRelaxFeasible_iff, mem_parabolicRelaxFeasible_iff,
    maxParaboloid_le_iff]

/-- Under `(C2)` on `D ⊇ Ω`, `(6)` is a valid relaxation of MINLP `(1)`. -/
theorem minlpFeasible_subset_parabolicRelaxFeasible {n : ℕ} {J : Type*}
    {Ω D : Set (Fin n → ℝ)} (hD : Ω ⊆ D) (yLo yHi : J → ℝ) {f : J → (Fin n → ℝ) → ℝ}
    {K : J → ℕ} [∀ j, NeZero (K j)] {p : ∀ j : J, Fin (K j) → Paraboloid n}
    (hc2 : ∀ j : J, IsOneSidedUnderestimator (p j) (f j) D) :
    MinlpFeasible Ω yLo yHi f ⊆ ParabolicRelaxFeasible Ω yLo yHi p := fun xy hxy ↦
  ⟨hxy.1, hxy.2.1, fun j l ↦
    (le_maxParaboloid (p j) l xy.1).trans (((hc2 j) xy.1 (hD hxy.1)).trans (hxy.2.2 j))⟩

/-- Universal dual bound transfer: every lower bound on `c(x)` over `(6)` transfers to `(1)`.
-/
theorem parabolicRelax_dual_bound_forall {n : ℕ} {J : Type*}
    {Ω D : Set (Fin n → ℝ)} (hD : Ω ⊆ D) (yLo yHi : J → ℝ) {f : J → (Fin n → ℝ) → ℝ}
    {K : J → ℕ} [∀ j, NeZero (K j)] {p : ∀ j : J, Fin (K j) → Paraboloid n}
    (hc2 : ∀ j : J, IsOneSidedUnderestimator (p j) (f j) D)
    {c : (Fin n → ℝ) → ℝ} {lb : ℝ}
    (hlb : ∀ xy ∈ ParabolicRelaxFeasible Ω yLo yHi p, lb ≤ c xy.1) :
    ∀ xy ∈ MinlpFeasible Ω yLo yHi f, lb ≤ c xy.1 :=
  fun xy hxy ↦ hlb xy (minlpFeasible_subset_parabolicRelaxFeasible hD yLo yHi hc2 hxy)

/-- Infimum dual bound: under `(C2)` on `D ⊇ Ω`, nonemptiness of `(1)`, and boundedness below
of `(6)`, the optimal value of `(6)` lower-bounds the optimal value of `(1)`. -/
theorem parabolicRelax_dual_bound {n : ℕ} {J : Type*}
    {Ω D : Set (Fin n → ℝ)} (hD : Ω ⊆ D) (yLo yHi : J → ℝ) {f : J → (Fin n → ℝ) → ℝ}
    {K : J → ℕ} [∀ j, NeZero (K j)] {p : ∀ j : J, Fin (K j) → Paraboloid n}
    (hc2 : ∀ j : J, IsOneSidedUnderestimator (p j) (f j) D) (c : (Fin n → ℝ) → ℝ)
    (hne : (MinlpFeasible Ω yLo yHi f).Nonempty)
    (hbdd : BddBelow ((fun xy : (Fin n → ℝ) × (J → ℝ) ↦ c xy.1) ''
      ParabolicRelaxFeasible Ω yLo yHi p)) :
    sInf ((fun xy : (Fin n → ℝ) × (J → ℝ) ↦ c xy.1) '' ParabolicRelaxFeasible Ω yLo yHi p) ≤
      sInf ((fun xy : (Fin n → ℝ) × (J → ℝ) ↦ c xy.1) '' MinlpFeasible Ω yLo yHi f) :=
  csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (minlpFeasible_subset_parabolicRelaxFeasible hD yLo yHi hc2))

/-- `ε`-feasibility of `(6)` under `(C1)` on `D ⊇ Ω`: any solution `(x, y)` of `(6)` satisfies
`f_j(x) ≤ y_j + ε` for every `j`. -/
theorem parabolicRelax_eps_feasible {n : ℕ} {J : Type*}
    {Ω D : Set (Fin n → ℝ)} (hD : Ω ⊆ D) {yLo yHi : J → ℝ} {f : J → (Fin n → ℝ) → ℝ}
    {K : J → ℕ} [∀ j, NeZero (K j)] {p : ∀ j : J, Fin (K j) → Paraboloid n} {ε : ℝ}
    (hc1 : ∀ j : J, IsEpsBelowApprox (p j) (f j) D ε)
    {xy : (Fin n → ℝ) × (J → ℝ)} (hxy : xy ∈ ParabolicRelaxFeasible Ω yLo yHi p) (j : J) :
    f j xy.1 ≤ xy.2 j + ε := by
  linarith [(hc1 j) xy.1 (hD hxy.1), maxParaboloid_le_iff.mpr (hxy.2.2 j)]

/-- Exact equivalence of the `both` strategy (`method.tex:144`) with MINLP `(1)` under `(C2)`. -/
theorem parabolicBothFeasible_iff_minlpFeasible {n : ℕ} {J : Type*}
    {Ω D : Set (Fin n → ℝ)} (hD : Ω ⊆ D) (yLo yHi : J → ℝ) {f : J → (Fin n → ℝ) → ℝ}
    {K : J → ℕ} [∀ j, NeZero (K j)] {p : ∀ j : J, Fin (K j) → Paraboloid n}
    (hc2 : ∀ j : J, IsOneSidedUnderestimator (p j) (f j) D) (xy : (Fin n → ℝ) × (J → ℝ)) :
    xy ∈ ParabolicBothFeasible Ω yLo yHi f p ↔ xy ∈ MinlpFeasible Ω yLo yHi f :=
  ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (minlpFeasible_subset_parabolicRelaxFeasible hD yLo yHi hc2 h).2.2⟩⟩

/-- Auxiliary-variable two-sided relaxation (`method.tex:148-152`) for `f(x) ≤ 0`:
under parabolic approximations `pLo` for `f` (`ε₁`) and `pHi` for `-f` (`ε₂`), replacing
`f(x) ≤ 0` with `z ≤ 0`, `pLo l x ≤ z`, `pHi l x ≤ -z` is a valid relaxation and enforces
`|f x - z| ≤ max ε₁ ε₂` and `f x ≤ ε₁`. -/
theorem auxVar_twoSided_relaxation {n K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    {pLo : Fin K₁ → Paraboloid n} {pHi : Fin K₂ → Paraboloid n}
    {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} {ε₁ ε₂ : ℝ}
    (hlo : IsParabolicApprox pLo f D ε₁)
    (hhi : IsParabolicApprox pHi (fun x ↦ -f x) D ε₂) :
    (∀ x ∈ D, f x ≤ 0 →
      ∃ z : ℝ, z ≤ 0 ∧ (∀ l : Fin K₁, pLo l x ≤ z) ∧ (∀ l : Fin K₂, pHi l x ≤ -z)) ∧
    (∀ x ∈ D, ∀ z : ℝ, z ≤ 0 → (∀ l : Fin K₁, pLo l x ≤ z) → (∀ l : Fin K₂, pHi l x ≤ -z) →
      |f x - z| ≤ max ε₁ ε₂ ∧ f x ≤ ε₁) := by
  refine ⟨fun x hx hfx ↦ ⟨f x, hfx, fun l ↦ (le_maxParaboloid pLo l x).trans (hlo.2 x hx),
    fun l ↦ (le_maxParaboloid pHi l x).trans (hhi.2 x hx)⟩, fun x hx z hz h1 h2 ↦ ?_⟩
  have hmax_lo : maxParaboloid pLo x ≤ z := maxParaboloid_le_iff.mpr h1
  have hmax_hi : maxParaboloid pHi x ≤ -z := maxParaboloid_le_iff.mpr h2
  refine ⟨abs_sub_le_iff.mpr ⟨(by linarith [hlo.1 x hx] : f x - z ≤ ε₁).trans
    (le_max_left ε₁ ε₂), (by linarith [hhi.1 x hx] : z - f x ≤ ε₂).trans
    (le_max_right ε₁ ε₂)⟩, by linarith [hlo.1 x hx]⟩

/-! ### Lookup Tables and Periodic Unbounded Approximations (`subsec:lookup-table`,
`re:unbounded-approx`) -/

/-- Domain restriction preserves `(C1)` (`IsEpsBelowApprox`). -/
theorem IsEpsBelowApprox.mono_domain {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D D' : Set (Fin n → ℝ)} {ε : ℝ}
    (h : IsEpsBelowApprox p f D ε) (hsub : D' ⊆ D) : IsEpsBelowApprox p f D' ε :=
  fun x hx ↦ h x (hsub hx)

/-- Domain restriction preserves `(C2)` (`IsOneSidedUnderestimator`). -/
theorem IsOneSidedUnderestimator.mono_domain {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D D' : Set (Fin n → ℝ)}
    (h : IsOneSidedUnderestimator p f D) (hsub : D' ⊆ D) : IsOneSidedUnderestimator p f D' :=
  fun x hx ↦ h x (hsub hx)

/-- Domain restriction preserves `IsParabolicApprox` (`method.tex:217`). -/
theorem IsParabolicApprox.mono_domain {n K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid n} {f : (Fin n → ℝ) → ℝ} {D D' : Set (Fin n → ℝ)} {ε : ℝ}
    (h : IsParabolicApprox p f D ε) (hsub : D' ⊆ D) : IsParabolicApprox p f D' ε :=
  ⟨h.1.mono_domain hsub, h.2.mono_domain hsub⟩

/-- Counterexample (`method.tex:225-228`): concatenating valid parabolic approximations of
`f(x) = x₀²` on `[-1, 0]` and `[0, 1]` that touch `f` at `0` fails `(C2)` on `[-1, 1]`. -/
theorem not_isOneSidedUnderestimator_union_counterexample :
    ∃ (f : (Fin 1 → ℝ) → ℝ) (p₁ p₂ : Paraboloid 1),
      IsParabolicApprox ![p₁] f (Set.Icc (fun _ ↦ -1) (fun _ ↦ 0)) 2 ∧
      IsParabolicApprox ![p₂] f (Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)) 2 ∧
      ¬ IsOneSidedUnderestimator ![p₁, p₂] f (Set.Icc (fun _ ↦ -1) (fun _ ↦ 1)) := by
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
  let p₁ : Paraboloid 1 := ⟨0, fun _ ↦ 1, 0⟩
  let p₂ : Paraboloid 1 := ⟨0, fun _ ↦ -1, 0⟩
  have hp₁ : ∀ x : Fin 1 → ℝ, p₁ x = x 0 := fun x ↦ by simp [p₁, Paraboloid.apply_eq]
  have hp₂ : ∀ x : Fin 1 → ℝ, p₂ x = -x 0 := fun x ↦ by simp [p₂, Paraboloid.apply_eq]
  refine ⟨f, p₁, p₂, ⟨isEpsBelowApprox_iff.mpr fun x hx ↦ ?_,
    isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ ?_⟩,
    ⟨isEpsBelowApprox_iff.mpr fun x hx ↦ ?_,
      isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ ?_⟩, fun hc2 ↦ ?_⟩
  · have h0 : (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 0 := ⟨hx.1 0, hx.2 0⟩
    exact (by rw [hp₁]; dsimp only [f]; nlinarith : f x - 2 ≤ p₁ x).trans
      (le_maxParaboloid ![p₁] 0 x)
  · obtain rfl : l = 0 := Subsingleton.elim l 0
    have h0 : (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 0 := ⟨hx.1 0, hx.2 0⟩
    change (![p₁] 0) x ≤ f x; rw [Matrix.cons_val_zero, hp₁]; dsimp only [f]; nlinarith
  · have h0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := ⟨hx.1 0, hx.2 0⟩
    exact (by rw [hp₂]; dsimp only [f]; nlinarith : f x - 2 ≤ p₂ x).trans
      (le_maxParaboloid ![p₂] 0 x)
  · obtain rfl : l = 0 := Subsingleton.elim l 0
    have h0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := ⟨hx.1 0, hx.2 0⟩
    change (![p₂] 0) x ≤ f x; rw [Matrix.cons_val_zero, hp₂]; dsimp only [f]; nlinarith
  · have hbound := (isOneSidedUnderestimator_iff_forall.mp hc2) 0
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    rw [Matrix.cons_val_zero, hp₁] at hbound; dsimp only [f] at hbound; norm_num at hbound

/-- Horizontal translation of a 1D paraboloid `p` by `c`, representing `x ↦ p (fun _ ↦ x 0 - c)`.
-/
def Paraboloid.translate1D (p : Paraboloid 1) (c : ℝ) : Paraboloid 1 where
  quad := p.quad
  lin := fun _ ↦ -2 * p.quad 0 * c + p.lin 0
  const := p.quad 0 * c ^ 2 - p.lin 0 * c + p.const

/-- Applying `p.translate1D c` evaluates `p` at the shifted coordinate `x 0 - c`. -/
@[simp]
lemma Paraboloid.translate1D_apply (p : Paraboloid 1) (c : ℝ) (x : Fin 1 → ℝ) :
    p.translate1D c x = p (fun _ ↦ x 0 - c) := by
  simp only [Paraboloid.apply_eq, Fin.sum_univ_one, Paraboloid.translate1D, Fin.isValue]; ring

/-- `Paraboloid.translate1D` preserves the quadratic coefficient. -/
@[simp]
lemma Paraboloid.translate1D_quad (p : Paraboloid 1) (c : ℝ) (i : Fin 1) :
    (p.translate1D c).quad i = p.quad i := rfl

/-- `Paraboloid.translate1D` shifts the partial derivative argument by `-c`. -/
@[simp]
lemma Paraboloid.translate1D_partialDeriv (p : Paraboloid 1) (c : ℝ) (i : Fin 1)
    (x : Fin 1 → ℝ) :
    (p.translate1D c).partialDeriv i x = p.partialDeriv i (fun _ ↦ x 0 - c) := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [Paraboloid.partialDeriv_def, Paraboloid.translate1D]; ring

private lemma paraboloid1_eval_sub_eq (q : Paraboloid 1) (t s : ℝ) :
    q (fun _ ↦ t) - q (fun _ ↦ s) =
      (t - s) * (q.quad 0 * (t - s) + q.partialDeriv 0 (fun _ ↦ s)) := by
  simp only [Paraboloid.apply_eq, Fin.sum_univ_one, Fin.isValue, Paraboloid.partialDeriv_def]
  ring

private lemma sin_sub_int_two_pi (t : ℝ) (m : ℤ) :
    Real.sin (t - 2 * Real.pi * (m : ℝ)) = Real.sin t := by
  rw [show t - 2 * Real.pi * (m : ℝ) = t - (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_sub_int_mul_two_pi]

private lemma cos_eq_sin_add_pi_div_two (t : ℝ) : Real.cos t = Real.sin (t + Real.pi / 2) := by
  rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - t = Real.pi - (t + Real.pi / 2) by ring,
    Real.sin_pi_sub]

/-- Remark `re:unbounded-approx` (`method.tex:229-237`): if `p` satisfies `(C2)` for `Real.sin`
on `[-π/2, 3π/2]`, is non-decreasing at `-π/2`, and is non-increasing at `3π/2`, then each
quadratic coefficient is non-positive (`(p l).quad 0 ≤ 0`) and `p` satisfies `(C2)` for
`Real.sin` on all of `ℝ` (`Set.univ`). -/
theorem sin_global_underestimator_of_endpointSlopes {K : ℕ} [NeZero K]
    {p : Fin K → Paraboloid 1}
    (hc2 : IsOneSidedUnderestimator p (fun x ↦ Real.sin (x 0))
      (Set.Icc (fun _ ↦ -Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)))
    (hlo : ∀ l : Fin K, 0 ≤ (p l).partialDeriv 0 (fun _ ↦ -Real.pi / 2))
    (hhi : ∀ l : Fin K, (p l).partialDeriv 0 (fun _ ↦ 3 * Real.pi / 2) ≤ 0) :
    (∀ l : Fin K, (p l).quad 0 ≤ 0) ∧
      IsOneSidedUnderestimator p (fun x ↦ Real.sin (x 0)) Set.univ := by
  have hquad : ∀ l : Fin K, (p l).quad 0 ≤ 0 := fun l ↦ by
    have h1 := hlo l; have h2 := hhi l; rw [Paraboloid.partialDeriv_def] at h1 h2
    exact nonpos_of_mul_nonpos_right (by linarith : 4 * Real.pi * (p l).quad 0 ≤ 0)
      (by positivity : 0 < 4 * Real.pi)
  refine ⟨hquad, isOneSidedUnderestimator_iff_forall.mpr fun l x _ ↦ ?_⟩
  rw [show x = fun _ ↦ x 0 by ext i; rw [Subsingleton.elim i 0]]
  rcases le_total (x 0) (-Real.pi / 2) with hx_lo | hx_ge_lo
  · have hsin_lo : Real.sin (-Real.pi / 2) = -1 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hval := (isOneSidedUnderestimator_iff_forall.mp hc2) l (fun _ ↦ -Real.pi / 2)
      ⟨fun _ ↦ le_rfl, fun _ ↦ by linarith [Real.pi_pos]⟩
    have hdiff : p l (fun _ ↦ x 0) - p l (fun _ ↦ -Real.pi / 2) ≤ 0 := by
      rw [paraboloid1_eval_sub_eq]
      have hterm := mul_nonneg_of_nonpos_of_nonpos (hquad l) (sub_nonpos.mpr hx_lo)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_lo) (by linarith [hlo l])
    rw [hsin_lo] at hval
    exact (by linarith : p l (fun _ ↦ x 0) ≤ -1).trans (Real.neg_one_le_sin _)
  · rcases le_total (x 0) (3 * Real.pi / 2) with hx_hi | hx_gt_hi
    · exact (isOneSidedUnderestimator_iff_forall.mp hc2) l _ ⟨fun _ ↦ hx_ge_lo, fun _ ↦ hx_hi⟩
    · have hsin_hi : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      have hval := (isOneSidedUnderestimator_iff_forall.mp hc2) l (fun _ ↦ 3 * Real.pi / 2)
        ⟨fun _ ↦ by linarith [Real.pi_pos], fun _ ↦ le_rfl⟩
      have hdiff : p l (fun _ ↦ x 0) - p l (fun _ ↦ 3 * Real.pi / 2) ≤ 0 := by
        rw [paraboloid1_eval_sub_eq]
        have hterm := mul_nonpos_of_nonpos_of_nonneg (hquad l) (sub_nonneg.mpr hx_gt_hi)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_gt_hi) (by linarith [hhi l])
      rw [hsin_hi] at hval
      exact (by linarith : p l (fun _ ↦ x 0) ≤ -1).trans (Real.neg_one_le_sin _)

/-- Periodic concatenation of a 1D paraboloid family `p` over period indices `m₁ ≤ m ≤ m₂`.
-/
noncomputable def periodicShiftFamily {K : ℕ} (p : Fin K → Paraboloid 1)
    (m₁ m₂ : ℤ) (period : ℝ) : Fin (((m₂ - m₁).toNat + 1) * K) → Paraboloid 1 :=
  fun idx ↦
    let jk := finProdFinEquiv.symm idx
    (p jk.2).translate1D (period * ((m₁ + (jk.1 : ℤ) : ℤ) : ℝ))

/-- Periodic concatenated approximation of `Real.sin` on `[-π/2 + 2π m₁, 3π/2 + 2π m₂]`
(`re:unbounded-approx`), yielding both `(C1) ∧ (C2)` on the union and global `(C2)` on `ℝ`. -/
theorem sin_periodic_concat_approx {K : ℕ} [NeZero K] {p : Fin K → Paraboloid 1} {ε : ℝ}
    (happrox : IsParabolicApprox p (fun x ↦ Real.sin (x 0))
      (Set.Icc (fun _ ↦ -Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)) ε)
    (hlo : ∀ l : Fin K, 0 ≤ (p l).partialDeriv 0 (fun _ ↦ -Real.pi / 2))
    (hhi : ∀ l : Fin K, (p l).partialDeriv 0 (fun _ ↦ 3 * Real.pi / 2) ≤ 0)
    {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    IsParabolicApprox (periodicShiftFamily p m₁ m₂ (2 * Real.pi)) (fun x ↦ Real.sin (x 0))
        (Set.Icc (fun _ ↦ -Real.pi / 2 + 2 * Real.pi * (m₁ : ℝ))
          (fun _ ↦ 3 * Real.pi / 2 + 2 * Real.pi * (m₂ : ℝ))) ε ∧
      IsOneSidedUnderestimator (periodicShiftFamily p m₁ m₂ (2 * Real.pi))
        (fun x ↦ Real.sin (x 0)) Set.univ := by
  have hglobal := (sin_global_underestimator_of_endpointSlopes happrox.2 hlo hhi).2
  have hc2_univ : IsOneSidedUnderestimator (periodicShiftFamily p m₁ m₂ (2 * Real.pi))
      (fun x ↦ Real.sin (x 0)) Set.univ :=
    isOneSidedUnderestimator_iff_forall.mpr fun idx x _ ↦ by
      dsimp only [periodicShiftFamily]; rw [Paraboloid.translate1D_apply]
      set m : ℤ := m₁ + ((finProdFinEquiv.symm idx).1 : ℤ)
      have hle := (isOneSidedUnderestimator_iff_forall.mp hglobal)
        (finProdFinEquiv.symm idx).2 (fun _ ↦ x 0 - 2 * Real.pi * (m : ℝ)) (Set.mem_univ _)
      rwa [sin_sub_int_two_pi] at hle
  refine ⟨⟨isEpsBelowApprox_iff_exists.mpr fun x hx ↦ ?_,
    hc2_univ.mono_domain (Set.subset_univ _)⟩, hc2_univ⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  let t : ℝ := (x 0 + Real.pi / 2) / (2 * Real.pi)
  let m : ℤ := min m₂ ⌊t⌋
  have hm₁_le : m₁ ≤ m :=
    le_min hm (Int.le_floor.mpr ((le_div_iff₀ h2pi).mpr (by linarith [hx.1 0])))
  have hm_lo : -Real.pi / 2 ≤ x 0 - 2 * Real.pi * (m : ℝ) := by
    have hmul := (le_div_iff₀ h2pi).mp
      ((Int.cast_le (R := ℝ).mpr (min_le_right m₂ ⌊t⌋)).trans (Int.floor_le t))
    linarith
  have hm_hi : x 0 - 2 * Real.pi * (m : ℝ) ≤ 3 * Real.pi / 2 := by
    rcases min_cases m₂ ⌊t⌋ with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · have hm_val : m = m₂ := hm_eq; rw [hm_val]; linarith [hx.2 0]
    · have hm_val : m = ⌊t⌋ := hm_eq
      have hmul := (div_lt_iff₀ h2pi).mp (hm_val ▸ Int.lt_floor_add_one t)
      linarith
  obtain ⟨k, hk⟩ := isEpsBelowApprox_iff_exists.mp happrox.1 (fun _ ↦ x 0 - 2 * Real.pi * (m : ℝ))
    ⟨fun _ ↦ hm_lo, fun _ ↦ hm_hi⟩
  have hm_le₂ : m ≤ m₂ := min_le_left _ _
  let j : Fin ((m₂ - m₁).toNat + 1) := ⟨(m - m₁).toNat, by omega⟩
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  dsimp only [periodicShiftFamily]; rw [Equiv.symm_apply_apply, Paraboloid.translate1D_apply]
  have hcast : ((m - m₁).toNat : ℤ) = m - m₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hm₁_le)
  rw [show m₁ + (j : ℤ) = m by change m₁ + ((m - m₁).toNat : ℤ) = m; linarith]
  rwa [sin_sub_int_two_pi] at hk

/-- Cosine global underestimator analog (`re:unbounded-approx`), obtained from
`sin_global_underestimator_of_endpointSlopes` via `Real.sin_pi_div_two_sub`. -/
theorem cos_global_underestimator_of_endpointSlopes {K : ℕ} [NeZero K]
    {q : Fin K → Paraboloid 1}
    (hc2 : IsOneSidedUnderestimator q (fun x ↦ Real.cos (x 0))
      (Set.Icc (fun _ ↦ -Real.pi) (fun _ ↦ Real.pi)))
    (hlo : ∀ l : Fin K, 0 ≤ (q l).partialDeriv 0 (fun _ ↦ -Real.pi))
    (hhi : ∀ l : Fin K, (q l).partialDeriv 0 (fun _ ↦ Real.pi) ≤ 0) :
    (∀ l : Fin K, (q l).quad 0 ≤ 0) ∧
      IsOneSidedUnderestimator q (fun x ↦ Real.cos (x 0)) Set.univ := by
  let p : Fin K → Paraboloid 1 := fun l ↦ (q l).translate1D (Real.pi / 2)
  have hcos_sin : ∀ t : ℝ, Real.sin t = Real.cos (t - Real.pi / 2) := fun t ↦ by
    rw [cos_eq_sin_add_pi_div_two]; congr 1; ring
  have hsin_c2 : IsOneSidedUnderestimator p (fun x ↦ Real.sin (x 0))
      (Set.Icc (fun _ ↦ -Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)) :=
    isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ by
      dsimp only [p]; rw [Paraboloid.translate1D_apply, hcos_sin]
      exact (isOneSidedUnderestimator_iff_forall.mp hc2) l _
        ⟨fun _ ↦ by linarith [hx.1 0], fun _ ↦ by linarith [hx.2 0]⟩
  obtain ⟨hquad, hsin_univ⟩ := sin_global_underestimator_of_endpointSlopes hsin_c2
    (fun l ↦ by dsimp only [p]; rw [Paraboloid.translate1D_partialDeriv]
                simpa [show -Real.pi / 2 - Real.pi / 2 = -Real.pi by ring] using hlo l)
    (fun l ↦ by dsimp only [p]; rw [Paraboloid.translate1D_partialDeriv]
                simpa [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring] using hhi l)
  refine ⟨fun l ↦ hquad l, isOneSidedUnderestimator_iff_forall.mpr fun l x _ ↦ ?_⟩
  have hmem := (isOneSidedUnderestimator_iff_forall.mp hsin_univ) l
    (fun _ ↦ x 0 + Real.pi / 2) (Set.mem_univ _)
  dsimp only [p] at hmem; rw [Paraboloid.translate1D_apply, hcos_sin] at hmem
  rw [show (fun _ : Fin 1 ↦ x 0 + Real.pi / 2 - Real.pi / 2) = x by
    ext i; rw [Subsingleton.elim i 0]; ring,
    show x 0 + Real.pi / 2 - Real.pi / 2 = x 0 by ring] at hmem
  exact hmem

/-- Periodic concatenated approximation of `Real.cos` on `[-π + 2π m₁, π + 2π m₂]` derived
from a `Real.sin` approximation on `[-π/2, 3π/2]` via `Real.sin_pi_div_two_sub`. -/
theorem cos_periodic_concat_approx_of_sin {K : ℕ} [NeZero K] {p : Fin K → Paraboloid 1} {ε : ℝ}
    (happrox : IsParabolicApprox p (fun x ↦ Real.sin (x 0))
      (Set.Icc (fun _ ↦ -Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)) ε)
    (hlo : ∀ l : Fin K, 0 ≤ (p l).partialDeriv 0 (fun _ ↦ -Real.pi / 2))
    (hhi : ∀ l : Fin K, (p l).partialDeriv 0 (fun _ ↦ 3 * Real.pi / 2) ≤ 0)
    {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    let q := fun l : Fin K ↦ (p l).translate1D (-Real.pi / 2)
    IsParabolicApprox (periodicShiftFamily q m₁ m₂ (2 * Real.pi)) (fun x ↦ Real.cos (x 0))
        (Set.Icc (fun _ ↦ -Real.pi + 2 * Real.pi * (m₁ : ℝ))
          (fun _ ↦ Real.pi + 2 * Real.pi * (m₂ : ℝ))) ε ∧
      IsOneSidedUnderestimator (periodicShiftFamily q m₁ m₂ (2 * Real.pi))
        (fun x ↦ Real.cos (x 0)) Set.univ := by
  intro q
  have hsin := sin_periodic_concat_approx happrox hlo hhi hm
  have hshift_eq : ∀ idx (x : Fin 1 → ℝ),
      periodicShiftFamily q m₁ m₂ (2 * Real.pi) idx x =
        periodicShiftFamily p m₁ m₂ (2 * Real.pi) idx (fun _ ↦ x 0 + Real.pi / 2) := by
    intro idx x; dsimp only [periodicShiftFamily, q]
    rw [Paraboloid.translate1D_apply, Paraboloid.translate1D_apply, Paraboloid.translate1D_apply]
    congr 1; ext _; ring
  have hc2 : IsOneSidedUnderestimator (periodicShiftFamily q m₁ m₂ (2 * Real.pi))
      (fun x ↦ Real.cos (x 0)) Set.univ :=
    isOneSidedUnderestimator_iff_forall.mpr fun idx x _ ↦ by
      rw [hshift_eq, cos_eq_sin_add_pi_div_two]
      exact (isOneSidedUnderestimator_iff_forall.mp hsin.2) idx _ (Set.mem_univ _)
  refine ⟨⟨isEpsBelowApprox_iff_exists.mpr fun x hx ↦ ?_,
    hc2.mono_domain (Set.subset_univ _)⟩, hc2⟩
  obtain ⟨idx, hidx⟩ := isEpsBelowApprox_iff_exists.mp hsin.1.1 (fun _ ↦ x 0 + Real.pi / 2)
    ⟨fun _ ↦ by linarith [hx.1 0], fun _ ↦ by linarith [hx.2 0]⟩
  exact ⟨idx, by rw [hshift_eq, cos_eq_sin_add_pi_div_two]; exact hidx⟩

/-- Explicit 1D sharpness witness for `re:unbounded-approx`: having `(p 0).quad 0 < 0` and a
valid `IsParabolicApprox` (in particular `(C2)`) on `[-π/2, 3π/2]` alone does NOT guarantee
`(C2)` on `ℝ` without the endpoint-slope condition. -/
theorem exists_sin_nonposQuad_not_global :
    ∃ p : Fin 1 → Paraboloid 1,
      (p 0).quad 0 < 0 ∧
      IsParabolicApprox p (fun x ↦ Real.sin (x 0))
        (Set.Icc (fun _ ↦ -Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)) 200 ∧
      ¬ IsOneSidedUnderestimator p (fun x ↦ Real.sin (x 0)) Set.univ := by
  let q : Paraboloid 1 :=
    { quad := fun _ ↦ -1, lin := fun _ ↦ 7 * Real.pi, const := -(33 / 4) * Real.pi ^ 2 - 1 }
  have hq_eq : ∀ x : Fin 1 → ℝ,
      q x = -(x 0 - 7 * Real.pi / 2) ^ 2 + 4 * Real.pi ^ 2 - 1 := fun x ↦ by
    simp only [Paraboloid.apply_eq, Fin.sum_univ_one, Fin.isValue, q]; ring
  refine ⟨![q], by norm_num [q], ⟨isEpsBelowApprox_iff.mpr fun x hx ↦ ?_,
    isOneSidedUnderestimator_iff_forall.mpr fun l x hx ↦ ?_⟩, fun hc2 ↦ ?_⟩
  · have hsq : (x 0 - 7 * Real.pi / 2) ^ 2 ≤ (4 * Real.pi) ^ 2 := by
      have h1 : -4 * Real.pi ≤ x 0 - 7 * Real.pi / 2 := by linarith [hx.1 0, Real.pi_pos]
      have h2 : x 0 - 7 * Real.pi / 2 ≤ 4 * Real.pi := by linarith [hx.2 0, Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hq_low : -193 ≤ q x := by rw [hq_eq]; nlinarith [Real.pi_lt_four, Real.pi_pos]
    exact (by rw [Matrix.cons_val_zero]; linarith [Real.sin_le_one (x 0)] :
      Real.sin (x 0) - 200 ≤ (![q] : Fin 1 → Paraboloid 1) 0 x).trans
      (le_maxParaboloid ![q] 0 x)
  · obtain rfl : l = 0 := Subsingleton.elim l 0
    have hsq : 4 * Real.pi ^ 2 ≤ (x 0 - 7 * Real.pi / 2) ^ 2 := by
      have hdiff : 2 * Real.pi ≤ 7 * Real.pi / 2 - x 0 := by linarith [hx.2 0]
      nlinarith [Real.pi_pos]
    have hq_le : q x ≤ -1 := by rw [hq_eq]; linarith
    change (![q] 0) x ≤ Real.sin (x 0)
    rw [Matrix.cons_val_zero]; exact hq_le.trans (Real.neg_one_le_sin (x 0))
  · have hpt := (isOneSidedUnderestimator_iff_forall.mp hc2) 0
      (fun _ ↦ 2 * Real.pi) (Set.mem_univ _)
    rw [Matrix.cons_val_zero, hq_eq, Real.sin_two_pi] at hpt
    nlinarith [Real.pi_gt_three]

end Papers.arxiv_2407_06143
