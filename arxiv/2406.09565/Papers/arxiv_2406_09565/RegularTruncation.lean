module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.Basic
public import PaperLib.Analysis.Noncompactness.Equinormed

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regular Coordinate Truncation Seminorms on Lorentz Sequence Spaces

This module formalizes Section 3 of Paweł Sawicki's paper *Compactness in Lorentz sequence spaces*
(`arXiv:2406.09565`) under standard Lean axioms, building on `LorentzSeq` from
`Papers.arxiv_2406_09565.Basic` and the Gulgowski–Kasprzak–Maćkowiak theory of regular
seminorm families and equinormed sets from `PaperLib.Analysis.Noncompactness.Equinormed`.

## Main declarations

* `IsRegularSeminormFamily`, `isEquinormed_iff_rpow`, and
  `isEquinormed_nat_iff_tendstoUniformlyOn_rpow`: regular seminorm families, power equivalence of
  equinormedness on bounded sets, and uniform convergence characterizations.
* `truncFun` and `truncProj`: the coordinate truncation linear projection
  `LorentzSeq p hp w →L[ℝ] LorentzSeq p hp w` retaining the first `n` coordinates.
* `truncSeminorm`: the `n`-th coordinate truncation seminorm `a ↦ ‖truncProj p hp w n a‖`,
  with finite-permutation attainment (`truncSeminorm_rpow_eq_iSup_perm_fin`,
  `exists_perm_fin_truncSeminorm_rpow_eq`, `exists_embedding_truncSeminorm_rpow_eq`).
* Regularity of `truncSeminorm`: `truncSeminorm_le_succ`, `monotone_truncSeminorm`,
  `directed_truncSeminorm`, `tendsto_truncSeminorm`, `isLUB_truncSeminorm`,
  `isNormingDirected_truncSeminorm`, `hasBoundedCauchySubseq_truncSeminorm`, and
  `isRegularSeminormFamily_truncSeminorm`.
* Equinormedness and precompactness characterizations:
  `isEquinormed_truncSeminorm_iff_tendstoUniformlyOn`, `isEquinormed_truncSeminorm_iff_rpow`,
  `isEquinormed_truncSeminorm_iff_tendstoUniformlyOn_rpow`,
  `totallyBounded_iff_isEquinormed_sub_and_isBounded`, and
  `isCompact_closure_iff_isEquinormed_sub_and_isBounded`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal Pointwise Topology

/-! ### Regular seminorm families and power/uniform characterizations -/

/-- A family of seminorms `p : ι → Seminorm 𝕜 E` is regular in the sense of
Gulgowski–Kasprzak–Maćkowiak when it is norming and upward directed
(`Seminorm.IsNormingDirected`) and admits simultaneous `p i`-Cauchy subsequences on bounded
sequences (`Seminorm.HasBoundedCauchySubseq`). -/
def IsRegularSeminormFamily {𝕜 E ι : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E]
    [SMul 𝕜 E] (p : ι → Seminorm 𝕜 E) : Prop :=
  Seminorm.IsNormingDirected p ∧ Seminorm.HasBoundedCauchySubseq p

/-- Power equivalence of equinormedness on bounded sets: for any bounded set
`A ⊆ E` and any positive exponent `0 < r`, `A` is equinormed with respect to `p` if and only if
for every `ε > 0` there exists `i : ι` such that `‖x‖ ^ r ≤ (p i x) ^ r + ε` for all
`x ∈ A`. -/
theorem isEquinormed_iff_rpow {𝕜 E ι : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E]
    [SMul 𝕜 E] {p : ι → Seminorm 𝕜 E} {A : Set E} (hA : Bornology.IsBounded A) {r : ℝ}
    (hr : 0 < r) :
    Seminorm.IsEquinormed p A ↔
      ∀ ε > 0, ∃ i : ι, ∀ x ∈ A, ‖x‖ ^ r ≤ (p i x) ^ r + ε := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  let M : ℝ := max C 0
  have hAM : ∀ x ∈ A, ‖x‖ ≤ M := fun x hx ↦ (hC x hx).trans (le_max_left C 0)
  constructor
  · intro h ε hε
    have huc : UniformContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc 0 M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Real.continuous_rpow_const hr.le).continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨i, hi⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨i, fun x hx ↦ ?_⟩
    by_cases hle : ‖x‖ ≤ p i x
    · have hrpow : ‖x‖ ^ r ≤ (p i x) ^ r := Real.rpow_le_rpow (norm_nonneg x) hle hr.le
      linarith
    · push Not at hle
      have hx_mem : ‖x‖ ∈ Set.Icc 0 M := ⟨norm_nonneg x, hAM x hx⟩
      have hp_mem : p i x ∈ Set.Icc 0 M := ⟨apply_nonneg (p i) x, hle.le.trans (hAM x hx)⟩
      have hdist : dist ‖x‖ (p i x) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle)]
        linarith [hi x hx]
      have hlt := hδ_uc ‖x‖ hx_mem (p i x) hp_mem hdist
      rw [Real.dist_eq] at hlt
      linarith [(le_abs_self _).trans_lt hlt]
  · intro h ε hε
    have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
    have huc : UniformContinuousOn (fun u : ℝ ↦ u ^ r⁻¹) (Set.Icc 0 (M ^ r)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Real.continuous_rpow_const hr_inv.le).continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨i, hi⟩ := h (δ / 2) (half_pos hδ)
    refine ⟨i, fun x hx ↦ ?_⟩
    by_cases hle : ‖x‖ ≤ p i x
    · linarith
    · push Not at hle
      have hpr_le_xr : (p i x) ^ r ≤ ‖x‖ ^ r :=
        Real.rpow_le_rpow (apply_nonneg (p i) x) hle.le hr.le
      have hxr_le_Mr : ‖x‖ ^ r ≤ M ^ r := Real.rpow_le_rpow (norm_nonneg x) (hAM x hx) hr.le
      have hxr_mem : ‖x‖ ^ r ∈ Set.Icc 0 (M ^ r) := ⟨Real.rpow_nonneg (norm_nonneg x) r, hxr_le_Mr⟩
      have hpr_mem : (p i x) ^ r ∈ Set.Icc 0 (M ^ r) :=
        ⟨Real.rpow_nonneg (apply_nonneg (p i) x) r, hpr_le_xr.trans hxr_le_Mr⟩
      have hdist : dist (‖x‖ ^ r) ((p i x) ^ r) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpr_le_xr)]
        linarith [hi x hx]
      have hlt := hδ_uc (‖x‖ ^ r) hxr_mem ((p i x) ^ r) hpr_mem hdist
      rw [Real.dist_eq, Real.rpow_rpow_inv (norm_nonneg x) hr.ne',
        Real.rpow_rpow_inv (apply_nonneg (p i) x) hr.ne'] at hlt
      linarith [(le_abs_self _).trans_lt hlt]

/-- For a monotone `ℕ`-indexed family of seminorms bounded above by the norm, `A` is equinormed if
and only if `fun x ↦ p n x` converges uniformly to `fun x ↦ ‖x‖` on `A` as `n → ∞`. -/
theorem isEquinormed_nat_iff_tendstoUniformlyOn {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [SMul 𝕜 E] {p : ℕ → Seminorm 𝕜 E}
    (hmono : Monotone p) (hle : ∀ (n : ℕ) (x : E), p n x ≤ ‖x‖) {A : Set E} :
    Seminorm.IsEquinormed p A ↔
      TendstoUniformlyOn (fun n x ↦ p n x) (fun x ↦ ‖x‖) Filter.atTop A := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle n x))]
    have hNn : p N x ≤ p n x := hmono hn x
    linarith [hN x hx]
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h ε hε)
    refine ⟨N, fun x hx ↦ ?_⟩
    have hlt := hN N le_rfl x hx
    rw [Real.dist_eq] at hlt
    linarith [(le_abs_self _).trans_lt hlt]

/-- For a monotone `ℕ`-indexed family of seminorms, a bounded subset `A ⊆ E`, and `0 < r`, `A` is
equinormed if and only if `‖x‖ ^ r - (p n x) ^ r` is eventually uniformly smaller than any `ε > 0`
across `x ∈ A`. -/
theorem isEquinormed_nat_iff_eventually_rpow {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [SMul 𝕜 E] {p : ℕ → Seminorm 𝕜 E}
    (hmono : Monotone p) {A : Set E} (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    Seminorm.IsEquinormed p A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A, ‖x‖ ^ r - (p n x) ^ r < ε := by
  rw [isEquinormed_iff_rpow hA hr]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hNn : (p N x) ^ r ≤ (p n x) ^ r :=
      Real.rpow_le_rpow (apply_nonneg (p N) x) (hmono hn x) hr.le
    linarith [hN x hx]
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx ↦ (sub_lt_iff_lt_add'.mp (hN N le_rfl x hx)).le⟩

/-- For a monotone `ℕ`-indexed family of seminorms bounded above by the norm, a bounded subset
`A ⊆ E`, and `0 < r`, `A` is equinormed if and only if `fun x ↦ (p n x) ^ r` converges uniformly to
`fun x ↦ ‖x‖ ^ r` on `A` as `n → ∞`. -/
theorem isEquinormed_nat_iff_tendstoUniformlyOn_rpow {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [SMul 𝕜 E] {p : ℕ → Seminorm 𝕜 E}
    (hmono : Monotone p) (hle : ∀ (n : ℕ) (x : E), p n x ≤ ‖x‖) {A : Set E}
    (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    Seminorm.IsEquinormed p A ↔
      TendstoUniformlyOn (fun n x ↦ (p n x) ^ r) (fun x ↦ ‖x‖ ^ r) Filter.atTop A := by
  rw [isEquinormed_nat_iff_eventually_rpow hmono hA hr, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hpr : (p n x) ^ r ≤ ‖x‖ ^ r :=
      Real.rpow_le_rpow (apply_nonneg (p n) x) (hle n x) hr.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpr)]
    exact hN n hn x hx
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h ε hε)
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have hlt := hN n hn x hx
    rw [Real.dist_eq] at hlt
    exact (le_abs_self _).trans_lt hlt

/-! ### Coordinate truncation functions and projections -/

/-- Coordinate truncation retaining the first `n` entries of a sequence `a : ℕ → ℝ` and
setting all indices `k ≥ n` to `0`. -/
def truncFun (n : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k < n then a k else 0

/-- Definitional unfolding of `truncFun`. -/
theorem truncFun_def (n : ℕ) (a : ℕ → ℝ) :
    truncFun n a = fun k ↦ if k < n then a k else 0 :=
  rfl

/-- Pointwise evaluation of `truncFun`. -/
@[simp, grind =]
theorem truncFun_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    truncFun n a k = if k < n then a k else 0 :=
  rfl

/-- Below the cutoff `n`, `truncFun n a` agrees with `a`. -/
theorem truncFun_apply_lt {n k : ℕ} (a : ℕ → ℝ) (hk : k < n) :
    truncFun n a k = a k := by
  simp [truncFun_apply, hk]

/-- At or above the cutoff `n`, `truncFun n a` vanishes. -/
theorem truncFun_apply_ge {n k : ℕ} (a : ℕ → ℝ) (hk : n ≤ k) :
    truncFun n a k = 0 := by
  simp [truncFun_apply, not_lt.mpr hk]

/-- Truncation of the zero sequence is the zero sequence. -/
@[simp]
theorem truncFun_zero (n : ℕ) : truncFun n 0 = 0 := by
  ext k
  simp [truncFun_apply]

/-- Truncation at index `0` annihilates every sequence. -/
@[simp]
theorem zero_truncFun (a : ℕ → ℝ) : truncFun 0 a = 0 := by
  ext k
  simp [truncFun_apply]

/-- Coordinate truncation commutes with pointwise addition. -/
theorem truncFun_add (n : ℕ) (a b : ℕ → ℝ) :
    truncFun n (a + b) = truncFun n a + truncFun n b := by
  ext k
  simp only [truncFun_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Coordinate truncation commutes with scalar multiplication. -/
theorem truncFun_smul (n : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    truncFun n (c • a) = c • truncFun n a := by
  ext k
  simp only [truncFun_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Iterated coordinate truncation composes to the minimum cutoff. -/
theorem truncFun_truncFun (m n : ℕ) (a : ℕ → ℝ) :
    truncFun m (truncFun n a) = truncFun (min m n) a := by
  ext k
  simp only [truncFun_apply, lt_min_iff]
  split_ifs with hk₁ hk₂ hk₃ <;> simp_all

/-- Coordinate truncation does not increase `eLorentzNorm`. -/
theorem eLorentzNorm_truncFun_le {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (n : ℕ) (a : ℕ → ℝ) :
    eLorentzNorm p w (truncFun n a) ≤ eLorentzNorm p w a := by
  refine eLorentzNorm_mono hp hw (fun i ↦ ?_) (fun _ ↦ le_rfl)
  rw [truncFun_apply]
  split_ifs <;> simp [abs_nonneg]

/-- `MemLorentzSeq` is closed under coordinate truncation. -/
theorem MemLorentzSeq.truncFun {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (n : ℕ) {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) :
    MemLorentzSeq p w (truncFun n a) :=
  ha.mono hp hw (fun i ↦ by rw [truncFun_apply]; split_ifs <;> simp [abs_nonneg])
    (fun _ ↦ le_rfl)

/-- The `n`-th coordinate truncation projection `LorentzSeq p hp w →L[ℝ] LorentzSeq p hp w`,
retaining the first `n` entries and setting all coordinates `k ≥ n` to `0`. -/
noncomputable def truncProj (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ) :
    LorentzSeq p hp w →L[ℝ] LorentzSeq p hp w :=
  LinearMap.mkContinuous
    { toFun a := ⟨truncFun n a, a.mem_lorentz.truncFun (zero_lt_one.trans_le hp) w.nonneg n⟩
      map_add' a b := by
        ext k
        simp [LorentzSeq.add_apply, truncFun_add]
      map_smul' c a := by
        ext k
        simp [LorentzSeq.smul_apply, truncFun_smul] }
    1 fun a ↦ by
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      rw [one_mul, LorentzSeq.norm_def, LorentzSeq.norm_def, LorentzSeq.coe_mk]
      exact ENNReal.toReal_mono (memLorentzSeq_iff.mp a.mem_lorentz).ne
        (eLorentzNorm_truncFun_le hp_pos w.nonneg n a)

/-- Definitional unfolding of `truncProj`. -/
theorem truncProj_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncProj p hp w n a =
      ⟨truncFun n a, a.mem_lorentz.truncFun (zero_lt_one.trans_le hp) w.nonneg n⟩ :=
  rfl

/-- The underlying sequence of `truncProj p hp w n a` is `truncFun n a`. -/
theorem coe_truncProj (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    ⇑(truncProj p hp w n a) = truncFun n a :=
  rfl

/-- Pointwise evaluation of `truncProj`. -/
@[simp, grind =]
theorem truncProj_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) (k : ℕ) :
    truncProj p hp w n a k = if k < n then a k else 0 :=
  rfl

/-- Below the cutoff `n`, `truncProj p hp w n a` agrees with `a`. -/
theorem truncProj_apply_lt (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) {n k : ℕ}
    (a : LorentzSeq p hp w) (hk : k < n) :
    truncProj p hp w n a k = a k := by
  simp [truncProj_apply, hk]

/-- At or above the cutoff `n`, `truncProj p hp w n a` vanishes. -/
theorem truncProj_apply_ge (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) {n k : ℕ}
    (a : LorentzSeq p hp w) (hk : n ≤ k) :
    truncProj p hp w n a k = 0 := by
  simp [truncProj_apply, not_lt.mpr hk]

/-- Coordinate truncation projection at cutoff `0` is the zero operator. -/
@[simp]
theorem truncProj_zero_index (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) :
    truncProj p hp w 0 a = 0 := by
  ext k
  simp [truncProj_apply]

/-- Iterated coordinate truncation projection composes to the minimum cutoff. -/
theorem truncProj_truncProj (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (m n : ℕ)
    (a : LorentzSeq p hp w) :
    truncProj p hp w m (truncProj p hp w n a) = truncProj p hp w (min m n) a := by
  ext k
  simp only [truncProj_apply, lt_min_iff]
  split_ifs with hk₁ hk₂ hk₃ <;> simp_all

/-- The projection `truncProj p hp w n` is idempotent. -/
@[simp]
theorem truncProj_idempotent (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncProj p hp w n (truncProj p hp w n a) = truncProj p hp w n a := by
  simpa using truncProj_truncProj p hp w n n a

/-- Coordinate truncation does not increase the Lorentz norm. -/
theorem norm_truncProj_le (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    ‖truncProj p hp w n a‖ ≤ ‖a‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [truncProj_def, LorentzSeq.norm_def, LorentzSeq.norm_def, LorentzSeq.coe_mk]
  exact ENNReal.toReal_mono (memLorentzSeq_iff.mp a.mem_lorentz).ne
    (eLorentzNorm_truncFun_le hp_pos w.nonneg n a)

/-- The operator norm of `truncProj p hp w n` is at most `1`. -/
theorem norm_truncProj_op_le (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ) :
    ‖truncProj p hp w n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul] using norm_truncProj_le p hp w n a

/-- A sequence lies in the range of `truncProj p hp w n` if and only if it vanishes at all
indices `k ≥ n`. -/
theorem mem_range_truncProj_iff (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    a ∈ LinearMap.range (truncProj p hp w n).toLinearMap ↔ ∀ k ≥ n, a k = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ k hk
    exact truncProj_apply_ge p hp w b hk
  · intro hzero
    refine ⟨a, ?_⟩
    ext k
    by_cases hk : k < n
    · exact truncProj_apply_lt p hp w a hk
    · change truncProj p hp w n a k = a k
      rw [truncProj_apply_ge p hp w a (not_lt.mp hk), hzero k (not_lt.mp hk)]

/-! ### Coordinate truncation seminorms and finite-permutation attainment -/

/-- The `n`-th coordinate truncation seminorm `a ↦ ‖truncProj p hp w n a‖`. -/
noncomputable def truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ) :
    Seminorm ℝ (LorentzSeq p hp w) :=
  (normSeminorm ℝ (LorentzSeq p hp w)).comp (truncProj p hp w n).toLinearMap

/-- Definitional unfolding of `truncSeminorm`. -/
theorem truncSeminorm_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ) :
    truncSeminorm p hp w n =
      (normSeminorm ℝ (LorentzSeq p hp w)).comp (truncProj p hp w n).toLinearMap :=
  rfl

/-- Evaluation of `truncSeminorm` as the Lorentz norm of `truncProj`. -/
@[simp, grind =]
theorem truncSeminorm_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncSeminorm p hp w n a = ‖truncProj p hp w n a‖ :=
  rfl

/-- The `0`-th coordinate truncation seminorm is identically zero. -/
theorem truncSeminorm_zero_index (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) :
    truncSeminorm p hp w 0 a = 0 := by
  simp [truncSeminorm_apply]

/-- Every coordinate truncation seminorm is bounded above by the ambient Lorentz norm. -/
theorem truncSeminorm_le_norm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncSeminorm p hp w n a ≤ ‖a‖ :=
  norm_truncProj_le p hp w n a

/-- On elements in the range of `truncProj p hp w n`, `truncSeminorm p hp w n` agrees with the
ambient Lorentz norm. -/
theorem truncSeminorm_eq_norm_of_mem_range (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    {a : LorentzSeq p hp w} (ha : a ∈ LinearMap.range (truncProj p hp w n).toLinearMap) :
    truncSeminorm p hp w n a = ‖a‖ := by
  obtain ⟨b, rfl⟩ := ha
  change truncSeminorm p hp w n (truncProj p hp w n b) = ‖truncProj p hp w n b‖
  rw [truncSeminorm_apply, truncProj_idempotent]

private def extendPermNat (n : ℕ) (τ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun i := if h : i < n then (τ ⟨i, h⟩).1 else i
  invFun i := if h : i < n then (τ.symm ⟨i, h⟩).1 else i
  left_inv i := by
    dsimp only
    by_cases h : i < n
    · have hτ : (τ ⟨i, h⟩).1 < n := (τ ⟨i, h⟩).2
      simp [h, hτ]
    · simp [h]
  right_inv i := by
    dsimp only
    by_cases h : i < n
    · have hτ : (τ.symm ⟨i, h⟩).1 < n := (τ.symm ⟨i, h⟩).2
      simp [h, hτ]
    · simp [h]

private lemma extendPermNat_apply_lt (n : ℕ) (τ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    extendPermNat n τ i = (τ ⟨i, hi⟩).1 := by
  simp [extendPermNat, hi]

private def extendPermSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.1 < n then (τ ⟨i.1, h⟩).castSucc else Fin.last n
  invFun i := if h : i.1 < n then (τ.symm ⟨i.1, h⟩).castSucc else Fin.last n
  left_inv i := by
    dsimp only
    by_cases h : i.1 < n
    · have hτ : (τ ⟨i.1, h⟩).1 < n := (τ ⟨i.1, h⟩).2
      simp [h, hτ]
    · have hi : i = Fin.last n := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) (not_lt.mp h))
      simp [hi]
  right_inv i := by
    dsimp only
    by_cases h : i.1 < n
    · have hτ : (τ.symm ⟨i.1, h⟩).1 < n := (τ.symm ⟨i.1, h⟩).2
      simp [h, hτ]
    · have hi : i = Fin.last n := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) (not_lt.mp h))
      simp [hi]

private lemma extendPermSucc_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermSucc τ i.castSucc = (τ i).castSucc := by
  simp [extendPermSucc, i.2]

private lemma perm_fin_sum_le_iSup (p : ℝ) (w : WeightSequence) (n : ℕ)
    (a : ℕ → ℝ) (τ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, |a (τ i)| ^ p * w i.1 ≤
      ⨆ τ' : Equiv.Perm (Fin n), ∑ i : Fin n, |a (τ' i)| ^ p * w i.1 :=
  le_ciSup (Set.finite_range (fun τ' : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, |a (τ' i)| ^ p * w i.1)).bddAbove τ

/-- The `p`-th power of `truncSeminorm p hp w n a` equals the supremum over finite permutations
`τ : Equiv.Perm (Fin n)` of `∑ i : Fin n, |a (τ i)| ^ p * w i.1`. -/
theorem truncSeminorm_rpow_eq_iSup_perm_fin (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (n : ℕ) (a : LorentzSeq p hp w) :
    (truncSeminorm p hp w n a) ^ p =
      ⨆ τ : Equiv.Perm (Fin n), ∑ i : Fin n, |a (τ i)| ^ p * w i.1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let b : LorentzSeq p hp w := truncProj p hp w n a
  rw [truncSeminorm_apply]
  change ‖b‖ ^ p = _
  refine le_antisymm ?_ ?_
  · rw [b.norm_rpow_eq_iSup_perm]
    refine ciSup_le fun σ ↦ ?_
    let s : Finset ℕ := (Finset.range n).map σ.symm.toEmbedding
    have hs_card : s.card = n := by simp [s]
    have hmem_s : ∀ i : ℕ, i ∈ s ↔ σ i < n := fun i ↦ by
      simp only [s, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨k, hk, hkeq⟩
        have hσi : σ i = k := by
          rw [← hkeq]
          simp
        rwa [hσi]
      · intro hi
        exact ⟨σ i, hi, by simp⟩
    have hzero : ∀ i : ℕ, i ∉ s → |b (σ i)| ^ p * w i = 0 := fun i hi ↦ by
      have hge : n ≤ σ i := not_lt.mp ((hmem_s i).not.mp hi)
      have hb0 : b (σ i) = 0 := truncProj_apply_ge p hp w a hge
      rw [hb0, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    rw [tsum_eq_sum hzero]
    have hsum_s : (∑ i ∈ s, |b (σ i)| ^ p * w i) = ∑ i ∈ s, |a (σ i)| ^ p * w i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : σ i < n := (hmem_s i).mp hi
      rw [show b (σ i) = a (σ i) from truncProj_apply_lt p hp w a hlt]
    rw [hsum_s]
    let e : Fin n ≃o s := s.orderIsoOfFin hs_card
    have he_ge : ∀ j : Fin n, j.1 ≤ (e j).1 := by
      intro ⟨j, hj⟩
      induction j with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_lt hj
        have hlt : (e ⟨k, hk⟩).1 < (e ⟨k + 1, hj⟩).1 :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk) hlt)
    have hσe_lt : ∀ j : Fin n, σ (e j).1 < n := fun j ↦ (hmem_s (e j).1).mp (e j).2
    let f : Fin n → Fin n := fun j ↦ ⟨σ (e j).1, hσe_lt j⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ hij ↦ by
      have h1 : σ (e j₁).1 = σ (e j₂).1 := congrArg Fin.val hij
      have h2 : (e j₁).1 = (e j₂).1 := σ.injective h1
      exact e.injective (Subtype.ext h2)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    have hτ_eq : ∀ j : Fin n, (τ j : ℕ) = σ (e j).1 := fun _ ↦ rfl
    calc
      ∑ i ∈ s, |a (σ i)| ^ p * w i
        = ∑ x : s, |a (σ x.1)| ^ p * w x.1 := (Finset.sum_coe_sort s _).symm
      _ = ∑ j : Fin n, |a (σ (e j).1)| ^ p * w (e j).1 :=
          (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
      _ ≤ ∑ j : Fin n, |a (τ j)| ^ p * w j.1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hτ_eq j]
          exact mul_le_mul_of_nonneg_left (w.antitone (he_ge j)) (by positivity)
      _ ≤ ⨆ τ' : Equiv.Perm (Fin n), ∑ j : Fin n, |a (τ' j)| ^ p * w j.1 :=
          perm_fin_sum_le_iSup p w n a τ
  · refine ciSup_le fun τ ↦ ?_
    let σ : Equiv.Perm ℕ := extendPermNat n τ
    have hsum_eq : (∑ i : Fin n, |a (τ i)| ^ p * w i.1) =
        ∑ i ∈ Finset.range n, |b (σ i)| ^ p * w i := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hσi : σ i.1 = (τ i).1 := extendPermNat_apply_lt n τ i.2
      have hlt : σ i.1 < n := by
        rw [hσi]
        exact (τ i).2
      have hba : b (σ i.1) = a (τ i) := by
        rw [show b (σ i.1) = a (σ i.1) from truncProj_apply_lt p hp w a hlt, hσi]
      rw [hba]
    rw [hsum_eq]
    exact ((b.summable_perm σ).sum_le_tsum (Finset.range n) fun i _ ↦
      mul_nonneg (by positivity) (w.nonneg i)).trans (b.tsum_perm_le_norm_rpow σ)

/-- The finite-permutation supremum defining `(truncSeminorm p hp w n a) ^ p` is attained at some
permutation `τ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_fin_truncSeminorm_rpow_eq (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (n : ℕ) (a : LorentzSeq p hp w) :
    ∃ τ : Equiv.Perm (Fin n),
      (truncSeminorm p hp w n a) ^ p = ∑ i : Fin n, |a (τ i)| ^ p * w i.1 := by
  obtain ⟨τ, hτ⟩ :=
    Finite.exists_max (fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, |a (τ i)| ^ p * w i.1)
  refine ⟨τ, ?_⟩
  rw [truncSeminorm_rpow_eq_iSup_perm_fin]
  exact le_antisymm (ciSup_le hτ) (perm_fin_sum_le_iSup p w n a τ)

/-- The truncation seminorm `truncSeminorm p hp w n a` equals `‖a‖` if and only if `a` vanishes
at all indices `k ≥ n`. -/
theorem truncSeminorm_eq_norm_iff_eq_zero_ge (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (n : ℕ) (a : LorentzSeq p hp w) :
    truncSeminorm p hp w n a = ‖a‖ ↔ ∀ k ≥ n, a k = 0 := by
  constructor
  · intro h k hk
    by_contra hak
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    obtain ⟨τ, hτ⟩ := exists_perm_fin_truncSeminorm_rpow_eq p hp w n a
    let σfun : ℕ → ℕ := fun i ↦ if hi : i < n then (τ ⟨i, hi⟩).1 else k + (i - n)
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      dsimp only [σfun] at hij
      split_ifs at hij with hi hj hj
      · have hfin : (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩ := τ.injective (Fin.ext hij)
        exact congrArg Fin.val hfin
      · have hlt : (τ ⟨i, hi⟩).1 < n := (τ ⟨i, hi⟩).2
        omega
      · have hlt : (τ ⟨j, hj⟩).1 < n := (τ ⟨j, hj⟩).2
        omega
      · omega
    let σ : ℕ ↪ ℕ := ⟨σfun, hσ_inj⟩
    have hsum_le : ∑ i ∈ Finset.range (n + 1), |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p :=
      ((a.summable_embedding σ).sum_le_tsum (Finset.range (n + 1)) fun i _ ↦
        mul_nonneg (by positivity) (w.nonneg i)).trans (a.tsum_embedding_le_norm_rpow σ)
    have hprefix : (∑ i : Fin n, |a (σ i.1)| ^ p * w i.1) =
        ∑ i : Fin n, |a (τ i)| ^ p * w i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : i.1 < n := i.2
      simp [σ, σfun, hlt]
    have hlast : σ n = k := by simp [σ, σfun]
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), |a (σ i)| ^ p * w i =
        (truncSeminorm p hp w n a) ^ p + |a k| ^ p * w n := by
      rw [Finset.sum_range_succ, hτ, Finset.sum_range, hprefix, hlast]
    rw [hsum_eq, h] at hsum_le
    have hterm_pos : 0 < |a k| ^ p * w n :=
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hak) p) (w.pos n)
    linarith
  · intro hzero
    exact truncSeminorm_eq_norm_of_mem_range p hp w n
      ((mem_range_truncProj_iff p hp w n a).mpr hzero)

/-- Attainment of `(truncSeminorm p hp w n a) ^ p` by an embedding `σ : ℕ ↪ ℕ` mapping
`Finset.range n` into itself in nonincreasing order of `|a (σ ·)|`. -/
theorem exists_embedding_truncSeminorm_rpow_eq (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (n : ℕ) (a : LorentzSeq p hp w) :
    ∃ σ : ℕ ↪ ℕ,
      (∀ i < n, σ i < n) ∧
      (∀ i < n, ∀ j < n, i ≤ j → |a (σ j)| ≤ |a (σ i)|) ∧
      (truncSeminorm p hp w n a) ^ p = ∑ i ∈ Finset.range n, |a (σ i)| ^ p * w i := by
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨τ, hτ⟩ := exists_perm_fin_truncSeminorm_rpow_eq p hp w n a
  let f₀ : Fin n → ℝ := fun i ↦ |a i.1|
  let τ₀ : Equiv.Perm (Fin n) := Tuple.sortDesc f₀
  have hf₀_anti : Antitone (f₀ ∘ τ₀) := Tuple.antitone_sortDesc f₀
  let f : Fin n → ℝ := fun i ↦ |a (τ₀ i)| ^ p
  let g : Fin n → ℝ := fun i ↦ w i.1
  have hf_anti : Antitone f := fun i j hij ↦
    Real.rpow_le_rpow (abs_nonneg _) (hf₀_anti hij) hp_nonneg
  have hg_anti : Antitone g := fun _ _ hij ↦ w.antitone hij
  have hfg : Monovary f g := by
    intro i j hij
    have hji : j ≤ i := by
      by_contra! hlt
      exact hij.not_ge (hg_anti hlt.le)
    exact hf_anti hji
  let π : Equiv.Perm (Fin n) := τ₀.symm * τ
  have hle_sort : (truncSeminorm p hp w n a) ^ p ≤ ∑ i : Fin n, |a (τ₀ i)| ^ p * w i.1 := by
    rw [hτ]
    have hrearr := hfg.sum_comp_perm_mul_le_sum_mul (σ := π)
    have hπ : ∀ i : Fin n, f (π i) * g i = |a (τ i)| ^ p * w i.1 := fun i ↦ by
      simp [f, g, π, Equiv.Perm.mul_apply]
    simpa only [hπ] using hrearr
  have hsort_le : ∑ i : Fin n, |a (τ₀ i)| ^ p * w i.1 ≤ (truncSeminorm p hp w n a) ^ p := by
    rw [truncSeminorm_rpow_eq_iSup_perm_fin]
    exact perm_fin_sum_le_iSup p w n a τ₀
  have heq_sort : (truncSeminorm p hp w n a) ^ p = ∑ i : Fin n, |a (τ₀ i)| ^ p * w i.1 :=
    le_antisymm hle_sort hsort_le
  refine ⟨(extendPermNat n τ₀).toEmbedding, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Equiv.coe_toEmbedding, extendPermNat_apply_lt n τ₀ hi]
    exact (τ₀ ⟨i, hi⟩).2
  · intro i hi j hj hij
    simp only [Equiv.coe_toEmbedding, extendPermNat_apply_lt n τ₀ hi,
      extendPermNat_apply_lt n τ₀ hj]
    exact hf₀_anti (Fin.mk_le_mk.mpr hij)
  · rw [heq_sort, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [extendPermNat_apply_lt n τ₀ i.2]

/-! ### Three regularity conditions for `truncSeminorm` -/

/-- Second condition of regularity: the truncation seminorms increase monotonically step by step. -/
theorem truncSeminorm_le_succ (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncSeminorm p hp w n a ≤ truncSeminorm p hp w (n + 1) a := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨τ, hτ⟩ := exists_perm_fin_truncSeminorm_rpow_eq p hp w n a
  let τ' : Equiv.Perm (Fin (n + 1)) := extendPermSucc τ
  have hrpow : (truncSeminorm p hp w n a) ^ p ≤ (truncSeminorm p hp w (n + 1) a) ^ p := by
    calc
      (truncSeminorm p hp w n a) ^ p
        = ∑ i : Fin n, |a (τ i)| ^ p * w i.1 := hτ
      _ = ∑ i : Fin n, |a (τ' i.castSucc)| ^ p * w i.castSucc.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [extendPermSucc_castSucc, Fin.val_castSucc, Fin.val_castSucc]
      _ ≤ (∑ i : Fin n, |a (τ' i.castSucc)| ^ p * w i.castSucc.1) +
            |a (τ' (Fin.last n))| ^ p * w (Fin.last n).1 :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) (w.nonneg _))
      _ = ∑ i : Fin (n + 1), |a (τ' i)| ^ p * w i.1 :=
          (Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ |a (τ' i)| ^ p * w i.1)).symm
      _ ≤ ⨆ σ : Equiv.Perm (Fin (n + 1)), ∑ i : Fin (n + 1), |a (σ i)| ^ p * w i.1 :=
          perm_fin_sum_le_iSup p w (n + 1) a τ'
      _ = (truncSeminorm p hp w (n + 1) a) ^ p :=
          (truncSeminorm_rpow_eq_iSup_perm_fin p hp w (n + 1) a).symm
  exact (Real.rpow_le_rpow_iff (apply_nonneg (truncSeminorm p hp w n) a)
    (apply_nonneg (truncSeminorm p hp w (n + 1)) a) hp_pos).mp hrpow

/-- Monotonicity of the coordinate truncation seminorm family `truncSeminorm p hp w`. -/
theorem monotone_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    Monotone (truncSeminorm p hp w) :=
  monotone_nat_of_le_succ fun n a ↦ truncSeminorm_le_succ p hp w n a

/-- The coordinate truncation seminorm family `truncSeminorm p hp w` is upward directed. -/
theorem directed_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    Directed (· ≤ ·) (truncSeminorm p hp w) :=
  (monotone_truncSeminorm p hp w).directed_le

/-- First condition of regularity: `truncSeminorm p hp w n a` converges to `‖a‖` as `n → ∞`. -/
theorem tendsto_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) :
    Tendsto (fun n ↦ truncSeminorm p hp w n a) atTop (nhds ‖a‖) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hrpow : Tendsto (fun n ↦ (truncSeminorm p hp w n a) ^ p) atTop (nhds (‖a‖ ^ p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_sup : ‖a‖ ^ p - ε < ⨆ σ : ℕ ↪ ℕ, ∑' i : ℕ, |a (σ i)| ^ p * w i := by
      rw [← a.norm_rpow_eq_iSup_embedding]
      linarith
    have : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
    obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup hlt_sup
    have hsum_tend := (a.summable_embedding σ).hasSum.tendsto_sum_nat
    obtain ⟨M, hM⟩ := ((tendsto_order.mp hsum_tend).1 (‖a‖ ^ p - ε) hσ).exists
    let N : ℕ := (Finset.range M).sup σ + 1
    refine ⟨N, fun n hn ↦ ?_⟩
    have htrunc_ge : ∑ i ∈ Finset.range M, |a (σ i)| ^ p * w i ≤
        (truncSeminorm p hp w n a) ^ p := by
      have hcongr : (∑ i ∈ Finset.range M, |a (σ i)| ^ p * w i) =
          ∑ i ∈ Finset.range M, |(truncProj p hp w n a) (σ i)| ^ p * w i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hσi_lt : σ i < n := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := σ) hi)) hn
        rw [truncProj_apply_lt p hp w a hσi_lt]
      rw [hcongr, truncSeminorm_apply]
      exact (((truncProj p hp w n a).summable_embedding σ).sum_le_tsum (Finset.range M)
        fun i _ ↦ mul_nonneg (by positivity) (w.nonneg i)).trans
        ((truncProj p hp w n a).tsum_embedding_le_norm_rpow σ)
    have htrunc_le : (truncSeminorm p hp w n a) ^ p ≤ ‖a‖ ^ p :=
      Real.rpow_le_rpow (apply_nonneg (truncSeminorm p hp w n) a)
        (truncSeminorm_le_norm p hp w n a) hp_pos.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htrunc_le), neg_sub]
    linarith
  have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / p)) :=
    Real.continuous_rpow_const (one_div_nonneg.mpr hp_pos.le)
  have hlim := (hcont.tendsto (‖a‖ ^ p)).comp hrpow
  have hleft : ((fun t : ℝ ↦ t ^ (1 / p)) ∘ fun n ↦ (truncSeminorm p hp w n a) ^ p) =
      fun n ↦ truncSeminorm p hp w n a := by
    ext n
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (apply_nonneg (truncSeminorm p hp w n) a),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hright : (‖a‖ ^ p) ^ (1 / p) = ‖a‖ := by
    rw [← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rwa [hleft, hright] at hlim

/-- Least-upper-bound characterization of the norm in terms of `truncSeminorm p hp w`. -/
theorem isLUB_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) :
    IsLUB (Set.range fun n ↦ truncSeminorm p hp w n a) ‖a‖ :=
  ⟨by rintro _ ⟨n, rfl⟩; exact truncSeminorm_le_norm p hp w n a,
    fun _ hb ↦ le_of_tendsto (tendsto_truncSeminorm p hp w a)
      (Eventually.of_forall fun n ↦ hb ⟨n, rfl⟩)⟩

/-- Conditions (1) and (2) of regularity: `truncSeminorm p hp w` is norming and upward directed. -/
theorem isNormingDirected_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    Seminorm.IsNormingDirected (truncSeminorm p hp w) :=
  ⟨isLUB_truncSeminorm p hp w, directed_truncSeminorm p hp w⟩

private lemma truncSeminorm_le_sum_weights_rpow_mul_pi_norm (p : ℝ) (hp : 1 ≤ p)
    (w : WeightSequence) (n : ℕ) (d : LorentzSeq p hp w) :
    truncSeminorm p hp w n d ≤
      (∑ i ∈ Finset.range n, w i) ^ (1 / p) * ‖fun i : Fin n ↦ d i.1‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨τ, hτ⟩ := exists_perm_fin_truncSeminorm_rpow_eq p hp w n d
  let πd : Fin n → ℝ := fun i ↦ d i.1
  have hrpow : (truncSeminorm p hp w n d) ^ p ≤ (∑ i ∈ Finset.range n, w i) * ‖πd‖ ^ p := by
    calc
      (truncSeminorm p hp w n d) ^ p
        = ∑ i : Fin n, |d (τ i)| ^ p * w i.1 := hτ
      _ ≤ ∑ i : Fin n, ‖πd‖ ^ p * w i.1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : |d (τ i)| ≤ ‖πd‖ := by
            simpa only [Real.norm_eq_abs, πd] using norm_le_pi_norm πd (τ i)
          have hpow : |d (τ i)| ^ p ≤ ‖πd‖ ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hcoord hp_pos.le
          exact mul_le_mul_of_nonneg_right hpow (w.nonneg i.1)
      _ = (∑ i : Fin n, w i.1) * ‖πd‖ ^ p := by
          rw [← Finset.mul_sum, mul_comm]
      _ = (∑ i ∈ Finset.range n, w i) * ‖πd‖ ^ p := by
          rw [Finset.sum_range]
  have hpow' : truncSeminorm p hp w n d ≤
      ((∑ i ∈ Finset.range n, w i) * ‖πd‖ ^ p) ^ (1 / p) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (apply_nonneg (truncSeminorm p hp w n) d) p)
      hrpow (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul (apply_nonneg (truncSeminorm p hp w n) d),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, w i :=
    Finset.sum_nonneg fun i _ ↦ w.nonneg i
  rw [Real.mul_rpow hsum_nonneg (Real.rpow_nonneg (norm_nonneg πd) p),
    ← Real.rpow_mul (norm_nonneg πd), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow'
  exact hpow'

/-- Every bounded sequence in `LorentzSeq p hp w` admits a strictly increasing subsequence that is
Cauchy with respect to `truncSeminorm p hp w n` for a fixed cutoff `n`. -/
theorem exists_subseq_truncSeminorm_cauchySeq (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (n : ℕ) (v : ℕ → LorentzSeq p hp w) (hv : Bornology.IsBounded (Set.range v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (truncSeminorm p hp w n).IsSeminormCauchySeq (v ∘ φ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hv
  let M : ℝ := max C 0
  have hM : ∀ k : ℕ, ‖v k‖ ≤ M := fun k ↦ (hC (v k) ⟨k, rfl⟩).trans (le_max_left C 0)
  let π : LorentzSeq p hp w → (Fin n → ℝ) := fun x i ↦ x i.1
  have hπ_mem : ∀ k : ℕ, π (v k) ∈ Metric.closedBall (0 : Fin n → ℝ) M := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right C 0)]
    intro i
    exact ((v k).abs_apply_le_norm i.1).trans (hM k)
  have hcompact : IsSeqCompact (Metric.closedBall (0 : Fin n → ℝ) M) :=
    (isCompact_closedBall (0 : Fin n → ℝ) M).isSeqCompact
  obtain ⟨y, _, φ, hφ, hy⟩ := hcompact hπ_mem
  have hcauchy_π : CauchySeq ((π ∘ v) ∘ φ) := hy.cauchySeq
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨0, fun a _ b _ ↦ ?_⟩
    simpa [truncSeminorm_zero_index] using hε
  · let W : ℝ := ∑ i ∈ Finset.range n, w i
    have hW_pos : 0 < W :=
      lt_of_lt_of_le (w.pos 0) (Finset.single_le_sum (fun i _ ↦ w.nonneg i)
        (Finset.mem_range.mpr hn_pos))
    let K : ℝ := W ^ (1 / p)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos hW_pos (1 / p)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_π (ε / K) (div_pos hε hK_pos)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    let d := v (φ a) - v (φ b)
    have hπ_sub : (fun i : Fin n ↦ d i.1) = π (v (φ a)) - π (v (φ b)) := rfl
    have hle := truncSeminorm_le_sum_weights_rpow_mul_pi_norm p hp w n d
    rw [hπ_sub] at hle
    calc
      truncSeminorm p hp w n (v (φ a) - v (φ b))
        ≤ K * ‖π (v (φ a)) - π (v (φ b))‖ := hle
      _ = K * dist (π (v (φ a))) (π (v (φ b))) := by rw [dist_eq_norm]
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hN a ha b hb) hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Third condition of regularity: every bounded sequence in `LorentzSeq p hp w` admits a single
strictly increasing subsequence that is Cauchy with respect to `truncSeminorm p hp w n` for all
`n : ℕ`. -/
theorem hasBoundedCauchySubseq_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    Seminorm.HasBoundedCauchySubseq (truncSeminorm p hp w) :=
  Seminorm.hasBoundedCauchySubseq_of_countable
    (fun n v hv ↦ exists_subseq_truncSeminorm_cauchySeq p hp w n v hv)

/-- The coordinate truncation seminorms `truncSeminorm p hp w` form a regular family of seminorms
on `LorentzSeq p hp w`. -/
theorem isRegularSeminormFamily_truncSeminorm (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) :
    IsRegularSeminormFamily (truncSeminorm p hp w) :=
  ⟨isNormingDirected_truncSeminorm p hp w, hasBoundedCauchySubseq_truncSeminorm p hp w⟩

/-! ### Equinormedness and precompactness criteria on `LorentzSeq` -/

/-- A subset `A ⊆ LorentzSeq p hp w` is equinormed with respect to `truncSeminorm p hp w` if and
only if `truncSeminorm p hp w n a` converges uniformly to `‖a‖` on `A`. -/
theorem isEquinormed_truncSeminorm_iff_tendstoUniformlyOn (p : ℝ) (hp : 1 ≤ p)
    (w : WeightSequence) (A : Set (LorentzSeq p hp w)) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      TendstoUniformlyOn (fun n a ↦ truncSeminorm p hp w n a) (fun a ↦ ‖a‖) Filter.atTop A :=
  isEquinormed_nat_iff_tendstoUniformlyOn
    (monotone_truncSeminorm p hp w) (truncSeminorm_le_norm p hp w)

/-- On bounded subsets `A ⊆ LorentzSeq p hp w`, equinormedness is equivalent to uniform `p`-th
power approximation `‖a‖ ^ p ≤ (truncSeminorm p hp w n a) ^ p + ε`. -/
theorem isEquinormed_truncSeminorm_iff_rpow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      ∀ ε > 0, ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p ≤ (truncSeminorm p hp w n a) ^ p + ε :=
  isEquinormed_iff_rpow hA (zero_lt_one.trans_le hp)

/-- On bounded subsets `A ⊆ LorentzSeq p hp w`, equinormedness is equivalent to eventual uniform
`p`-th power closeness `‖a‖ ^ p - (truncSeminorm p hp w n a) ^ p < ε`. -/
theorem isEquinormed_truncSeminorm_iff_eventually_rpow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ A, ‖a‖ ^ p - (truncSeminorm p hp w n a) ^ p < ε :=
  isEquinormed_nat_iff_eventually_rpow
    (monotone_truncSeminorm p hp w) hA (zero_lt_one.trans_le hp)

/-- On bounded subsets `A ⊆ LorentzSeq p hp w`, equinormedness is equivalent to uniform convergence
of `(truncSeminorm p hp w n a) ^ p` to `‖a‖ ^ p` on `A`. -/
theorem isEquinormed_truncSeminorm_iff_tendstoUniformlyOn_rpow (p : ℝ) (hp : 1 ≤ p)
    (w : WeightSequence) {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      TendstoUniformlyOn (fun n a ↦ (truncSeminorm p hp w n a) ^ p) (fun a ↦ ‖a‖ ^ p)
        Filter.atTop A :=
  isEquinormed_nat_iff_tendstoUniformlyOn_rpow
    (monotone_truncSeminorm p hp w) (truncSeminorm_le_norm p hp w) hA (zero_lt_one.trans_le hp)

/-- Precompactness criterion on `LorentzSeq p hp w` (Corollary 3.1): a subset `A` is totally
bounded if and only if `A - A` is equinormed with respect to `truncSeminorm p hp w` and `A` is
bounded. -/
theorem totallyBounded_iff_isEquinormed_sub_and_isBounded (p : ℝ) (hp : 1 ≤ p)
    (w : WeightSequence) (A : Set (LorentzSeq p hp w)) :
    TotallyBounded A ↔
      Seminorm.IsEquinormed (truncSeminorm p hp w) (A - A) ∧ Bornology.IsBounded A :=
  (Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub
    (isNormingDirected_truncSeminorm p hp w) (hasBoundedCauchySubseq_truncSeminorm p hp w)).trans
    and_comm

/-- Relative compactness criterion on `LorentzSeq p hp w`: `closure A` is compact if and only if
`A - A` is equinormed with respect to `truncSeminorm p hp w` and `A` is bounded. -/
theorem isCompact_closure_iff_isEquinormed_sub_and_isBounded (p : ℝ) (hp : 1 ≤ p)
    (w : WeightSequence) (A : Set (LorentzSeq p hp w)) :
    IsCompact (closure A) ↔
      Seminorm.IsEquinormed (truncSeminorm p hp w) (A - A) ∧ Bornology.IsBounded A :=
  (Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    (isNormingDirected_truncSeminorm p hp w) (hasBoundedCauchySubseq_truncSeminorm p hp w)).trans
    and_comm

end Papers.arxiv_2406_09565
