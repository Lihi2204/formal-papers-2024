module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.DynamicProgramming

/-!
# Linear-Time Multiresolution Adapting-Strip Dynamic Programming (`adapt-DP`)

Dyadic multiresolution grid hierarchy (`I_r(m) = m · 2^(n - r)`), exact Euclidean Voronoi cell
decomposition on `[0, 1]^2`, adapting strip construction `R(D, lstrp)`, linear-time bin and
strip cardinality bounds (`≤ 4 * 2^r` intersected bins and `O(N)` total work), and the complete
multiresolution `adapt-DP` algorithm with boundary, monotonicity, and optimality-on-strip
guarantees under standard Lean axioms.

## Main declarations

* `dyadicSize`, `multiresIndex`, `multiresFin`, `UnitPartition.multiresSubpartition`,
  `multiresBoundary`, `multiresBoundary_lt_node_lt`, `multiresBoundary_strictMono`
* `multiresIntervalBin`, `voronoiBin`, `mem_voronoiBin_iff_nearest`,
  `iUnion_voronoiBin_eq_unitSquare`
* `intersectedBins`, `intersectedBins_nonempty`, `card_intersectedBins_linear_le`,
  `adaptingStrip`, `isValidGridSet_adaptingStrip`, `card_adaptingStrip_le`,
  `card_adaptingStrip_intersectedBins_le`, `sum_dyadicSize_range`
* `AdaptDPState`, `adaptDPStep`, `adaptDPLoop`, `adaptDP`, `adaptDPLoop_optimal_on_finalStrip`,
  `adaptDP_zero`, `adaptDP_last`, `adaptDP_strictMono`, `adaptDP_mem_Icc`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 2, lines 417–497: dyadic multiresolution hierarchy `N = M = 2^n + 1`, midpoint cell
    boundaries `r'_m, s'_m`, geometric series bound `∑_{r=1}^n (2^r + 1) = O(N)`, and Algorithm
    `adapt-DP`.
  - Section 2, lines 499–555 (Figure 2): Voronoi cell characterization of bins
    `B(m', n')` on `[0, 1]^2`, adapting strip region within `lstrp` bins below/left of intersected
    bins, `O(NI + NJ)` intersected-bin and strip bounds, and overall `O(N + M)` linearity.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2409_19380

/-! ### 1. Dyadic Multiresolution Grids and Voronoi Cell Decomposition -/

/-- Dyadic grid dimension `2^r + 1` at resolution level `r`. -/
@[expose] def dyadicSize (r : ℕ) : ℕ := 2 ^ r + 1

/-- Lower bound `2 ≤ dyadicSize r` for every `r : ℕ`. -/
theorem two_le_dyadicSize (r : ℕ) : 2 ≤ dyadicSize r := by
  unfold dyadicSize
  have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

/-- Strict lower bound `3 ≤ dyadicSize r` whenever `1 ≤ r`. -/
theorem three_le_dyadicSize {r : ℕ} (hr : 1 ≤ r) : 3 ≤ dyadicSize r := by
  unfold dyadicSize
  have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  omega

/-- Level-`r` multiresolution index map `I_r(m) = m · 2^(n - r)` (`0 ≤ m ≤ 2^r`, 0-indexed)
embedding level-`r` grid coordinates into `[0, 2^n]`. -/
@[expose] def multiresIndex (n r m : ℕ) : ℕ := m * 2 ^ (n - r)

/-- Boundary alignment `multiresIndex n r 0 = 0`. -/
@[simp, grind =]
theorem multiresIndex_zero (n r : ℕ) : multiresIndex n r 0 = 0 :=
  zero_mul _

/-- Terminal boundary alignment `multiresIndex n r (2 ^ r) = 2 ^ n` when `r ≤ n`. -/
@[simp, grind =]
theorem multiresIndex_last {n r : ℕ} (hrn : r ≤ n) :
    multiresIndex n r (2 ^ r) = 2 ^ n := by
  rw [multiresIndex, ← pow_add, Nat.add_sub_cancel' hrn]

/-- Strict monotonicity of `multiresIndex n r`. -/
theorem multiresIndex_strictMono (n r : ℕ) : StrictMono (multiresIndex n r) := fun _ _ hab ↦
  Nat.mul_lt_mul_of_pos_right hab (Nat.two_pow_pos _)

/-- Boundedness `multiresIndex n r m < dyadicSize n` whenever `r ≤ n` and `m < dyadicSize r`. -/
theorem multiresIndex_lt_dyadicSize {n r m : ℕ} (hrn : r ≤ n) (hm : m < dyadicSize r) :
    multiresIndex n r m < dyadicSize n := by
  have hm_le : m ≤ 2 ^ r := Nat.lt_succ_iff.mp hm
  have hle : multiresIndex n r m ≤ multiresIndex n r (2 ^ r) :=
    (multiresIndex_strictMono n r).monotone hm_le
  rw [multiresIndex_last hrn] at hle
  exact Nat.lt_succ_of_le hle

/-- Nested inclusion of coarse level `r` indices into level `r + 1` (`I_r(m) = I_{r+1}(2m)`). -/
theorem multiresIndex_succ {n r : ℕ} (hrn : r + 1 ≤ n) (m : ℕ) :
    multiresIndex n r m = multiresIndex n (r + 1) (2 * m) := by
  unfold multiresIndex
  have hexp : n - r = 1 + (n - (r + 1)) := by omega
  rw [hexp, pow_add, pow_one]
  ring

/-- Fin-valued level-`r` index embedding `Fin (dyadicSize r) → Fin (dyadicSize n)` for `r ≤ n`. -/
@[expose] def multiresFin {n r : ℕ} (hrn : r ≤ n) (m : Fin (dyadicSize r)) :
    Fin (dyadicSize n) :=
  ⟨multiresIndex n r m.1, multiresIndex_lt_dyadicSize hrn m.2⟩

/-- Strict monotonicity of `multiresFin`. -/
theorem multiresFin_strictMono {n r : ℕ} (hrn : r ≤ n) : StrictMono (multiresFin hrn) :=
  fun _ _ hab ↦ Fin.lt_def.mpr (multiresIndex_strictMono n r (Fin.lt_def.mp hab))

/-- `multiresFin hrn 0 = 0`. -/
@[simp, grind =]
theorem multiresFin_zero {n r : ℕ} (hrn : r ≤ n) :
    multiresFin hrn ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ :=
  Fin.ext (multiresIndex_zero n r)

/-- `multiresFin hrn ⟨2^r, _⟩ = ⟨2^n, _⟩`. -/
@[simp, grind =]
theorem multiresFin_last {n r : ℕ} (hrn : r ≤ n) :
    multiresFin hrn ⟨dyadicSize r - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ =
      ⟨dyadicSize n - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ :=
  Fin.ext (by
    change multiresIndex n r (2 ^ r + 1 - 1) = 2 ^ n + 1 - 1
    simp [multiresIndex_last hrn])

/-- Full-resolution identity `multiresFin le_rfl m = m`. -/
@[simp, grind =]
theorem multiresFin_refl (n : ℕ) (m : Fin (dyadicSize n)) :
    multiresFin (le_refl n) m = m := by
  ext
  simp [multiresFin, multiresIndex]

/-- Coarse-level partition induced by pulling back `P : UnitPartition (dyadicSize n)` along
`multiresFin hrn`. -/
@[expose] noncomputable def UnitPartition.multiresSubpartition {n r : ℕ}
    (P : UnitPartition (dyadicSize n)) (hrn : r ≤ n) : UnitPartition (dyadicSize r) where
  hN := two_le_dyadicSize r
  pts m := P.pts (multiresFin hrn m)
  pts_zero := by simpa [multiresFin_zero] using P.pts_zero
  pts_last := by
    have hlast : (⟨dyadicSize r - 1, by
        have := two_le_dyadicSize r; omega⟩ : Fin (dyadicSize r)) =
        ⟨dyadicSize r - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ := rfl
    rw [hlast, multiresFin_last hrn]
    exact P.pts_last
  strictMono := P.strictMono.comp (multiresFin_strictMono hrn)

/-- Interior Voronoi cell boundaries `r'_m = (t_{I(m)} + t_{I(m+1)}) / 2` for `1 ≤ m ≤ 2^r - 2`,
with `r'_0 = 0` and `r'_{2^r - 1} = 1`, matching lines 8, 12, 14, 15 of Algorithm `adapt-DP`. -/
@[expose] noncomputable def multiresBoundary {n r : ℕ} (hrn : r ≤ n)
    (P : UnitPartition (dyadicSize n)) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if hm : m + 2 < dyadicSize r then
    (P.pts (multiresFin hrn ⟨m, by omega⟩) + P.pts (multiresFin hrn ⟨m + 1, by omega⟩)) / 2
  else 1

/-- Initial boundary value `multiresBoundary hrn P 0 = 0`. -/
@[simp, grind =]
theorem multiresBoundary_zero {n r : ℕ} (hrn : r ≤ n) (P : UnitPartition (dyadicSize n)) :
    multiresBoundary hrn P 0 = 0 :=
  (by simp [multiresBoundary] : multiresBoundary hrn P 0 = 0)

/-- Terminal boundary value `multiresBoundary hrn P (2^r - 1) = 1` (`1 ≤ r`). -/
@[simp, grind =]
theorem multiresBoundary_last {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P : UnitPartition (dyadicSize n)) :
    multiresBoundary hrn P (dyadicSize r - 2) = 1 := by
  have h3 := three_le_dyadicSize hr
  have hne : dyadicSize r - 2 ≠ 0 := by omega
  have hnot : ¬ (dyadicSize r - 2 + 2 < dyadicSize r) := by omega
  exact (by rw [multiresBoundary, ite_eq_right hne, dite_eq_right hnot] :
    multiresBoundary hrn P (dyadicSize r - 2) = 1)

/-- Strict ordering `r'_{m-1} < t_{I(m)} < r'_m` around interior coarse nodes `1 ≤ m ≤ 2^r - 1`. -/
theorem multiresBoundary_lt_node_lt {n r : ℕ} (hrn : r ≤ n)
    (P : UnitPartition (dyadicSize n)) (m : Fin (dyadicSize r))
    (hm0 : 0 < m.1) (hmL : m.1 < dyadicSize r - 1) :
    multiresBoundary hrn P (m.1 - 1) < P.pts (multiresFin hrn m) ∧
      P.pts (multiresFin hrn m) < multiresBoundary hrn P m.1 := by
  have hm_sub : m.1 - 1 + 2 < dyadicSize r := by omega
  have hm_eq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (dyadicSize r)) = m :=
    Fin.ext (by change m.1 - 1 + 1 = m.1; omega)
  have h_left : multiresBoundary hrn P (m.1 - 1) < P.pts (multiresFin hrn m) := by
    by_cases h1 : m.1 - 1 = 0
    · rw [multiresBoundary, ite_eq_left h1, ← P.pts_zero]
      exact P.strictMono (Fin.lt_def.mpr (by
        change 0 < multiresIndex n r m.1
        have := multiresIndex_strictMono n r hm0; rwa [multiresIndex_zero] at this))
    · rw [multiresBoundary, ite_eq_right h1, dite_eq_left hm_sub, hm_eq]
      have hlt := P.strictMono (multiresFin_strictMono hrn (Fin.lt_def.mpr (by
        change m.1 - 1 < m.1; omega) : (⟨m.1 - 1, by omega⟩ : Fin (dyadicSize r)) < m))
      linarith
  have h_right : P.pts (multiresFin hrn m) < multiresBoundary hrn P m.1 := by
    have hm0' : m.1 ≠ 0 := by omega
    by_cases hm_succ : m.1 + 2 < dyadicSize r
    · rw [multiresBoundary, ite_eq_right hm0', dite_eq_left hm_succ]
      have hlt := P.strictMono (multiresFin_strictMono hrn (Fin.lt_def.mpr (by
        change m.1 < m.1 + 1; omega) : m < (⟨m.1 + 1, by omega⟩ : Fin (dyadicSize r))))
      linarith
    · rw [multiresBoundary, ite_eq_right hm0', dite_eq_right hm_succ, ← P.pts_last]
      exact P.strictMono (by
        rw [Fin.lt_def]
        change multiresIndex n r m.1 < dyadicSize n - 1
        have hlt : multiresIndex n r m.1 < multiresIndex n r (2 ^ r) :=
          multiresIndex_strictMono n r (by unfold dyadicSize at hmL; omega)
        rw [multiresIndex_last hrn] at hlt
        unfold dyadicSize
        omega)
  exact ⟨h_left, h_right⟩

/-- Strict monotonicity of the boundary sequence `m ↦ multiresBoundary hrn P m` on
`0 ≤ m ≤ dyadicSize r - 2` (`1 ≤ r`). -/
theorem multiresBoundary_strictMono {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P : UnitPartition (dyadicSize n)) {m₁ m₂ : ℕ} (hm : m₁ < m₂) (hm2 : m₂ ≤ dyadicSize r - 2) :
    multiresBoundary hrn P m₁ < multiresBoundary hrn P m₂ := by
  have h3 := three_le_dyadicSize hr
  suffices hstep : ∀ k : ℕ, k + 1 ≤ dyadicSize r - 2 →
      multiresBoundary hrn P k < multiresBoundary hrn P (k + 1) by
    have hadd : ∀ d : ℕ, m₁ + d + 1 ≤ dyadicSize r - 2 →
        multiresBoundary hrn P m₁ < multiresBoundary hrn P (m₁ + d + 1) := by
      intro d
      induction d with
      | zero => exact hstep m₁
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (m₁ + d + 1) hd)
    obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d + 1 := ⟨m₂ - m₁ - 1, by omega⟩
    exact hadd d hm2
  intro k hk
  have hk_lt : k + 1 < dyadicSize r - 1 := by omega
  have hlt_ds : k + 1 < dyadicSize r := by omega
  have hnd := multiresBoundary_lt_node_lt hrn P ⟨k + 1, hlt_ds⟩ (by change 0 < k + 1; omega) hk_lt
  exact hnd.1.trans hnd.2

/-- 1D closed Voronoi interval `[r'_{m-1}, r'_m]` (`1 ≤ m ≤ 2^r - 1`). -/
@[expose] noncomputable def multiresIntervalBin {n r : ℕ} (hrn : r ≤ n)
    (P : UnitPartition (dyadicSize n)) (m : ℕ) : Set ℝ :=
  Icc (multiresBoundary hrn P (m - 1)) (multiresBoundary hrn P m)

/-- 2D Voronoi cell bin `B(m', n') = [r'_{m'-1}, r'_{m'}] × [s'_{n'-1}, s'_{n'}]` for interior
coarse indices `1 ≤ m' ≤ 2^r - 1` and `1 ≤ n' ≤ 2^r - 1` (lines 20–22 of `adapt-DP`). -/
@[expose] noncomputable def voronoiBin {n r : ℕ} (hrn : r ≤ n)
    (P₁ P₂ : UnitPartition (dyadicSize n)) (m' n' : ℕ) : Set (ℝ × ℝ) :=
  multiresIntervalBin hrn P₁ m' ×ˢ multiresIntervalBin hrn P₂ n'

/-- Exact 1D Voronoi cell equivalence: `x ∈ [r'_{m'-1}, r'_{m'}]` iff `t_{I(m')}` is a nearest
interior coarse node (`1 ≤ k ≤ 2^r - 1`) to `x ∈ [0, 1]`. -/
theorem mem_multiresIntervalBin_iff_nearest {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P : UnitPartition (dyadicSize n)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {m' : ℕ} (hm1 : 1 ≤ m') (hm2 : m' ≤ dyadicSize r - 2) :
    x ∈ multiresIntervalBin hrn P m' ↔
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ dyadicSize r - 2),
        |x - P.pts (multiresFin hrn ⟨m', by omega⟩)| ≤
          |x - P.pts (multiresFin hrn ⟨k, by omega⟩)| := by
  have h3 := three_le_dyadicSize hr
  have hmid : ∀ a b : ℝ, a < b → (|x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2) := by
    intro a b hab
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  have hmid_rev : ∀ a b : ℝ, a < b → (|x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x) := by
    intro a b hab
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  have hL_iff : multiresBoundary hrn P (m' - 1) ≤ x ↔
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < m'),
        |x - P.pts (multiresFin hrn ⟨m', by omega⟩)| ≤
          |x - P.pts (multiresFin hrn ⟨k, by omega⟩)| := by
    by_cases hm_eq : m' = 1
    · subst hm_eq
      simp only [Nat.sub_self, multiresBoundary_zero, hx.1, true_iff]
      intro k hk1 hklt; omega
    · have hsub : m' - 1 ≠ 0 := by omega
      have hsub_lt : m' - 1 + 2 < dyadicSize r := by omega
      have heq_m : (⟨m' - 1 + 1, by omega⟩ : Fin (dyadicSize r)) = ⟨m', by omega⟩ :=
        Fin.ext (by change m' - 1 + 1 = m'; omega)
      have hlt_ab : P.pts (multiresFin hrn ⟨m' - 1, by omega⟩) <
          P.pts (multiresFin hrn ⟨m', by omega⟩) :=
        P.strictMono (multiresFin_strictMono hrn (Fin.lt_def.mpr (by
          change m' - 1 < m'; omega) :
          (⟨m' - 1, by omega⟩ : Fin (dyadicSize r)) < ⟨m', by omega⟩))
      have hbd_eq : multiresBoundary hrn P (m' - 1) =
          (P.pts (multiresFin hrn ⟨m' - 1, by omega⟩) +
            P.pts (multiresFin hrn ⟨m', by omega⟩)) / 2 := by
        rw [multiresBoundary, ite_eq_right hsub, dite_eq_left hsub_lt, heq_m]
      rw [hbd_eq]
      constructor
      · intro hle k hk1 hklt
        have hk_le : P.pts (multiresFin hrn ⟨k, by omega⟩) ≤
            P.pts (multiresFin hrn ⟨m' - 1, by omega⟩) :=
          (P.strictMono.comp (multiresFin_strictMono hrn)).monotone (Fin.le_def.mpr (by
            change k ≤ m' - 1; omega))
        have hlt_km : P.pts (multiresFin hrn ⟨k, by omega⟩) <
            P.pts (multiresFin hrn ⟨m', by omega⟩) := hk_le.trans_lt hlt_ab
        rw [hmid_rev _ _ hlt_km]
        linarith
      · intro hall
        have hprev := hall (m' - 1) (by omega) (by omega)
        rwa [hmid_rev _ _ hlt_ab] at hprev
  have hR_iff : x ≤ multiresBoundary hrn P m' ↔
      ∀ (k : ℕ) (hkgt : m' < k) (hk2 : k ≤ dyadicSize r - 2),
        |x - P.pts (multiresFin hrn ⟨m', by omega⟩)| ≤
          |x - P.pts (multiresFin hrn ⟨k, by omega⟩)| := by
    by_cases hm_eq : m' = dyadicSize r - 2
    · subst hm_eq
      rw [multiresBoundary_last hrn hr]
      simp only [hx.2, true_iff]
      intro k hkgt hk2; omega
    · have hm_ne0 : m' ≠ 0 := by omega
      have hm_succ : m' + 2 < dyadicSize r := by omega
      have hm_succ1 : m' + 1 < dyadicSize r := by omega
      have hlt_ab : P.pts (multiresFin hrn ⟨m', by omega⟩) <
          P.pts (multiresFin hrn ⟨m' + 1, hm_succ1⟩) :=
        P.strictMono (multiresFin_strictMono hrn (Fin.lt_def.mpr (by
          change m' < m' + 1; omega) :
          (⟨m', by omega⟩ : Fin (dyadicSize r)) < ⟨m' + 1, hm_succ1⟩))
      have hbd_eq : multiresBoundary hrn P m' =
          (P.pts (multiresFin hrn ⟨m', by omega⟩) +
            P.pts (multiresFin hrn ⟨m' + 1, hm_succ1⟩)) / 2 := by
        rw [multiresBoundary, ite_eq_right hm_ne0, dite_eq_left hm_succ]
      rw [hbd_eq]
      constructor
      · intro hle k hk_gt hk_ub
        have hk_ge : P.pts (multiresFin hrn ⟨m' + 1, hm_succ1⟩) ≤
            P.pts (multiresFin hrn ⟨k, by omega⟩) :=
          (P.strictMono.comp (multiresFin_strictMono hrn)).monotone (Fin.le_def.mpr (by
            change m' + 1 ≤ k; omega))
        have hlt_mk : P.pts (multiresFin hrn ⟨m', by omega⟩) <
            P.pts (multiresFin hrn ⟨k, by omega⟩) := hlt_ab.trans_le hk_ge
        rw [hmid _ _ hlt_mk]
        linarith
      · intro hall
        have hnext := hall (m' + 1) (by omega) (by omega)
        rwa [hmid _ _ hlt_ab] at hnext
  constructor
  · intro ⟨h1, h2⟩ k hk1 hk2
    rcases lt_trichotomy k m' with hlt | rfl | hgt
    · exact hL_iff.mp h1 k hk1 hlt
    · exact le_rfl
    · exact hR_iff.mp h2 k hgt hk2
  · intro hall
    exact ⟨hL_iff.mpr fun k hk1 hklt ↦ hall k hk1 (by omega),
      hR_iff.mpr fun k hkgt hk2 ↦ hall k (by omega) hk2⟩

/-- Exact 2D Euclidean Voronoi cell characterization of `voronoiBin hrn P₁ P₂ m' n'`:
`(x, y) ∈ B(m', n')` iff `(t_{I(m')}, z_{I(n')})` minimizes squared Euclidean distance among all
interior coarse grid points `(t_{I(k)}, z_{I(l)})` (`1 ≤ k, l ≤ 2^r - 1`). -/
theorem mem_voronoiBin_iff_nearest {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    {m' n' : ℕ} (hm1 : 1 ≤ m') (hm2 : m' ≤ dyadicSize r - 2)
    (hn1 : 1 ≤ n') (hn2 : n' ≤ dyadicSize r - 2) :
    (x, y) ∈ voronoiBin hrn P₁ P₂ m' n' ↔
      ∀ (k l : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ dyadicSize r - 2)
        (hl1 : 1 ≤ l) (hl2 : l ≤ dyadicSize r - 2),
        (x - P₁.pts (multiresFin hrn ⟨m', by omega⟩)) ^ 2 +
            (y - P₂.pts (multiresFin hrn ⟨n', by omega⟩)) ^ 2 ≤
          (x - P₁.pts (multiresFin hrn ⟨k, by omega⟩)) ^ 2 +
            (y - P₂.pts (multiresFin hrn ⟨l, by omega⟩)) ^ 2 := by
  have hx_iff := mem_multiresIntervalBin_iff_nearest hrn hr P₁ hx hm1 hm2
  have hy_iff := mem_multiresIntervalBin_iff_nearest hrn hr P₂ hy hn1 hn2
  simp only [voronoiBin, Set.mem_prod, hx_iff, hy_iff]
  constructor
  · intro ⟨hxm, hyn⟩ k l hk1 hk2 hl1 hl2
    have h1 : (x - P₁.pts (multiresFin hrn ⟨m', by omega⟩)) ^ 2 ≤
        (x - P₁.pts (multiresFin hrn ⟨k, by omega⟩)) ^ 2 :=
      sq_le_sq.mpr (hxm k hk1 hk2)
    have h2 : (y - P₂.pts (multiresFin hrn ⟨n', by omega⟩)) ^ 2 ≤
        (y - P₂.pts (multiresFin hrn ⟨l, by omega⟩)) ^ 2 :=
      sq_le_sq.mpr (hyn l hl1 hl2)
    linarith
  · intro hdist
    refine ⟨fun k hk1 hk2 ↦ sq_le_sq.mp ?_, fun l hl1 hl2 ↦ sq_le_sq.mp ?_⟩
    · have := hdist k n' hk1 hk2 hn1 hn2
      linarith
    · have := hdist m' l hm1 hm2 hl1 hl2
      linarith

/-- Union of all interior Voronoi cells `voronoiBin hrn P₁ P₂ m' n'` (`1 ≤ m', n' ≤ 2^r - 1`)
covers the entire unit square `[0, 1] × [0, 1]`. -/
theorem iUnion_voronoiBin_eq_unitSquare {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ m' n' : ℕ, 1 ≤ m' ∧ m' ≤ dyadicSize r - 2 ∧
      1 ≤ n' ∧ n' ≤ dyadicSize r - 2 ∧
      (x, y) ∈ voronoiBin hrn P₁ P₂ m' n' := by
  have h3 := three_le_dyadicSize hr
  have h1d : ∀ (P : UnitPartition (dyadicSize n)) {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ dyadicSize r - 2 ∧ z ∈ multiresIntervalBin hrn P m' := by
    intro P z hz
    let S : Finset ℕ := Finset.Icc 1 (dyadicSize r - 2)
    have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨m', hm'_mem, hm'_min⟩ := Finset.exists_min_image S
      (fun k ↦ if hk : k < dyadicSize r then |z - P.pts (multiresFin hrn ⟨k, hk⟩)| else 0) hS
    have hm'12 := Finset.mem_Icc.mp hm'_mem
    refine ⟨m', hm'12.1, hm'12.2, ?_⟩
    rw [mem_multiresIntervalBin_iff_nearest hrn hr P hz hm'12.1 hm'12.2]
    intro k hk1 hk2
    have hmin := hm'_min k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hmin
    exact hmin
  obtain ⟨m', hm1, hm2, hxm⟩ := h1d P₁ hx
  obtain ⟨n', hn1, hn2, hyn⟩ := h1d P₂ hy
  exact ⟨m', n', hm1, hm2, hn1, hn2, ⟨hxm, hyn⟩⟩

/-! ### 2. Intersected Bins, Adapting Strip, Linear-Time Bounds, and `adapt-DP` -/

/-- Interior Voronoi cell indices `(m', n')` intersected by the graph of `c : GridChain`
(`D` in lines 18–29 of Algorithm `adapt-DP`). -/
noncomputable def intersectedBins {n r : ℕ} (hrn : r ≤ n)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {R : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))}
    (c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) R) :
    Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 (dyadicSize r - 2) ×ˢ Finset.Icc 1 (dyadicSize r - 2)).filter fun mn ↦
    ∃ t ∈ Icc (0 : ℝ) 1, (t, c.eval P₁ P₂ t) ∈ voronoiBin hrn P₁ P₂ mn.1 mn.2

/-- Membership characterization for `intersectedBins`. -/
@[grind =]
theorem mem_intersectedBins {n r : ℕ} (hrn : r ≤ n)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {R : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))}
    (c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) R) (mn : ℕ × ℕ) :
    mn ∈ intersectedBins hrn P₁ P₂ c ↔
      1 ≤ mn.1 ∧ mn.1 ≤ dyadicSize r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ dyadicSize r - 2 ∧
      ∃ t ∈ Icc (0 : ℝ) 1, (t, c.eval P₁ P₂ t) ∈ voronoiBin hrn P₁ P₂ mn.1 mn.2 := by
  classical
  exact (by simp [intersectedBins, and_assoc] :
    mn ∈ intersectedBins hrn P₁ P₂ c ↔
      1 ≤ mn.1 ∧ mn.1 ≤ dyadicSize r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ dyadicSize r - 2 ∧
      ∃ t ∈ Icc (0 : ℝ) 1, (t, c.eval P₁ P₂ t) ∈ voronoiBin hrn P₁ P₂ mn.1 mn.2)

/-- `intersectedBins` is nonempty whenever `1 ≤ r`. -/
theorem intersectedBins_nonempty {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {R : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))}
    (c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) R) :
    (intersectedBins hrn P₁ P₂ c).Nonempty := by
  have hc0 : c.eval P₁ P₂ 0 ∈ Icc (0 : ℝ) 1 := c.eval_mem_Icc P₁ P₂ ⟨le_rfl, zero_le_one⟩
  obtain ⟨m', n', hm1, hm2, hn1, hn2, hbin⟩ :=
    iUnion_voronoiBin_eq_unitSquare hrn hr P₁ P₂ ⟨le_rfl, zero_le_one⟩ hc0
  exact ⟨(m', n'), (mem_intersectedBins hrn P₁ P₂ c (m', n')).mpr
    ⟨hm1, hm2, hn1, hn2, 0, ⟨le_rfl, zero_le_one⟩, hbin⟩⟩

/-- Linear-time bin cardinality bound: any strictly monotone graph `(t, c.eval P₁ P₂ t)`
intersects at most `4 * 2 ^ r` Voronoi bins `B(m', n')`, because at most `2` intersected bins can
lie on each antidiagonal `m' + n' = s`. -/
theorem card_intersectedBins_linear_le {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {R : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))}
    (c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) R) :
    (intersectedBins hrn P₁ P₂ c).card ≤ 4 * 2 ^ r := by
  let D := intersectedBins hrn P₁ P₂ c
  have hD_diag : ∀ s : ℕ, (D.filter fun mn ↦ mn.1 + mn.2 = s).card ≤ 2 := by
    intro s
    by_contra hgt
    have h2lt : 2 < (D.filter fun mn ↦ mn.1 + mn.2 = s).card := by omega
    rw [Finset.two_lt_card_iff] at h2lt
    rcases h2lt with ⟨a, b, c₀, ha, hb, hc, hab, hac, hbc⟩
    have ha_sum : a.1 + a.2 = s := (Finset.mem_filter.mp ha).2
    have hb_sum : b.1 + b.2 = s := (Finset.mem_filter.mp hb).2
    have hc_sum : c₀.1 + c₀.2 = s := (Finset.mem_filter.mp hc).2
    have hno_jump : ∀ u v : ℕ × ℕ,
        u ∈ D → v ∈ D → u.1 + u.2 = s → v.1 + v.2 = s → u.1 + 1 < v.1 → False := by
      intro u v hu hv hus hvs hgap
      rcases (mem_intersectedBins hrn P₁ P₂ c u).mp hu with
        ⟨hu1a, hu1b, hu2a, hu2b, t₁, _, hb1⟩
      rcases (mem_intersectedBins hrn P₁ P₂ c v).mp hv with
        ⟨hv1a, hv1b, hv2a, hv2b, t₂, _, hb2⟩
      have hxt : multiresBoundary hrn P₁ u.1 < multiresBoundary hrn P₁ (v.1 - 1) :=
        multiresBoundary_strictMono hrn hr P₁ (by omega) (by omega)
      have ht_lt : t₁ < t₂ :=
        hb1.1.2.trans_lt (hxt.trans_le hb2.1.1)
      have hy_lt : c.eval P₁ P₂ t₁ < c.eval P₁ P₂ t₂ := c.strictMono_eval P₁ P₂ ht_lt
      have hyt : multiresBoundary hrn P₂ v.2 ≤ multiresBoundary hrn P₂ (u.2 - 1) := by
        by_cases heq : v.2 = u.2 - 1
        · rw [heq]
        · exact (multiresBoundary_strictMono hrn hr P₂ (by omega) (by omega)).le
      have hy_le : c.eval P₁ P₂ t₂ ≤ c.eval P₁ P₂ t₁ :=
        hb2.2.2.trans (hyt.trans hb1.2.1)
      linarith
    have hne1 : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h (by omega))
    have hne2 : a.1 ≠ c₀.1 := fun h ↦ hac (Prod.ext h (by omega))
    have hne3 : b.1 ≠ c₀.1 := fun h ↦ hbc (Prod.ext h (by omega))
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne3 with h3' | h3'
    · exact hno_jump a c₀ (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hc).1 ha_sum hc_sum
        (by omega)
    · exact hno_jump a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ha_sum hb_sum
        (by omega)
    · omega
    · exact hno_jump c₀ b (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hb).1 hc_sum hb_sum
        (by omega)
    · exact hno_jump b c₀ (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hb_sum hc_sum
        (by omega)
    · omega
    · exact hno_jump b a (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).1 hb_sum ha_sum
        (by omega)
    · exact hno_jump c₀ a (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp ha).1 hc_sum ha_sum
        (by omega)
  have hmaps : ∀ mn ∈ D, mn.1 + mn.2 ∈ Finset.Icc 2 (2 * (dyadicSize r - 2)) := by
    intro mn hmn
    rcases (mem_intersectedBins hrn P₁ P₂ c mn).mp hmn with ⟨h1, h2, h3, h4, _⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    D.card = ∑ s ∈ Finset.Icc 2 (2 * (dyadicSize r - 2)),
        (D.filter fun mn ↦ mn.1 + mn.2 = s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext mn
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨mn.1 + mn.2, hmaps mn h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      · intro s₁ _ s₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro mn hmn1 hmn2
        exact hne ((Finset.mem_filter.mp hmn1).2.symm.trans (Finset.mem_filter.mp hmn2).2)
    _ ≤ ∑ _s ∈ Finset.Icc 2 (2 * (dyadicSize r - 2)), 2 :=
      Finset.sum_le_sum fun s _ ↦ hD_diag s
    _ = (Finset.Icc 2 (2 * (dyadicSize r - 2))).card * 2 := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 2 ^ r := by
      rw [Nat.card_Icc]
      unfold dyadicSize
      omega

private noncomputable def stripHoriz {n r : ℕ} (hrn : r ≤ n) (lstrp : ℕ) (mn : ℕ × ℕ) :
    Finset (Fin (dyadicSize n) × Fin (dyadicSize n)) := by
  classical
  exact (Finset.Icc (max 1 (mn.1 - lstrp)) mn.1).filterMap
    (fun i' ↦ if hi : i' < dyadicSize r then
      if hn : mn.2 < dyadicSize r then
        some (multiresFin hrn ⟨i', hi⟩, multiresFin hrn ⟨mn.2, hn⟩)
      else none else none)
    (fun a b fa hfa hfb ↦ by
      by_cases ha1 : a < dyadicSize r <;> by_cases ha2 : mn.2 < dyadicSize r <;>
        simp only [ha1, ha2, dite_true, dite_false] at hfa
      · by_cases hb1 : b < dyadicSize r <;>
          simp only [hb1, ha2, dite_true, dite_false] at hfb
        · rw [Option.mem_def, Option.some.injEq] at hfa hfb
          have h1 : (multiresFin hrn ⟨a, ha1⟩).1 = (multiresFin hrn ⟨b, hb1⟩).1 :=
            congrArg (fun p : Fin _ × Fin _ ↦ p.1.1) (hfa.trans hfb.symm)
          exact (multiresIndex_strictMono n r).injective h1
        · cases hfb
      all_goals cases hfa)

private noncomputable def stripVert {n r : ℕ} (hrn : r ≤ n) (lstrp : ℕ) (mn : ℕ × ℕ) :
    Finset (Fin (dyadicSize n) × Fin (dyadicSize n)) := by
  classical
  exact (Finset.Icc (max 1 (mn.2 - lstrp)) mn.2).filterMap
    (fun j' ↦ if hm : mn.1 < dyadicSize r then
      if hj : j' < dyadicSize r then
        some (multiresFin hrn ⟨mn.1, hm⟩, multiresFin hrn ⟨j', hj⟩)
      else none else none)
    (fun a b fa hfa hfb ↦ by
      by_cases ha1 : mn.1 < dyadicSize r <;> by_cases ha2 : a < dyadicSize r <;>
        simp only [ha1, ha2, dite_true, dite_false] at hfa
      · by_cases hb2 : b < dyadicSize r <;>
          simp only [ha1, hb2, dite_true, dite_false] at hfb
        · rw [Option.mem_def, Option.some.injEq] at hfa hfb
          have h2 : (multiresFin hrn ⟨a, ha2⟩).1 = (multiresFin hrn ⟨b, hb2⟩).1 :=
            congrArg (fun p : Fin _ × Fin _ ↦ p.2.1) (hfa.trans hfb.symm)
          exact (multiresIndex_strictMono n r).injective h2
        · cases hfb
      all_goals cases hfa)

/-- Adapting strip vertex set `R(D, lstrp)` constructed in lines 30–37 of Algorithm `adapt-DP`:
contains `(0, 0)`, `(2^n, 2^n)`, and for each intersected bin `(m', n') ∈ D`, the horizontal
band `{(I(i'), J(n')) | max 1 (m' - lstrp) ≤ i' ≤ m'}` and vertical band
`{(I(m'), J(j')) | max 1 (n' - lstrp) ≤ j' ≤ n'}`. -/
noncomputable def adaptingStrip {n r : ℕ} (hrn : r ≤ n) (D : Finset (ℕ × ℕ)) (lstrp : ℕ) :
    Finset (Fin (dyadicSize n) × Fin (dyadicSize n)) :=
  insert (gridOrigin (two_le_dyadicSize n) (two_le_dyadicSize n))
    (insert (gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n))
      (D.biUnion fun mn ↦ stripHoriz hrn lstrp mn ∪ stripVert hrn lstrp mn))

/-- `adaptingStrip` satisfies `IsValidGridSet` whenever `D ⊆ [1, 2^r - 1] × [1, 2^r - 1]`. -/
theorem isValidGridSet_adaptingStrip {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    {D : Finset (ℕ × ℕ)}
    (hD : ∀ mn ∈ D, 1 ≤ mn.1 ∧ mn.1 ≤ dyadicSize r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ dyadicSize r - 2) (lstrp : ℕ) :
    IsValidGridSet (two_le_dyadicSize n) (two_le_dyadicSize n)
      (adaptingStrip hrn D lstrp) := by
  have h3 := three_le_dyadicSize hr
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · change gridOrigin (two_le_dyadicSize n) (two_le_dyadicSize n) ∈ adaptingStrip hrn D lstrp
    rw [adaptingStrip, Finset.mem_insert]
    left; rfl
  · change gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n) ∈ adaptingStrip hrn D lstrp
    rw [adaptingStrip, Finset.mem_insert, Finset.mem_insert]
    right; left; rfl
  simp only [adaptingStrip, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union] at hp
  rcases hp with rfl | rfl | ⟨mn, hmnD, hp1 | hp2⟩
  · left; rfl
  · right; left; rfl
  · right; right
    dsimp [stripHoriz] at hp1
    rw [Finset.mem_filterMap] at hp1
    rcases hp1 with ⟨i', hi'_mem, heq⟩
    have hi'_rng := Finset.mem_Icc.mp hi'_mem
    rcases hD mn hmnD with ⟨_, hm2, hn1, hn2⟩
    have hi : i' < dyadicSize r := by omega
    have hn : mn.2 < dyadicSize r := by omega
    rw [dite_eq_left hi, dite_eq_left hn, Option.some.injEq] at heq
    subst heq
    have hi1 : 1 ≤ i' := le_trans (le_max_left _ _) hi'_rng.1
    have hlt1 : 0 < (multiresFin hrn ⟨i', hi⟩).1 := by
      have h := multiresIndex_strictMono n r hi1
      rwa [multiresIndex_zero] at h
    have hlt2 : (multiresFin hrn ⟨i', hi⟩).1 < dyadicSize n - 1 := by
      have himax : i' < 2 ^ r := by
        have hds : dyadicSize r = 2 ^ r + 1 := rfl
        omega
      have h := multiresIndex_strictMono n r himax
      have hds : dyadicSize n = 2 ^ n + 1 := rfl
      rw [multiresIndex_last hrn] at h
      change multiresIndex n r i' < dyadicSize n - 1
      omega
    have hlt3 : 0 < (multiresFin hrn ⟨mn.2, hn⟩).1 := by
      have h := multiresIndex_strictMono n r hn1
      rwa [multiresIndex_zero] at h
    have hlt4 : (multiresFin hrn ⟨mn.2, hn⟩).1 < dyadicSize n - 1 := by
      have hnmax : mn.2 < 2 ^ r := by
        have hds : dyadicSize r = 2 ^ r + 1 := rfl
        omega
      have h := multiresIndex_strictMono n r hnmax
      have hds : dyadicSize n = 2 ^ n + 1 := rfl
      rw [multiresIndex_last hrn] at h
      change multiresIndex n r mn.2 < dyadicSize n - 1
      omega
    exact ⟨hlt1, hlt2, hlt3, hlt4⟩
  · right; right
    dsimp [stripVert] at hp2
    rw [Finset.mem_filterMap] at hp2
    rcases hp2 with ⟨j', hj'_mem, heq⟩
    have hj'_rng := Finset.mem_Icc.mp hj'_mem
    rcases hD mn hmnD with ⟨hm1, hm2, _, hn2⟩
    have hm : mn.1 < dyadicSize r := by omega
    have hj : j' < dyadicSize r := by omega
    rw [dite_eq_left hm, dite_eq_left hj, Option.some.injEq] at heq
    subst heq
    have hj1 : 1 ≤ j' := le_trans (le_max_left _ _) hj'_rng.1
    have hlt1 : 0 < (multiresFin hrn ⟨mn.1, hm⟩).1 := by
      have h := multiresIndex_strictMono n r hm1
      rwa [multiresIndex_zero] at h
    have hlt2 : (multiresFin hrn ⟨mn.1, hm⟩).1 < dyadicSize n - 1 := by
      have hmmax : mn.1 < 2 ^ r := by
        have hds : dyadicSize r = 2 ^ r + 1 := rfl
        omega
      have h := multiresIndex_strictMono n r hmmax
      have hds : dyadicSize n = 2 ^ n + 1 := rfl
      rw [multiresIndex_last hrn] at h
      change multiresIndex n r mn.1 < dyadicSize n - 1
      omega
    have hlt3 : 0 < (multiresFin hrn ⟨j', hj⟩).1 := by
      have h := multiresIndex_strictMono n r hj1
      rwa [multiresIndex_zero] at h
    have hlt4 : (multiresFin hrn ⟨j', hj⟩).1 < dyadicSize n - 1 := by
      have hjmax : j' < 2 ^ r := by
        have hds : dyadicSize r = 2 ^ r + 1 := rfl
        omega
      have h := multiresIndex_strictMono n r hjmax
      have hds : dyadicSize n = 2 ^ n + 1 := rfl
      rw [multiresIndex_last hrn] at h
      change multiresIndex n r j' < dyadicSize n - 1
      omega
    exact ⟨hlt1, hlt2, hlt3, hlt4⟩

/-- Cardinality bound for `adaptingStrip`: at most `2 * (lstrp + 1)` coarse grid vertices are
added per intersected bin (`#(adaptingStrip hrn D lstrp) ≤ 2 + 2 * (lstrp + 1) * #D`). -/
theorem card_adaptingStrip_le {n r : ℕ} (hrn : r ≤ n) (D : Finset (ℕ × ℕ)) (lstrp : ℕ) :
    (adaptingStrip hrn D lstrp).card ≤ 2 + 2 * (lstrp + 1) * D.card := by
  classical
  let U : Finset (Fin (dyadicSize n) × Fin (dyadicSize n)) :=
    D.biUnion fun mn ↦ stripHoriz hrn lstrp mn ∪ stripVert hrn lstrp mn
  change (insert (gridOrigin (two_le_dyadicSize n) (two_le_dyadicSize n))
    (insert (gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n)) U)).card ≤ _
  have h1 := Finset.card_insert_le (gridOrigin (two_le_dyadicSize n) (two_le_dyadicSize n))
    (insert (gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n)) U)
  have h2 := Finset.card_insert_le (gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n)) U
  have hbi : U.card ≤ ∑ mn ∈ D, (stripHoriz hrn lstrp mn ∪ stripVert hrn lstrp mn).card :=
    Finset.card_biUnion_le
  have hsum : (∑ mn ∈ D, (stripHoriz hrn lstrp mn ∪ stripVert hrn lstrp mn).card) ≤
      ∑ _mn ∈ D, (2 * (lstrp + 1)) := by
    refine Finset.sum_le_sum fun mn _ ↦ (Finset.card_union_le _ _).trans ?_
    have hc1 : (stripHoriz hrn lstrp mn).card ≤ lstrp + 1 := by
      have hinj : (stripHoriz hrn lstrp mn).card ≤
          (Finset.Icc (max 1 (mn.1 - lstrp)) mn.1).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ p.1.1 / 2 ^ (n - r)) ?_ ?_
        · intro p hp
          dsimp [stripHoriz] at hp
          rw [Finset.mem_coe, Finset.mem_filterMap] at hp
          rcases hp with ⟨i', hi', hsome⟩
          by_cases hi : i' < dyadicSize r <;> by_cases hn : mn.2 < dyadicSize r <;>
            simp only [hi, hn, dite_true, dite_false] at hsome
          · rw [Option.some.injEq] at hsome
            subst hsome
            change multiresIndex n r i' / 2 ^ (n - r) ∈ Finset.Icc (max 1 (mn.1 - lstrp)) mn.1
            rwa [multiresIndex, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
          all_goals cases hsome
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp [stripHoriz] at hp₁ hp₂
          rw [Finset.mem_coe, Finset.mem_filterMap] at hp₁ hp₂
          rcases hp₁ with ⟨i₁, _, hs₁⟩
          rcases hp₂ with ⟨i₂, _, hs₂⟩
          by_cases h1a : i₁ < dyadicSize r <;> by_cases h1b : mn.2 < dyadicSize r <;>
            simp only [h1a, h1b, dite_true, dite_false] at hs₁
          · by_cases h2a : i₂ < dyadicSize r <;>
              simp only [h2a, h1b, dite_true, dite_false] at hs₂
            · rw [Option.some.injEq] at hs₁ hs₂
              subst hs₁ hs₂
              have hval : i₁ = i₂ := by
                simpa [multiresFin, multiresIndex,
                  Nat.mul_div_cancel _ (Nat.two_pow_pos _)] using heq
              subst hval
              rfl
            · cases hs₂
          all_goals cases hs₁
      rw [Nat.card_Icc] at hinj
      omega
    have hc2 : (stripVert hrn lstrp mn).card ≤ lstrp + 1 := by
      have hinj : (stripVert hrn lstrp mn).card ≤
          (Finset.Icc (max 1 (mn.2 - lstrp)) mn.2).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ p.2.1 / 2 ^ (n - r)) ?_ ?_
        · intro p hp
          dsimp [stripVert] at hp
          rw [Finset.mem_coe, Finset.mem_filterMap] at hp
          rcases hp with ⟨j', hj', hsome⟩
          by_cases hm : mn.1 < dyadicSize r <;> by_cases hj : j' < dyadicSize r <;>
            simp only [hm, hj, dite_true, dite_false] at hsome
          · rw [Option.some.injEq] at hsome
            subst hsome
            change multiresIndex n r j' / 2 ^ (n - r) ∈ Finset.Icc (max 1 (mn.2 - lstrp)) mn.2
            rwa [multiresIndex, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
          all_goals cases hsome
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp [stripVert] at hp₁ hp₂
          rw [Finset.mem_coe, Finset.mem_filterMap] at hp₁ hp₂
          rcases hp₁ with ⟨j₁, _, hs₁⟩
          rcases hp₂ with ⟨j₂, _, hs₂⟩
          by_cases h1a : mn.1 < dyadicSize r <;> by_cases h1b : j₁ < dyadicSize r <;>
            simp only [h1a, h1b, dite_true, dite_false] at hs₁
          · by_cases h2b : j₂ < dyadicSize r <;>
              simp only [h1a, h2b, dite_true, dite_false] at hs₂
            · rw [Option.some.injEq] at hs₁ hs₂
              subst hs₁ hs₂
              have hval : j₁ = j₂ := by
                simpa [multiresFin, multiresIndex,
                  Nat.mul_div_cancel _ (Nat.two_pow_pos _)] using heq
              subst hval
              rfl
            · cases hs₂
          all_goals cases hs₁
      rw [Nat.card_Icc] at hinj
      omega
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm D.card _] at hsum
  omega

/-- Combined linear-size bound on the adapting strip at resolution `r`:
`#(adaptingStrip hrn (intersectedBins hrn P₁ P₂ c) lstrp) ≤ 2 + 8 * (lstrp + 1) * 2^r`. -/
theorem card_adaptingStrip_intersectedBins_le {n r : ℕ} (hrn : r ≤ n) (hr : 1 ≤ r)
    (P₁ P₂ : UnitPartition (dyadicSize n)) {R : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))}
    (c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) R) (lstrp : ℕ) :
    (adaptingStrip hrn (intersectedBins hrn P₁ P₂ c) lstrp).card ≤ 2 + 8 * (lstrp + 1) * 2 ^ r := by
  refine (card_adaptingStrip_le hrn _ lstrp).trans ?_
  have hD := card_intersectedBins_linear_le hrn hr P₁ P₂ c
  have hmul : 2 * (lstrp + 1) * (intersectedBins hrn P₁ P₂ c).card ≤
      2 * (lstrp + 1) * (4 * 2 ^ r) :=
    Nat.mul_le_mul_left _ hD
  linarith

/-- Total geometric-series work bound for `adapt-DP`: summing `(2^r + 1)` over `r = 1 .. n`
gives `2^(n+1) + n - 2 = O(N)`, so summing `card_adaptingStrip_intersectedBins_le` over all `n`
resolutions gives `O((lstrp + 1) * 2^n) = O(N)` total strip vertices! -/
theorem sum_dyadicSize_range (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 n, dyadicSize r) + 2 = 2 ^ (n + 1) + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_assoc, add_comm (dyadicSize (k + 1)) 2,
      ← add_assoc, ih]
    unfold dyadicSize
    ring_nf

/-- Iterative state of Algorithm `adapt-DP` at resolution `r`: stores the current valid vertex
subset `R` and the optimal DP chain `c` on `R`. -/
structure AdaptDPState (n : ℕ) where
  /-- Current valid vertex set `R ⊆ Fin (2^n + 1) × Fin (2^n + 1)`. -/
  gridSet : Finset (Fin (dyadicSize n) × Fin (dyadicSize n))
  /-- Validity proof for `gridSet`. -/
  valid : IsValidGridSet (two_le_dyadicSize n) (two_le_dyadicSize n) gridSet
  /-- Current optimal chain in `GridChain _ _ gridSet`. -/
  chain : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) gridSet

/-- Single resolution step `r` of Algorithm `adapt-DP`: extracts `D = intersectedBins`, builds
`R' = adaptingStrip hrn D lstrp`, and computes `dpBacktrackChain` on `(R', ω)`. -/
noncomputable def adaptDPStep {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp r : ℕ) (hrn : r ≤ n) (hr : 1 ≤ r)
    (st : AdaptDPState n) : AdaptDPState n :=
  let D := intersectedBins hrn P₁ P₂ st.chain
  let R' := adaptingStrip hrn D lstrp
  have hvalid : IsValidGridSet (two_le_dyadicSize n) (two_le_dyadicSize n) R' :=
    isValidGridSet_adaptingStrip hrn hr (fun mn hmn ↦ by
      have h := (mem_intersectedBins hrn P₁ P₂ st.chain mn).mp hmn
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) lstrp
  { gridSet := R'
    valid := hvalid
    chain := dpBacktrackChain P₁ P₂ R' ω q₁ q₂Interp hvalid }

/-- Recursive loop for Algorithm `adapt-DP` from `r = 1` up to `r = n` starting from the initial
diagonal chain on `{(0, 0), (2^n, 2^n)}`. -/
noncomputable def adaptDPLoop {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) : (r : ℕ) → r ≤ n → AdaptDPState n
  | 0, _ =>
    let R0 : Finset (Fin (dyadicSize n) × Fin (dyadicSize n)) :=
      {gridOrigin (two_le_dyadicSize n) (two_le_dyadicSize n),
       gridTerminal (two_le_dyadicSize n) (two_le_dyadicSize n)}
    have hvalid0 : IsValidGridSet (two_le_dyadicSize n) (two_le_dyadicSize n) R0 :=
      ⟨Finset.mem_insert_self _ _,
       Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
       fun p hp ↦ by
         simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hp
         rcases hp with rfl | rfl
         · left; rfl
         · right; left; rfl⟩
    { gridSet := R0
      valid := hvalid0
      chain := diagonalGridChain (two_le_dyadicSize n) (two_le_dyadicSize n)
        hvalid0.isEndpointGridSet }
  | r + 1, hrn =>
    adaptDPStep P₁ P₂ q₁ q₂Interp ω lstrp (r + 1) hrn (Nat.succ_pos r)
      (adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp r (Nat.le_of_succ_le hrn))

/-- Full Algorithm `adapt-DP`: runs `adaptDPLoop` up to `r = n` and evaluates Procedure
`opt-diffeom` on the final adapting strip `R_n`. -/
noncomputable def adaptDP {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) (m : Fin (dyadicSize n)) : ℝ :=
  let st := adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl
  optDiffeom P₁ P₂ st.gridSet ω q₁ q₂Interp m

/-- Energy optimality on the final adapting strip: when `1 ≤ n`, the chain produced by
`adaptDPLoop ... n le_rfl` minimizes `adjPathEnergy` over all `ω`-admissible chains supported in
the final strip `(adaptDPLoop ...).gridSet`. -/
theorem adaptDPLoop_optimal_on_finalStrip {d n : ℕ} (hn : 1 ≤ n)
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    let st := adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl
    ∀ {c : GridChain (two_le_dyadicSize n) (two_le_dyadicSize n) st.gridSet},
      IsOmegaAdmissibleChain ω c →
      adjPathEnergy P₁ P₂ q₁ q₂Interp st.chain ≤ adjPathEnergy P₁ P₂ q₁ q₂Interp c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  intro st c hc
  exact adjPathEnergy_dpBacktrackChain_le P₁ P₂ _ ω q₁ q₂Interp st.valid hc

/-- Initial boundary value `adaptDP ... 0 = 0`. -/
@[simp, grind =]
theorem adaptDP_zero {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    adaptDP P₁ P₂ q₁ q₂Interp ω lstrp ⟨0, by
      have := two_le_dyadicSize n; omega⟩ = 0 := by
  dsimp [adaptDP]
  exact optDiffeom_zero P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl).valid

/-- Terminal boundary value `adaptDP ... ⟨2^n, _⟩ = 1`. -/
@[simp, grind =]
theorem adaptDP_last {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    adaptDP P₁ P₂ q₁ q₂Interp ω lstrp ⟨dyadicSize n - 1, by
      have := two_le_dyadicSize n; omega⟩ = 1 := by
  dsimp [adaptDP]
  exact optDiffeom_last P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl).valid

/-- Strict monotonicity of the discretized diffeomorphism produced by Algorithm `adapt-DP`. -/
theorem adaptDP_strictMono {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    StrictMono (adaptDP P₁ P₂ q₁ q₂Interp ω lstrp) :=
  optDiffeom_strictMono P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl).valid

/-- Range containment `adaptDP ... m ∈ [0, 1]`. -/
theorem adaptDP_mem_Icc {d n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n))
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) (m : Fin (dyadicSize n)) :
    adaptDP P₁ P₂ q₁ q₂Interp ω lstrp m ∈ Icc (0 : ℝ) 1 :=
  optDiffeom_mem_Icc P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoop P₁ P₂ q₁ q₂Interp ω lstrp n le_rfl).valid m

end Papers.arxiv_2409_19380
