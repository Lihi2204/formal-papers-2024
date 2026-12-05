module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.HalfSpaceDecomposition
public import Papers.arxiv_2412_07439.TentEnergy

/-!
# Fractional Hardy Inequality on the Heisenberg Half-Space $\mathbb{H}^n_+$

Constructs the refined uniform-$t$ dyadic partition (`partSliceCell`, `lemma_2_1_partition`)
covering every slice $\mathcal{A}_j$ ($j \ge 0$) up to measure zero, proves the truncated-prism
Hardy inequality (`lemma_2_2`), and establishes the horizontal-singular fractional Hardy inequality
on $\mathbb{H}^n_+$ (`fractional_hardy_halfSpaceX`) with its corollaries and non-vacuity witness.

## Main declarations

- `Papers.arxiv_2412_07439.partCount`, `Papers.arxiv_2412_07439.RefinedCellIdx`,
  `Papers.arxiv_2412_07439.partVertInterval`, `Papers.arxiv_2412_07439.partSliceCell`,
  `Papers.arxiv_2412_07439.volume_xSlice_diff_iUnion_partSliceCell`,
  `Papers.arxiv_2412_07439.lemma_2_1_partition`
- `Papers.arxiv_2412_07439.lemma_2_2_ambient`, `Papers.arxiv_2412_07439.lemma_2_2`,
  `Papers.arxiv_2412_07439.lintegral_halfSpaceHardy_eq_ediv`,
  `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX`,
  `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_boundaryDist`,
  `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_ambient`,
  `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_integral`,
  `Papers.arxiv_2412_07439.exists_intended_witness_halfSpaceX`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (`\label{thm 1.1}`, lines 236–244) & Section 2 (lines 549–551):
    `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX`,
    `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_boundaryDist`,
    `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_ambient`,
    `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_integral`.
  - Section 2 (`\label{lemma 2.1}`, `\label{eq 2.3}`–`\label{eq 2.5}`, lines
    473–547):
    `Papers.arxiv_2412_07439.lemma_2_1_partition`, `Papers.arxiv_2412_07439.lemma_2_2`.

## Formalization Notes

- Resolves the Section 2 $j = 0$ empty-class range and vertical boundary-clipping discrepancy
  documented in `HalfSpaceDecomposition.lean` and `README.md` (`## Formalization Notes`) via the
  uniform-$t$ refined partition `partSliceCell`, establishing `lemma_2_2` and
  `fractional_hardy_halfSpaceX` unconditionally.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439
open HeisenbergGroupN

/-! ### 1. Refined Uniform-$t$ Partition of All Dyadic Slices ($j \ge 0$) -/

section RefinedPartition
variable {n : ℕ}

/-- Number of equal open vertical subintervals $\lfloor 2^{2j + 1} / k \rfloor$ partitioning
$(-\rho^2/2, \rho^2/2)$ above class-$k$ refined sub-cubes at level $j \ge 0$. -/
def partCount (j k : ℕ) : ℕ := 2 ^ (2 * j + 1) / k

private theorem two_le_partCount {j k : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 2 ^ j) :
    2 ≤ partCount j k := (Nat.le_div_iff_mul_le (by omega)).mpr <|
  (Nat.mul_le_mul_left 2 hk_hi).trans
    ((pow_succ' 2 j).symm.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem partCount_mul_bounds {j k : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 2 ^ j) :
    2 ^ (2 * j) ≤ partCount j k * k ∧ partCount j k * k ≤ 2 ^ (2 * j + 1) := by
  unfold partCount; refine ⟨?_, Nat.div_mul_le_self _ _⟩
  have h1 := Nat.lt_div_mul_add (a := 2 ^ (2 * j + 1)) (b := k) (by omega)
  have hk2j : k ≤ 2 ^ (2 * j) := hk_hi.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := pow_succ' 2 (2 * j); omega

/-- Index subtype of valid refined cell indices `(c, r)` at dyadic level `j : ℕ` ($j \ge 0$). -/
abbrev RefinedCellIdx (n j : ℕ) : Type :=
  {q : HorizCubeIdx n × ℕ // cubeClass q.1 ≤ 2 ^ j ∧ q.2 < partCount j (cubeClass q.1)}

/-- The `r`-th open vertical subinterval in the uniform `partCount j k`-partition of
$(-\rho^2/2, \rho^2/2)$. -/
noncomputable def partVertInterval (ρ : ℝ) (j k r : ℕ) : Set ℝ :=
  let Δ := ρ ^ 2 / (partCount j k : ℝ)
  Set.Ioo (-(ρ ^ 2 / 2) + (r : ℝ) * Δ) (-(ρ ^ 2 / 2) + ((r : ℝ) + 1) * Δ)

/-- Slice-restricted refined cell at base level `j : ℕ` and $x_1$-height level `j' : ℕ`. -/
noncomputable def partSliceCell [NeZero n] (ρ : ℝ) (j j' : ℕ) (idx : RefinedCellIdx n j) :
    Set (HeisenbergGroupN n) :=
  {ξ ∈ xSlice ρ j' | ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube (ρ / 2 ^ (j + 1)) idx.1.1 ∧
    ξ.τ ∈ partVertInterval ρ j (cubeClass idx.1.1) idx.1.2}

private theorem partSliceCell_eq_box [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) (j j' : ℕ)
    (idx : RefinedCellIdx n j) :
    partSliceCell ρ j j' idx =
      {ξ : HeisenbergGroupN n | ξ.x 0 ∈ Set.Ico (ρ / 2 ^ (j' + 1)) (ρ / 2 ^ j') ∧
        ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube (ρ / 2 ^ (j + 1)) idx.1.1 ∧
        ξ.τ ∈ partVertInterval ρ j (cubeClass idx.1.1) idx.1.2} := by
  let c := idx.1.1; let k := cubeClass c; let r := idx.1.2
  let δ := ρ / 2 ^ (j + 1); let Δ := ρ ^ 2 / (partCount j k : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hsub : dyadicSubCube δ c ⊆ baseCube n ρ := dyadicSubCube_subset_baseCube hδ_pos
    (by dsimp only [δ]; rw [pow_succ, Nat.cast_pow, Nat.cast_ofNat]; field_simp) idx.2.1
  have hN_ge : 2 ≤ partCount j k := two_le_partCount (one_le_cubeClass c) idx.2.1
  have hN_pos : (0 : ℝ) < partCount j k := by exact_mod_cast (by omega : 0 < partCount j k)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  ext ξ; simp only [partSliceCell, mem_xSlice_iff hρ, Set.mem_ofPred_eq, Set.mem_Ico,
    partVertInterval, baseBox_def, baseProj_def]
  refine ⟨fun ⟨⟨_, hx_lo, hx_hi⟩, hw, hτ⟩ ↦ ⟨⟨hx_lo, hx_hi⟩, hw, hτ⟩,
    fun ⟨⟨hx_lo, hx_hi⟩, hw, hτ⟩ ↦ ⟨⟨⟨hsub hw, abs_lt.mpr ⟨?_, ?_⟩⟩, hx_lo, hx_hi⟩, hw, hτ⟩⟩
  · have hr0 := mul_nonneg (Nat.cast_nonneg r) hΔ_pos.le; dsimp [r, Δ, k, c] at hr0; linarith [hτ.1]
  · have hr1 : (r : ℝ) + 1 ≤ partCount j k := by exact_mod_cast Nat.succ_le_of_lt idx.2.2
    have hrΔ := (by dsimp only [Δ]; gcongr : ((r : ℝ) + 1) * Δ ≤ (partCount j k : ℝ) * Δ).trans_eq
      (mul_div_cancel₀ _ hN_pos.ne'); dsimp only [r, Δ, k, c] at hrΔ; linarith [hτ.2]

/-- Every refined cell `partSliceCell ρ j j' idx` is Borel measurable. -/
theorem measurableSet_partSliceCell [NeZero n] (ρ : ℝ) (j j' : ℕ) (idx : RefinedCellIdx n j) :
    MeasurableSet (partSliceCell ρ j j' idx) := by
  let c := idx.1.1; let δ := ρ / 2 ^ (j + 1)
  have h1 : MeasurableSet {ξ : HeisenbergGroupN n | ∀ i : {i : Fin n // i.1 ≠ 0},
      ξ.x i.1 ∈ Set.Ioo ((c.1 i : ℝ) * δ) (((c.1 i : ℝ) + 1) * δ)} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i.1).comp continuous_x).measurable)
  have h2 : MeasurableSet {ξ : HeisenbergGroupN n | ∀ j₀ : Fin n,
      ξ.y j₀ ∈ Set.Ioo ((c.2 j₀ : ℝ) * δ) (((c.2 j₀ : ℝ) + 1) * δ)} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j₀ ↦ measurableSet_Ioo.preimage
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j₀).comp continuous_y).measurable)
  have h3 : MeasurableSet {ξ : HeisenbergGroupN n |
      ξ.τ ∈ partVertInterval ρ j (cubeClass idx.1.1) idx.1.2} :=
    measurableSet_Ioo.preimage continuous_τ.measurable
  convert (measurableSet_xSlice ρ j').inter ((h1.inter h2).inter h3) using 1
  ext ξ; simp [partSliceCell, dyadicSubCube_def, baseProj_def, c, δ, and_assoc]; tauto

/-- At fixed base level `j` and height `j'`, the cells `partSliceCell ρ j j' idx` are disjoint. -/
theorem pairwise_disjoint_partSliceCell [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) (j j' : ℕ) :
    Pairwise (Disjoint on partSliceCell (n := n) ρ j j') := fun idx₁ idx₂ hne ↦
  Set.disjoint_left.mpr fun ξ h₁ h₂ ↦ by
    let δ : ℝ := ρ / 2 ^ (j + 1); have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hint : ∀ {a b : ℤ} {s u : ℝ}, 0 < s → u ∈ Set.Ioo ((a : ℝ) * s) (((a : ℝ) + 1) * s) →
        u ∈ Set.Ioo ((b : ℝ) * s) (((b : ℝ) + 1) * s) → a = b := fun {a b s u} hs hu₁ hu₂ ↦ by
      have ha : a - b < 1 := by
        exact_mod_cast ((mul_lt_iff_lt_one_left hs).mp (by linarith [hu₁.1, hu₂.2]) :
          (a : ℝ) - b < 1)
      have hb : b - a < 1 := by
        exact_mod_cast ((mul_lt_iff_lt_one_left hs).mp (by linarith [hu₂.1, hu₁.2]) :
          (b : ℝ) - a < 1)
      omega
    have hw₁ := mem_dyadicSubCube_iff.mp h₁.2.1; have hw₂ := mem_dyadicSubCube_iff.mp h₂.2.1
    have hc_eq : idx₁.1.1 = idx₂.1.1 := Prod.ext (funext fun i ↦ hint hδ_pos (hw₁.1 i) (hw₂.1 i))
      (funext fun r ↦ hint hδ_pos (hw₁.2 r) (hw₂.2 r))
    let k := cubeClass idx₁.1.1
    have hN_ge : 2 ≤ partCount j k := two_le_partCount (one_le_cubeClass idx₁.1.1) idx₁.2.1
    let Δ : ℝ := ρ ^ 2 / (partCount j k : ℝ)
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; have : (0 : ℝ) < partCount j k := by exact_mod_cast (by omega : 0 < _)
      positivity
    have hτ₁ : ξ.τ ∈ Set.Ioo (-(ρ ^ 2 / 2) + ((idx₁.1.2 : ℤ) : ℝ) * Δ)
        (-(ρ ^ 2 / 2) + (((idx₁.1.2 : ℤ) : ℝ) + 1) * Δ) := by
      simpa only [partVertInterval, Int.cast_natCast, k, Δ] using h₁.2.2
    have hτ₂ : ξ.τ ∈ Set.Ioo (-(ρ ^ 2 / 2) + ((idx₂.1.2 : ℤ) : ℝ) * Δ)
        (-(ρ ^ 2 / 2) + (((idx₂.1.2 : ℤ) : ℝ) + 1) * Δ) := by
      simpa only [partVertInterval, Int.cast_natCast, k, Δ, ← hc_eq] using h₂.2.2
    have hr_eq : (idx₁.1.2 : ℤ) = idx₂.1.2 := hint (u := ξ.τ + ρ ^ 2 / 2) hΔ_pos
      ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩ ⟨by linarith [hτ₂.1], by linarith [hτ₂.2]⟩
    exact hne (Subtype.ext (Prod.ext hc_eq (Int.ofNat.inj hr_eq)))

/-- For all `j, j' : ℕ` ($j \ge 0$) and `0 < ρ`, `partSliceCell ρ j j'` covers `xSlice ρ j'` up to
measure zero. -/
theorem volume_xSlice_diff_iUnion_partSliceCell [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) (j j' : ℕ) :
    volume (xSlice (n := n) ρ j' \ ⋃ idx : RefinedCellIdx n j, partSliceCell ρ j j' idx) = 0 := by
  let δ : ℝ := ρ / 2 ^ (j + 1); have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let NullSet : Set (HeisenbergGroupN n) := (⋃ (i : Fin n) (a : ℤ), {ξ | ξ.x i = (a : ℝ) * δ}) ∪
    (⋃ (r : Fin n) (a : ℤ), {ξ | ξ.y r = (a : ℝ) * δ}) ∪
    (⋃ (k : ℕ) (m : ℤ), {ξ | ξ.τ = -(ρ ^ 2 / 2) + (m : ℝ) * (ρ ^ 2 / (partCount j k : ℝ))})
  have hNull : volume NullSet = 0 := measure_union_null (measure_union_null
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun a ↦ volume_x_coord_eq_zero i _)
    (measure_iUnion_null fun r ↦ measure_iUnion_null fun a ↦ volume_y_coord_eq_zero r _))
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ volume_τ_eq_zero _)
  refine measure_mono_null (fun ξ ⟨hξ_slice, hnot_union⟩ ↦ ?_) hNull; by_contra hnot_null
  have hfloor {u : ℝ} (hu : |u| < ρ / 2) (hnu : ∀ a : ℤ, u ≠ (a : ℝ) * δ) :
      u ∈ Set.Ioo ((⌊u / δ⌋ : ℝ) * δ) (((⌊u / δ⌋ : ℝ) + 1) * δ) ∧
        -((2 ^ j : ℕ) : ℤ) ≤ ⌊u / δ⌋ ∧ ⌊u / δ⌋ < ((2 ^ j : ℕ) : ℤ) := by
    have hMδ : ((2 ^ j : ℕ) : ℝ) * δ = ρ / 2 := by
      dsimp only [δ]; rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]; field_simp
    have hle := (le_div_iff₀ hδ_pos).mp (Int.floor_le (u / δ))
    have hlt := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (u / δ)); have habs := abs_lt.mp hu
    have hlo : -((2 ^ j : ℕ) : ℤ) < ⌊u / δ⌋ + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hMδ, habs.1, hlt] :
        (-((2 ^ j : ℕ) : ℝ)) * δ < ((⌊u / δ⌋ : ℝ) + 1) * δ) hδ_pos.le
    have hhi : ⌊u / δ⌋ < ((2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [hMδ, habs.2, hle] :
        (⌊u / δ⌋ : ℝ) * δ < ((2 ^ j : ℕ) : ℝ) * δ) hδ_pos.le
    exact ⟨⟨lt_of_le_of_ne hle (hnu _).symm, hlt⟩, by omega, hhi⟩
  have hbox := ((mem_xSlice_iff hρ).mp hξ_slice).1
  simp only [baseBox_def, baseCube_def, baseProj_def, Set.mem_ofPred_eq] at hbox
  let c : HorizCubeIdx n := (fun i ↦ ⌊ξ.x i.1 / δ⌋, fun r ↦ ⌊ξ.y r / δ⌋)
  have hcx := fun i : {i : Fin n // i.1 ≠ 0} ↦ hfloor (hbox.1.1 i) fun a h ↦
    hnot_null (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨i.1, a, h⟩)))
  have hcy := fun r : Fin n ↦ hfloor (hbox.1.2 r) fun a h ↦
    hnot_null (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨r, a, h⟩)))
  have hc_le : cubeClass c ≤ 2 ^ j := cubeClass_le_iff.mpr ⟨fun i ↦ (hcx i).2, fun r ↦ (hcy r).2⟩
  let k := cubeClass c
  have hN_ge : 2 ≤ partCount j k := two_le_partCount (one_le_cubeClass c) hc_le
  have hN_pos : (0 : ℝ) < partCount j k := by exact_mod_cast (by omega : 0 < partCount j k)
  let Δ : ℝ := ρ ^ 2 / (partCount j k : ℝ); have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hτ_abs := abs_lt.mp hbox.2
  have hq_nn : 0 ≤ (ξ.τ + ρ ^ 2 / 2) / Δ := (div_pos (by linarith [hτ_abs.1]) hΔ_pos).le
  let r₀ : ℕ := ⌊(ξ.τ + ρ ^ 2 / 2) / Δ⌋₊
  have hr₀_lt : r₀ < partCount j (cubeClass c) := (Nat.floor_lt hq_nn).mpr
    ((div_lt_iff₀ hΔ_pos).mpr (by
      dsimp [k] at *; linarith [hτ_abs.2, mul_div_cancel₀ (ρ ^ 2) hN_pos.ne']))
  have hτ_le : -(ρ ^ 2 / 2) + (r₀ : ℝ) * Δ ≤ ξ.τ := by
    linarith [(le_div_iff₀ hΔ_pos).mp (Nat.floor_le hq_nn)]
  have hτ_lt : ξ.τ < -(ρ ^ 2 / 2) + ((r₀ : ℝ) + 1) * Δ := by
    linarith [(div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one ((ξ.τ + ρ ^ 2 / 2) / Δ))]
  have hτ_ne : ξ.τ ≠ -(ρ ^ 2 / 2) + (r₀ : ℝ) * Δ := fun h ↦
    hnot_null (Or.inr (Set.mem_iUnion₂.mpr ⟨k, r₀, by simpa [Δ] using h⟩))
  refine hnot_union (Set.mem_iUnion.mpr ⟨⟨(c, r₀), hc_le, hr₀_lt⟩, hξ_slice,
    mem_dyadicSubCube_iff.mpr ⟨?_, ?_⟩, lt_of_le_of_ne hτ_le hτ_ne.symm, hτ_lt⟩)
  · intro i; simpa [baseProj_def, c, δ] using (hcx i).1
  · intro r; simpa [baseProj_def, c, δ] using (hcy r).1

/-- Companion-slice properties of `partSliceCell` at every dyadic level `j : ℕ` ($j \ge 0$):
volume ratio `2 ^ m`, neighborhood inclusion, volume lower bound, and horizontal-norm ratio
bound. -/
theorem lemma_2_1_partition [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) (j m : ℕ) (idx : RefinedCellIdx n j) :
    let E₁ := partSliceCell ρ j j idx; let E₂ := partSliceCell ρ j (j + m) idx
    E₁.Nonempty ∧ volume E₁ ≠ ⊤ ∧ 0 < volume E₂ ∧ volume E₁ = (2 : ℝ≥0∞) ^ m * volume E₂ ∧
      (volume E₁).toReal / (volume E₂).toReal = (2 : ℝ) ^ m ∧
      (∀ ξ ∈ E₁, E₂ ⊆ halfSpaceNghd (halfSpaceR1 n) (halfSpaceR2 n) ξ ∩ truncHalfSpace ρ ∧
        ENNReal.ofReal (halfSpaceSPart n m * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖) ≤
          volume E₂) ∧
      0 < sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁) ∧
      sSup ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂) / sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁) ≤
        4 * Real.sqrt (2 * n) := by
  let c := idx.1.1; let k := cubeClass c
  let δ := ρ / 2 ^ (j + 1); let N := partCount j k; let Δ := ρ ^ 2 / (N : ℝ)
  have hk_ge : 1 ≤ k := one_le_cubeClass c; have hN_ge : 2 ≤ N := two_le_partCount hk_ge idx.2.1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  obtain ⟨hNk_lo, hNk_hi⟩ := partCount_mul_bounds hk_ge idx.2.1
  have hΔ_hi : Δ ≤ (k : ℝ) * ρ ^ 2 / 2 ^ (2 * j) := by
    dsimp only [Δ, N]; rw [div_le_div_iff₀ hN_pos (by positivity)]
    have h1 : ((2 ^ (2 * j) : ℕ) : ℝ) ≤ (partCount j k * k : ℕ) := Nat.cast_le.mpr hNk_lo
    push_cast at h1; nlinarith [sq_pos_of_pos hρ]
  have hΔ_lo : (k : ℝ) * ρ ^ 2 / 2 ^ (2 * j + 1) ≤ Δ := by
    dsimp only [Δ, N]; rw [div_le_div_iff₀ (by positivity) hN_pos]
    have h1 : ((partCount j k * k : ℕ) : ℝ) ≤ (2 ^ (2 * j + 1) : ℕ) := Nat.cast_le.mpr hNk_hi
    push_cast at h1; nlinarith [sq_pos_of_pos hρ]
  have hvol (j' : ℕ) : volume (partSliceCell ρ j j' idx) =
      ENNReal.ofReal ((ρ / 2 ^ (j' + 1)) * δ ^ (2 * n - 1) * Δ) := by
    rw [partSliceCell_eq_box hρ j j' idx]; dsimp only [partVertInterval]
    rw [volume_slice_dyadicSubCube_box _ _ (div_le_div_of_nonneg_left hρ.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) hδ_pos.le c]; congr 1; dsimp [Δ, N, k, c]
    rw [show ρ / 2 ^ j' - ρ / 2 ^ (j' + 1) = ρ / 2 ^ (j' + 1) by rw [pow_succ]; ring]; ring
  have hvol1_pos : 0 < volume (partSliceCell ρ j j idx) :=
    (hvol j).symm ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hvol2_pos : 0 < volume (partSliceCell ρ j (j + m) idx) :=
    (hvol (j + m)).symm ▸ ENNReal.ofReal_pos.mpr (by positivity)
  have hvol_enn : volume (partSliceCell ρ j j idx) =
      (2 : ℝ≥0∞) ^ m * volume (partSliceCell ρ j (j + m) idx) := by
    rw [hvol j, hvol (j + m), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [show j + m + 1 = (j + 1) + m by omega, pow_add]; field_simp; ring
  have hvol_real : (volume (partSliceCell ρ j j idx)).toReal /
      (volume (partSliceCell ρ j (j + m) idx)).toReal = (2 : ℝ) ^ m := by
    rw [hvol_enn, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      mul_div_cancel_right₀ _
        (ENNReal.toReal_pos hvol2_pos.ne' ((hvol (j + m)) ▸ ENNReal.ofReal_ne_top)).ne']
  have hδ_le_j : δ ≤ ρ / 2 ^ j := div_le_div_of_nonneg_left hρ.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  let z_lo : ℝ := if k = 1 then δ else ((k : ℝ) - 1) * δ
  have hz_lo_pos : 0 < z_lo := by
    dsimp only [z_lo]; split_ifs with hk1; · exact hδ_pos
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ k)
    exact mul_pos (by linarith) hδ_pos
  have hE₁_ne := nonempty_of_measure_ne_zero hvol1_pos.ne'
  have hE₂_ne := nonempty_of_measure_ne_zero hvol2_pos.ne'
  have hinf_ge : z_lo ≤ sInf ((fun ξ ↦ ‖horizProj ξ‖) '' partSliceCell ρ j j idx) :=
    le_csInf (hE₁_ne.image _) (by
      rintro _ ⟨ξ, hξ, rfl⟩; have hξ_b := (partSliceCell_eq_box hρ j j idx).subset hξ
      simpa [z_lo, k, δ] using norm_horizProj_ge_of_dyadicSubCube hδ_pos c hξ_b.1.1 hξ_b.2.1)
  have hsup_le : sSup ((fun ξ' ↦ ‖horizProj ξ'‖) '' partSliceCell ρ j (j + m) idx) ≤
      4 * Real.sqrt (2 * n) * z_lo := csSup_le (hE₂_ne.image _) (by
    rintro _ ⟨ξ', hξ', rfl⟩; have hξ'_b := (partSliceCell_eq_box hρ j (j + m) idx).subset hξ'
    have hx'_pos : 0 < ξ'.x 0 := (by positivity : 0 < ρ / 2 ^ (j + m + 1)).trans_le hξ'_b.1.1
    refine (norm_horizProj_le_of_dyadicSubCube hρ hδ_pos hδ_le_j c hx'_pos.le
      (hξ'_b.1.2.le.trans (div_le_div_of_nonneg_left hρ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j m)))) hξ'_b.2.1).trans ?_
    dsimp [z_lo, k]; rw [mul_div_assoc, show ρ / 2 ^ j = 2 * δ by dsimp [δ]; rw [pow_succ]; ring]
    split_ifs with hk1
    · rw [hk1, Nat.cast_one]; nlinarith [Real.sqrt_nonneg (2 * n), hδ_pos]
    · have : (2 : ℝ) ≤ cubeClass c := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ cubeClass c)
      have : (cubeClass c : ℝ) * (2 * δ) ≤ 4 * (((cubeClass c : ℝ) - 1) * δ) := by nlinarith
      nlinarith [Real.sqrt_nonneg (2 * n)])
  have hinf_pos := hz_lo_pos.trans_le hinf_ge
  refine ⟨hE₁_ne, (hvol j) ▸ ENNReal.ofReal_ne_top, hvol2_pos, hvol_enn, hvol_real,
    fun ξ hξ ↦ ⟨fun ξ' hξ' ↦ ?_, ?_⟩, hinf_pos, ?_⟩
  · have hξ_b := (partSliceCell_eq_box hρ j j idx).subset hξ
    have hξ'_b := (partSliceCell_eq_box hρ j (j + m) idx).subset hξ'
    exact ⟨mem_halfSpaceNghd_of_same_cell hρ hδ_pos hδ_le_j le_rfl c rfl
      (by dsimp [partVertInterval] at *; linarith [hΔ_hi]) hξ_b.1.1
      ((by positivity : 0 < ρ / 2 ^ (j + m + 1)).trans_le hξ'_b.1.1) hξ'_b.1.2 hξ_b.1.2
      hξ_b.2.1 hξ'_b.2.1 hξ_b.2.2 hξ'_b.2.2, xSlice_subset_truncHalfSpace hρ.le (j + m) hξ'.1⟩
  · have hξ_b := (partSliceCell_eq_box hρ j j idx).subset hξ
    have hx_pos : 0 < ξ.x 0 := (by positivity : 0 < ρ / 2 ^ (j + 1)).trans_le hξ_b.1.1
    let s₀ : ℝ := ρ / 2 ^ j
    have hz_hi : ‖horizProj ξ‖ ≤ Real.sqrt (2 * n) * ((k : ℝ) * s₀) := by
      simpa [k, s₀, mul_div_assoc] using norm_horizProj_le_of_dyadicSubCube hρ hδ_pos hδ_le_j c
        hx_pos.le hξ_b.1.2.le hξ_b.2.1
    have hx_pow := pow_le_pow_left₀ hx_pos.le hξ_b.1.2.le (2 * n + 1)
    have hSP_pos : 0 < halfSpaceSPart n m := halfSpaceSPart_pos m; have hn0 : 0 < n := NeZero.pos n
    have h1 : δ ^ (2 * n - 1) = s₀ ^ (2 * n - 1) / 2 ^ (2 * n - 1) := by
      rw [show δ = s₀ / 2 by dsimp only [δ, s₀]; rw [pow_succ]; ring, div_pow]
    have h2 : (2 : ℝ) ^ (2 * n) = 2 ^ (2 * n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hvol (j + m)]; refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul (mul_le_mul_of_nonneg_left hx_pow hSP_pos.le) hz_hi (norm_nonneg _)
        (by positivity)).trans ?_)
    have halg : halfSpaceSPart n m * s₀ ^ (2 * n + 1) * (Real.sqrt (2 * n) * ((k : ℝ) * s₀)) =
        (ρ / 2 ^ (j + m + 1)) * δ ^ (2 * n - 1) * ((k : ℝ) * ρ ^ 2 / 2 ^ (2 * j + 1)) := by
      rw [halfSpaceSPart_def, show halfSpaceS n m / 2 ^ (2 * n) * s₀ ^ (2 * n + 1) *
        (Real.sqrt (2 * n) * ((k : ℝ) * s₀)) = (halfSpaceS n m * s₀ ^ (2 * n + 1) *
          (Real.sqrt (2 * n) * ((k : ℝ) * s₀))) / 2 ^ (2 * n) by ring,
        halfSpaceS_volume_identity ρ j k m, h1, h2, pow_succ (2 : ℝ) (2 * j)]; ring
    rw [halg]; gcongr
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact ((div_le_div_of_nonneg_right hsup_le hinf_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hz_lo_pos hinf_ge)).trans_eq
      (mul_div_cancel_right₀ _ hz_lo_pos.ne')

end RefinedPartition

/-! ### 2. Slice Shifting Inequalities and Truncated-Prism Hardy Inequality -/

section SliceShiftingAndLemma22
variable {n : ℕ}

private noncomputable abbrev halfSpaceShiftFactor (n : ℕ) (p s α : ℝ) (m : ℕ) : ℝ :=
  2 ^ (p + 1 + s * p) * (4 * Real.sqrt (2 * n)) ^ α * 2 ^ ((1 - s * p) * (m : ℝ))
private noncomputable abbrev hsWeight [NeZero n] (p s α : ℝ) (u : HeisenbergGroupN n → ℝ)
    (ξ : HeisenbergGroupN n) : ℝ≥0∞ :=
  ENNReal.ofReal (|u ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))
private noncomputable abbrev hsBad [NeZero n] (ρ p : ℝ) (m : ℕ) (u : HeisenbergGroupN n → ℝ) :
    Set (HeisenbergGroupN n) :=
  halfSpaceBadSet (truncHalfSpace ρ) p (halfSpaceR1 n) (halfSpaceR2 n) (halfSpaceSPart n m) u

private theorem lintegral_partSliceCell_badSet_le [NeZero n] {ρ p s α : ℝ} (hρ : 0 < ρ)
    (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α) {u : HeisenbergGroupN n → ℝ} (hu_meas : Measurable u)
    (hu_bdd : BddAbove ((fun ξ ↦ |u ξ|) '' truncHalfSpace ρ)) (j m : ℕ) (idx : RefinedCellIdx n j) :
    ∫⁻ ξ in partSliceCell ρ j j idx ∩ hsBad ρ p m u, hsWeight p s α u ξ ≤
      ENNReal.ofReal (halfSpaceShiftFactor n p s α m) *
        ∫⁻ ξ' in partSliceCell ρ j (j + m) idx, hsWeight p s α u ξ' := by
  let E₁ := partSliceCell ρ j j idx; let E₂ := partSliceCell ρ j (j + m) idx
  let w : HeisenbergGroupN n → ℝ := fun ξ ↦ (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α
  obtain ⟨hE₁_ne, hvol1_ne_top, hvol2_pos, _, hvol_ratio, hE₂_prop, hz_inf_pos, hz_ratio⟩ :=
    lemma_2_1_partition hρ j m idx
  have hsp : 0 < s * p := mul_pos hs hp
  have hE₁_sub_D : E₁ ⊆ truncHalfSpace ρ := fun _ h ↦ xSlice_subset_truncHalfSpace hρ.le j h.1
  let z_inf := sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁)
  let z_sup := sSup ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂)
  have hz_bdd_below : BddBelow ((fun ξ ↦ ‖horizProj ξ‖) '' E₁) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hz_bdd_above : BddAbove ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂) := by
    have ⟨ξ₀, hξ₀⟩ := hE₁_ne; refine ⟨‖horizProj ξ₀‖ + halfSpaceR2 n * ξ₀.x 0, ?_⟩
    rintro _ ⟨ξ', hξ', rfl⟩; linarith [norm_sub_norm_le (horizProj ξ') (horizProj ξ₀),
      (mem_halfSpaceNghd_iff.mp ((hE₂_prop ξ₀ hξ₀).1 hξ').1).2]
  have hE₂_ne : E₂.Nonempty := nonempty_of_measure_ne_zero hvol2_pos.ne'
  have ⟨ξ'₀, hξ'₀⟩ := hE₂_ne
  have hz_sup_nn := (norm_nonneg (horizProj ξ'₀)).trans (le_csSup hz_bdd_above ⟨ξ'₀, hξ'₀, rfl⟩)
  let x_lo : ℝ := ρ / 2 ^ (j + 1); let x_hi : ℝ := ρ / 2 ^ (j + m)
  have hx_lo_pos : 0 < x_lo := by dsimp only [x_lo]; positivity
  have hx_hi_pos : 0 < x_hi := by dsimp only [x_hi]; positivity
  have hw_lo_le : x_lo ^ (s * p) * z_inf ^ α ≤ sInf (w '' E₁) := le_csInf (hE₁_ne.image w) (by
    rintro _ ⟨ξ, hξ, rfl⟩; have hx_ge : x_lo ≤ ξ.x 0 := ((mem_xSlice_iff hρ).mp hξ.1).2.1
    exact mul_le_mul (Real.rpow_le_rpow hx_lo_pos.le hx_ge hsp.le)
      (Real.rpow_le_rpow hz_inf_pos.le (csInf_le hz_bdd_below ⟨ξ, hξ, rfl⟩) hα)
      (Real.rpow_nonneg hz_inf_pos.le _) (Real.rpow_nonneg (hx_lo_pos.le.trans hx_ge) _))
  have hw_inf_pos := (by positivity : 0 < x_lo ^ (s * p) * z_inf ^ α).trans_le hw_lo_le
  have hw_hi_ge : sSup (w '' E₂) ≤ x_hi ^ (s * p) * z_sup ^ α := csSup_le (hE₂_ne.image w) (by
    rintro _ ⟨ξ', hξ', rfl⟩; obtain ⟨_, hx'_ge, hx'_lt⟩ := (mem_xSlice_iff hρ).mp hξ'.1
    have hx'_pos : 0 < ξ'.x 0 := (by positivity : 0 < ρ / 2 ^ (j + m + 1)).trans_le hx'_ge
    exact mul_le_mul (Real.rpow_le_rpow hx'_pos.le hx'_lt.le hsp.le)
      (Real.rpow_le_rpow (norm_nonneg _) (le_csSup hz_bdd_above ⟨ξ', hξ', rfl⟩) hα)
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hx_hi_pos.le _))
  have hx_div : x_hi / x_lo = (2 : ℝ) ^ (1 - (m : ℝ)) := by
    have h1 : x_hi / x_lo = (2 : ℝ) ^ (j + 1) / 2 ^ (j + m) := by dsimp [x_hi, x_lo]; field_simp
    rw [h1, ← Real.rpow_natCast 2 (j + 1), ← Real.rpow_natCast 2 (j + m),
      ← Real.rpow_sub zero_lt_two]; congr 1; push_cast; ring
  have hw_ratio : sSup (w '' E₂) / sInf (w '' E₁) ≤
      (2 : ℝ) ^ ((1 - (m : ℝ)) * (s * p)) * (4 * Real.sqrt (2 * n)) ^ α := by
    refine ((div_le_div_of_nonneg_right hw_hi_ge hw_inf_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hw_lo_le)).trans ?_
    rw [mul_div_mul_comm, ← Real.div_rpow hx_hi_pos.le hx_lo_pos.le,
      ← Real.div_rpow hz_sup_nn hz_inf_pos.le, hx_div, ← Real.rpow_mul zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hz_sup_nn hz_inf_pos.le) hz_ratio hα) (by positivity)
  have hK_le : 2 ^ (p + 1) * ((volume E₁).toReal / (volume E₂).toReal) *
      (sSup (w '' E₂) / sInf (w '' E₁)) ≤ halfSpaceShiftFactor n p s α m := by
    rw [hvol_ratio, ← Real.rpow_natCast 2 m]
    refine (mul_le_mul_of_nonneg_left hw_ratio (by positivity)).trans_eq ?_
    have hpow : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ ((1 - (m : ℝ)) * (s * p)) =
        (2 : ℝ) ^ (p + 1 + s * p) * (2 : ℝ) ^ ((1 - s * p) * (m : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    linear_combination (4 * Real.sqrt (2 * n)) ^ α * hpow
  exact (property_3 (truncHalfSpace_subset_halfSpaceX ρ) (measurableSet_truncHalfSpace ρ) hp hs hα
    (halfSpaceSPart_pos m) hu_meas (measurableSet_partSliceCell ρ j j idx)
    (measurableSet_partSliceCell ρ j (j + m) idx) hE₁_sub_D hvol1_ne_top hw_inf_pos
    (hu_bdd.mono (image_mono (inter_subset_left.trans hE₁_sub_D))) hE₂_prop).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hK_le) le_rfl)

private theorem lintegral_xSlice_badSet_le [NeZero n] {ρ p s α : ℝ} (hρ : 0 < ρ)
    (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α) {u : HeisenbergGroupN n → ℝ} (hu_meas : Measurable u)
    (hu_bdd : BddAbove ((fun ξ ↦ |u ξ|) '' truncHalfSpace ρ)) (j m : ℕ) :
    ∫⁻ ξ in xSlice ρ j ∩ hsBad ρ p m u, hsWeight p s α u ξ ≤
      ENNReal.ofReal (halfSpaceShiftFactor n p s α m) *
        ∫⁻ ξ' in xSlice ρ (j + m), hsWeight p s α u ξ' := by
  have hF_meas := measurableSet_halfSpaceBadSet (measurableSet_truncHalfSpace ρ) hu_meas p
    (halfSpaceR1 n) (halfSpaceR2 n) (halfSpaceSPart n m)
  let U₁ := ⋃ idx : RefinedCellIdx n j, partSliceCell ρ j j idx
  have hU₁_sub : U₁ ⊆ xSlice ρ j := iUnion_subset fun _ _ (h : _ ∈ partSliceCell _ _ _ _) ↦ h.1
  have hae : (⋃ idx : RefinedCellIdx n j, partSliceCell ρ j j idx ∩ hsBad ρ p m u) =ᵐ[volume]
      xSlice ρ j ∩ hsBad ρ p m u := by
    rw [← iUnion_inter]; exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr
      (inter_subset_inter_left _ hU₁_sub), measure_empty], measure_mono_null (t := xSlice ρ j \ U₁)
        (fun ξ h ↦ ⟨h.1.1, fun hU ↦ h.2 ⟨hU, h.1.2⟩⟩)
        (volume_xSlice_diff_iUnion_partSliceCell hρ j j)⟩
  rw [← setLIntegral_congr hae, lintegral_iUnion
    (fun idx ↦ (measurableSet_partSliceCell ρ j j idx).inter hF_meas)
    ((pairwise_disjoint_partSliceCell hρ j j).mono fun _ _ h ↦
      h.mono inter_subset_left inter_subset_left)]
  refine (tsum_le_tsum fun idx ↦
    lintegral_partSliceCell_badSet_le hρ hp hs hα hu_meas hu_bdd j m idx).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (measurableSet_partSliceCell ρ j (j + m))
    (pairwise_disjoint_partSliceCell hρ j (j + m))]
  exact mul_le_mul' le_rfl (lintegral_mono_set
    (iUnion_subset fun _ _ (h : _ ∈ partSliceCell _ _ _ _) ↦ h.1))

/-- Truncated-prism horizontal-singular fractional Hardy inequality for ambient `u : C_c` functions
supported in `halfSpaceX n`, with a constant `C > 0` independent of `ρ > 0` and `u`. -/
theorem lemma_2_2_ambient [NeZero n] {p s α : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ {ρ : ℝ}, 0 < ρ → ∀ u : C_c(HeisenbergGroupN n, ℝ), tsupport u ⊆ halfSpaceX n →
      ∫⁻ ξ in truncHalfSpace ρ,
          ENNReal.ofReal (|u ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (truncHalfSpace ρ) p s α u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hs_pos : 0 < s := hs.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hQ_ge : (4 : ℝ) ≤ homDimNat n := by
    exact_mod_cast (by change 4 ≤ 2 * n + 2; have := NeZero.pos n; omega : 4 ≤ homDimNat n)
  have hα_nn : 0 ≤ α := by linarith
  let A₀ : ℝ := 2 ^ (p + 1 + s * p) * (4 * Real.sqrt (2 * n)) ^ α
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  let r₀ : ℝ := (2 : ℝ) ^ (1 - s * p); have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * A₀) by positivity) hr₀_lt
  let m : ℕ := m₀ + 1; have hm_ge : 1 ≤ m := Nat.le_add_left 1 m₀
  let γ : ℝ := halfSpaceShiftFactor n p s α m
  have hγ_pos : 0 < γ := by dsimp only [γ, halfSpaceShiftFactor]; positivity
  have hγ_lt : γ < 1 := by
    have hγ_eq : γ = A₀ * r₀ ^ m := by
      dsimp only [γ, halfSpaceShiftFactor, A₀, r₀]
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul zero_le_two]
    have hlt := mul_lt_mul_of_pos_left
      ((pow_le_pow_of_le_one hr₀_pos.le hr₀_lt.le (Nat.le_succ m₀)).trans_lt hm₀) hA₀_pos
    rw [← hγ_eq, show A₀ * (1 / (2 * A₀)) = 1 / 2 by field_simp] at hlt; linarith
  let C₀ := 2 ^ (p + 1) * (halfSpaceR1 n) ^ ((homDimNat n : ℝ) + s * p) *
    (halfSpaceR2 n) ^ α / halfSpaceSPart n m
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; have := halfSpaceR1_pos n; have := halfSpaceR2_pos n
    have := halfSpaceSPart_pos (n := n) m; positivity
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  refine ⟨1 / (1 - γ) * C₀, by positivity, fun {ρ} hρ u htsupp ↦ ?_⟩
  let D := truncHalfSpace (n := n) ρ; let F := hsBad ρ p m u; let g := hsWeight p s α u
  have hu_meas : Measurable (u : HeisenbergGroupN n → ℝ) := u.continuous.measurable
  have hF_meas := measurableSet_halfSpaceBadSet (measurableSet_truncHalfSpace ρ) hu_meas p
    (halfSpaceR1 n) (halfSpaceR2 n) (halfSpaceSPart n m)
  have hu_bdd : BddAbove ((fun ξ ↦ |u ξ|) '' D) := by
    obtain ⟨M, hM⟩ := u.hasCompactSupport.isCompact.bddAbove_image
      (continuous_abs.comp u.continuous).continuousOn
    refine ⟨max M 0, ?_⟩; rintro _ ⟨ξ, _, rfl⟩; dsimp only
    by_cases hmem : ξ ∈ tsupport u
    · exact (hM ⟨ξ, hmem, rfl⟩).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero]; exact le_max_right M 0
  have hF_sub : F ⊆ tsupport (u : HeisenbergGroupN n → ℝ) := fun ξ hξF ↦
    subset_tsupport _ (Function.mem_support.mpr
      (abs_pos.mp (abs_pos_of_mem_halfSpaceBadSet hp_pos hξF)))
  have hex_J : ∃ J : ℕ, ∀ j' : ℕ, J ≤ j' → xSlice ρ j' ∩ F = ∅ := by
    rcases (tsupport (u : HeisenbergGroupN n → ℝ)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun _ _ ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hξF⟩ ↦
        hemp.subset (hF_sub hξF)⟩
    · obtain ⟨ξ_min, hξ_min_mem, hξ_min_le⟩ := u.hasCompactSupport.isCompact.exists_isMinOn hne
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x).continuousOn
      have hδ₀_pos : 0 < ξ_min.x 0 := mem_halfSpaceX_iff.mp (htsupp hξ_min_mem)
      obtain ⟨J, hJ⟩ := exists_nat_gt (ρ / ξ_min.x 0)
      refine ⟨J, fun j' hj' ↦ Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hξ_sl, hξF⟩ ↦ ?_⟩
      have hx_ge : ξ_min.x 0 ≤ ξ.x 0 := hξ_min_le (hF_sub hξF)
      have hx_lt : ξ.x 0 < ρ / 2 ^ j' := ((mem_xSlice_iff hρ).mp hξ_sl).2.2
      have hJ2 : ρ / ξ_min.x 0 < 2 ^ j' := hJ.trans_le
        ((by exact_mod_cast Nat.lt_two_pow_self.le : (J : ℝ) ≤ 2 ^ J).trans
          (pow_le_pow_right₀ (by norm_num) hj'))
      linarith [(div_lt_iff₀ hδ₀_pos).mp hJ2, (lt_div_iff₀ (by positivity)).mp hx_lt,
        mul_le_mul_of_nonneg_left hx_ge (by positivity : (0 : ℝ) ≤ 2 ^ j')]
  obtain ⟨J, hJ_empty⟩ := hex_J
  have hiter (K : ℕ) : ∀ j : ℕ, J ≤ j + K * m → ∫⁻ ξ in xSlice ρ j, g ξ ≤
      ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (γ ^ k) *
        ∫⁻ ξ' in xSlice ρ (j + k * m) \ F, g ξ' := by
    induction K with
    | zero =>
      intro j hj; rw [Nat.zero_mul, add_zero] at hj
      rw [Finset.sum_range_one, pow_zero, ENNReal.ofReal_one, one_mul, Nat.zero_mul, add_zero,
        sdiff_eq_left.mpr (Set.disjoint_iff_inter_eq_empty.mpr (hJ_empty j hj))]
    | succ K ih =>
      intro j hj
      have hj' : J ≤ (j + m) + K * m := by linarith [show (K + 1) * m = m + K * m by ring]
      rw [← sdiff_union_inter (xSlice ρ j) F,
        lintegral_union ((measurableSet_xSlice ρ j).inter hF_meas) disjoint_sdiff_inter]
      refine (add_le_add le_rfl ((lintegral_xSlice_badSet_le hρ hp_pos hs_pos hα_nn hu_meas
        hu_bdd j m).trans (mul_le_mul' le_rfl (ih (j + m) hj')))).trans_eq ?_
      rw [Finset.sum_range_succ' _ (K + 1), Finset.mul_sum, add_comm, pow_zero, ENNReal.ofReal_one,
        one_mul, Nat.zero_mul, add_zero]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hγ_pos.le, ← pow_succ',
        show (j + m) + k * m = j + (k + 1) * m by ring]
  have hshift_sum (L : ℕ) :
      (∑' j : ℕ, ∫⁻ ξ' in xSlice ρ (j + L) \ F, g ξ') ≤ ∫⁻ ξ' in D \ F, g ξ' := by
    rw [← lintegral_iUnion (fun j ↦ (measurableSet_xSlice ρ (j + L)).diff hF_meas)
      (fun j₁ j₂ hne ↦ ((pairwise_disjoint_xSlice hρ) (show j₁ + L ≠ j₂ + L by omega)).mono
        sdiff_subset sdiff_subset) g]
    exact lintegral_mono_set (iUnion_subset fun j _ ⟨h1, h2⟩ ↦
      ⟨xSlice_subset_truncHalfSpace hρ.le (j + L) h1, h2⟩)
  have htsum_sum (M : ℕ) :
      (∑' j : ℕ, ∑ k ∈ Finset.range M, ENNReal.ofReal (γ ^ k) *
        ∫⁻ ξ' in xSlice ρ (j + k * m) \ F, g ξ') =
      ∑ k ∈ Finset.range M, ENNReal.ofReal (γ ^ k) *
        ∑' j : ℕ, ∫⁻ ξ' in xSlice ρ (j + k * m) \ F, g ξ' := by
    induction M with
    | zero => simp
    | succ M ih => simp_rw [Finset.sum_range_succ]; rw [tsum_add, ih, ENNReal.tsum_mul_left]
  have hgeom_le : (∑ k ∈ Finset.range (J + 1), ENNReal.ofReal (γ ^ k)) ≤
      ENNReal.ofReal (1 / (1 - γ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ pow_nonneg hγ_pos.le k]
    refine ENNReal.ofReal_le_ofReal ?_; rw [le_div_iff₀ h1mγ, mul_comm]
    linarith [geom_sum_mul γ (J + 1), pow_nonneg hγ_pos.le (J + 1)]
  have hD_eq : ∫⁻ ξ in D, g ξ = ∑' j : ℕ, ∫⁻ ξ in xSlice ρ j, g ξ := by
    dsimp [D]; rw [← iUnion_xSlice hρ, lintegral_iUnion (measurableSet_xSlice ρ)
      (pairwise_disjoint_xSlice hρ)]
  have hD_total : ∫⁻ ξ in D, g ξ ≤ ENNReal.ofReal (1 / (1 - γ)) * ∫⁻ ξ in D \ F, g ξ :=
    (hD_eq ▸ (tsum_le_tsum fun j ↦ hiter J j (by nlinarith [hm_ge])).trans_eq
      (htsum_sum (J + 1))).trans ((Finset.sum_le_sum fun _ _ ↦
        mul_le_mul' le_rfl (hshift_sum _)).trans
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul' hgeom_le le_rfl)))
  have hgood_le : ∫⁻ ξ in D \ F, g ξ ≤ ENNReal.ofReal C₀ * horizGagliardoEnergy D p s α u := by
    refine (property_1 (truncHalfSpace_subset_halfSpaceX ρ) (measurableSet_truncHalfSpace ρ) hu_meas
      hp_pos hs_pos hα (halfSpaceR1_pos n) (halfSpaceR2_pos n) (halfSpaceSPart_pos m)).trans ?_
    rw [horizGagliardoEnergy_def]; exact mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset)
  exact (hD_total.trans (mul_le_mul' le_rfl hgood_le)).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)])

/-- Truncated-prism horizontal-singular fractional Hardy inequality for every
`f : C_c(↥(halfSpaceX n), ℝ)` with a uniform constant `C > 0` independent of `ρ > 0` and `f`. -/
theorem lemma_2_2 [NeZero n] {p s α : ℝ} (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1)
    (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ {ρ : ℝ}, 0 < ρ → ∀ f : C_c(↥(halfSpaceX n), ℝ),
      ∫⁻ ξ in truncHalfSpace ρ,
          ENNReal.ofReal (|extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (truncHalfSpace ρ) p s α (extendZero f) := by
  obtain ⟨C, hC_pos, hC⟩ := lemma_2_2_ambient (n := n) hp hs hsp hα
  refine ⟨C, hC_pos, fun hρ f ↦ ?_⟩; have hcoe := coe_extendZeroCc isOpen_halfSpaceX f
  simpa only [hcoe] using hC hρ (extendZeroCc isOpen_halfSpaceX f)
    (hcoe.symm ▸ tsupport_extendZero_subset f)

end SliceShiftingAndLemma22

/-! ### 3. Main Fractional Hardy Inequality on $\mathbb{H}^n_+$ and Corollaries -/

section MainTheoremAndCorollaries
variable {n : ℕ}

/-- Extended-division guard identity on `halfSpaceX n` for the weighted Hardy integrand. -/
theorem lintegral_halfSpaceHardy_eq_ediv [NeZero n] (p s α : ℝ) (u : HeisenbergGroupN n → ℝ) :
    (∫⁻ ξ in halfSpaceX n, ENNReal.ofReal (|u ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))) =
      ∫⁻ ξ in halfSpaceX n, ENNReal.ofReal (|u ξ| ^ p) /
        (ENNReal.ofReal ((ξ.x 0) ^ (s * p)) * ENNReal.ofReal (‖horizProj ξ‖ ^ α)) :=
  setLIntegral_congr_fun measurableSet_halfSpaceX fun ξ hξ ↦ by
    have hx := Real.rpow_pos_of_pos (mem_halfSpaceX_iff.mp hξ) (s * p)
    have hz := Real.rpow_pos_of_pos (norm_horizProj_pos_of_mem_halfSpaceX hξ) α
    rw [ENNReal.ofReal_div_of_pos (mul_pos hx hz), ENNReal.ofReal_mul hx.le]

private theorem exists_truncHalfSpace_supset_compact [NeZero n]
    {K : Set (HeisenbergGroupN n)} (hK : IsCompact K) (hK_sub : K ⊆ halfSpaceX n) :
    ∃ ρ > 0, K ⊆ truncHalfSpace ρ := by
  let φ : HeisenbergGroupN n → ℝ := fun ξ ↦ max (max ‖ξ.x‖ ‖ξ.y‖) (Real.sqrt |ξ.τ|)
  have hφ_cont : Continuous φ :=
    ((continuous_norm.comp continuous_x).max (continuous_norm.comp continuous_y)).max
      (Real.continuous_sqrt.comp (continuous_abs.comp continuous_τ))
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hφ_cont.continuousOn
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  refine ⟨2 * M + 2, by positivity, fun ξ hξ ↦ ?_⟩
  have hφ_le : φ ξ ≤ M := (hM₀ ⟨ξ, hξ, rfl⟩).trans (le_max_left M₀ 0)
  have hx_le : ‖ξ.x‖ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hφ_le
  have hy_le : ‖ξ.y‖ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hφ_le
  have hτ_sqrt : Real.sqrt |ξ.τ| ≤ M := (le_max_right _ _).trans hφ_le
  rw [truncHalfSpace_def, mem_halfSpacePrism_iff, baseBox_def, baseCube_def, baseProj_def]
  refine ⟨⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩, mem_halfSpaceX_iff.mp (hK_sub hξ), ?_⟩
  · have : |ξ.x i.1| ≤ ‖ξ.x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.x i.1
    linarith
  · have : |ξ.y j| ≤ ‖ξ.y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.y j
    linarith
  · have hsq : |ξ.τ| ≤ M ^ 2 := (Real.sq_sqrt (abs_nonneg ξ.τ)) ▸
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ_sqrt 2
    nlinarith
  · have : |ξ.x 0| ≤ ‖ξ.x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.x 0
    linarith [le_abs_self (ξ.x 0)]

/-- Ambient-$C_c$ horizontal-singular fractional Hardy inequality on `halfSpaceX n` for every
`u : C_c(HeisenbergGroupN n, ℝ)` satisfying `tsupport u ⊆ halfSpaceX n`. -/
theorem fractional_hardy_halfSpaceX_ambient [NeZero n] {p s α : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Set.Ioo 0 1) (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ u : C_c(HeisenbergGroupN n, ℝ), tsupport u ⊆ halfSpaceX n →
      ∫⁻ ξ in halfSpaceX n,
          ENNReal.ofReal (|u ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (halfSpaceX n) p s α u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC_pos, hC⟩ := lemma_2_2_ambient (n := n) hp hs hsp hα
  refine ⟨C, hC_pos, fun u htsupp ↦ ?_⟩
  obtain ⟨ρ, hρ, hsupp_sub⟩ :=
    exists_truncHalfSpace_supset_compact u.hasCompactSupport.isCompact htsupp
  have hout : ∫⁻ ξ in halfSpaceX n \ truncHalfSpace ρ, hsWeight p s α u ξ = 0 :=
    (setLIntegral_congr_fun (measurableSet_halfSpaceX.diff (measurableSet_truncHalfSpace ρ))
      fun ξ ⟨_, hnot⟩ ↦ by
        dsimp only [hsWeight]; rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsupp_sub hm)]
        simp [Real.zero_rpow hp_pos.ne']).trans lintegral_zero
  have heq : ∫⁻ ξ in halfSpaceX n, hsWeight p s α u ξ =
      ∫⁻ ξ in truncHalfSpace ρ, hsWeight p s α u ξ := by
    conv_lhs => rw [← Set.union_sdiff_cancel (truncHalfSpace_subset_halfSpaceX ρ)]
    rw [lintegral_union (measurableSet_halfSpaceX.diff (measurableSet_truncHalfSpace ρ))
      disjoint_sdiff_self_right, hout, add_zero]
  have hmono := horizGagliardoEnergy_mono_set (truncHalfSpace_subset_halfSpaceX ρ) p s α u
  exact (heq ▸ hC hρ u htsupp).trans (mul_le_mul' le_rfl hmono)

/-- Horizontal-singular fractional Hardy inequality on $\mathbb{H}^n_+ = \{\xi : x_1 > 0\}$ for
$p \ge 1$, $s \in (0, 1)$, $s p > 1$, and $\alpha \ge (Q - 2 + s p) / 2$. -/
theorem fractional_hardy_halfSpaceX [NeZero n] {p s α : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Set.Ioo 0 1) (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ f : C_c(↥(halfSpaceX n), ℝ),
      ∫⁻ ξ in halfSpaceX n,
          ENNReal.ofReal (|extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (halfSpaceX n) p s α (extendZero f) := by
  obtain ⟨C, hC_pos, hC⟩ := fractional_hardy_halfSpaceX_ambient (n := n) hp hs hsp hα
  refine ⟨C, hC_pos, fun f ↦ ?_⟩; have hcoe := coe_extendZeroCc isOpen_halfSpaceX f
  simpa only [hcoe] using hC (extendZeroCc isOpen_halfSpaceX f)
    (hcoe.symm ▸ tsupport_extendZero_subset f)

/-- Korányi boundary-distance formulation of `fractional_hardy_halfSpaceX`, replacing `ξ.x 0` with
`boundaryDist (halfSpaceX n) ξ`. -/
theorem fractional_hardy_halfSpaceX_boundaryDist [NeZero n] {p s α : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Set.Ioo 0 1) (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ f : C_c(↥(halfSpaceX n), ℝ),
      ∫⁻ ξ in halfSpaceX n, ENNReal.ofReal (|extendZero f ξ| ^ p /
          (boundaryDist (halfSpaceX n) ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (halfSpaceX n) p s α (extendZero f) := by
  obtain ⟨C, hC_pos, hC⟩ := fractional_hardy_halfSpaceX (n := n) hp hs hsp hα
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  rw [setLIntegral_congr_fun measurableSet_halfSpaceX fun ξ hξ ↦ by rw [boundaryDist_halfSpaceX hξ]]
  exact hC f

/-- Real-valued Bochner-integral and `horizGagliardoSeminorm` corollary of
`fractional_hardy_halfSpaceX` for finite horizontal Gagliardo energy. -/
theorem fractional_hardy_halfSpaceX_integral [NeZero n] {p s α : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Set.Ioo 0 1) (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ f : C_c(↥(halfSpaceX n), ℝ),
      horizGagliardoEnergy (halfSpaceX n) p s α (extendZero f) < ⊤ →
      IntegrableOn (fun ξ ↦ |extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))
          (halfSpaceX n) volume ∧
        ∫ ξ in halfSpaceX n, |extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α) ≤
          C * horizGagliardoSeminorm (halfSpaceX n) p s α (extendZero f) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC_pos, hC⟩ := fractional_hardy_halfSpaceX (n := n) hp hs hsp hα
  refine ⟨C, hC_pos, fun f hfin ↦ ?_⟩
  let g : HeisenbergGroupN n → ℝ :=
    fun ξ ↦ |extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)
  have hg_meas : Measurable g :=
    ((continuous_abs.comp (continuous_extendZero isOpen_halfSpaceX f)).measurable.pow_const p).div
      ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x).measurable.pow_const
        (s * p)).mul ((continuous_norm.comp continuous_horizProj).measurable.pow_const α))
  have hg_nn : ∀ᵐ ξ ∂(volume.restrict (halfSpaceX n)), 0 ≤ g ξ :=
    (ae_restrict_mem measurableSet_halfSpaceX).mono fun ξ hξ ↦ div_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (mem_halfSpaceX_iff.mp hξ).le _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hle := hC f; have hlhs_lt := hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨⟨hg_meas.aestronglyMeasurable,
    (lintegral_congr_ae (hg_nn.mono fun _ hnn ↦ Real.eNorm_eq_ofReal hnn)).trans_lt hlhs_lt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable,
    horizGagliardoSeminorm_rpow_eq hp_pos hfin]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr

end MainTheoremAndCorollaries

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness
variable {n : ℕ}

/-- Explicit non-vacuity witness on `halfSpaceX n` for every $n \ge 1$ with strictly positive finite
weighted Hardy integral and finite horizontal Gagliardo energy. -/
theorem exists_intended_witness_halfSpaceX [NeZero n] :
    ∃ (p s α : ℝ) (f : C_c(↥(halfSpaceX n), ℝ)),
      1 ≤ p ∧ s ∈ Set.Ioo 0 1 ∧ 1 < s * p ∧ ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α ∧
      0 < (∫⁻ ξ in halfSpaceX n,
            ENNReal.ofReal (|extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))) ∧
      (∫⁻ ξ in halfSpaceX n,
        ENNReal.ofReal (|extendZero f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))) < ⊤ ∧
      horizGagliardoEnergy (halfSpaceX n) p s α (extendZero f) < ⊤ := by
  let p : ℝ := 6 * (n : ℝ); let s : ℝ := 1 / 4; let α : ℝ := 9 / 5 * (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hs : s ∈ Set.Ioo 0 1 := ⟨by norm_num [s], by norm_num [s]⟩
  have hsp : 1 < s * p := by dsimp only [s, p]; linarith
  have hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α := by
    have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
    rw [hQ]; dsimp only [s, p, α]; linarith
  let ξ₀ : HeisenbergGroupN n := ⟨EuclideanSpace.single 0 2, 0, 0⟩
  let u : HeisenbergGroupN n → ℝ := koranyiTent ξ₀ (1 / 2)
  have hball_sub : Metric.closedBall ξ₀ (1 / 2) ⊆ halfSpaceX n := fun ξ hξ ↦ by
    have hd : dist ξ ξ₀ ≤ 1 / 2 := Metric.mem_closedBall.mp hξ
    have hx_diff : |ξ.x 0 - 2| ≤ dist ξ ξ₀ := by
      have hval : (ξ₀⁻¹ * ξ).x 0 = ξ.x 0 - 2 := by simp [ξ₀]; ring
      have h1 : |(ξ₀⁻¹ * ξ).x 0| ≤ ‖(ξ₀⁻¹ * ξ).x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ₀⁻¹ * ξ).x 0
      rw [← hval, dist_eq]; exact h1.trans (norm_x_le_koranyiNorm (ξ₀⁻¹ * ξ))
    rw [mem_halfSpaceX_iff]; linarith [(abs_le.mp hx_diff).1]
  have htsupp : tsupport u ⊆ halfSpaceX n :=
    (tsupport_koranyiTent_subset_closedBall ξ₀ (1 / 2)).trans hball_sub
  have : CompactSpace ↥(tsupport u) :=
    isCompact_iff_compactSpace.mp (hasCompactSupport_koranyiTent ξ₀ (1 / 2))
  let emb : ↥(tsupport u) → ↥(halfSpaceX n) := fun y ↦ ⟨y.1, htsupp y.2⟩
  have hemb_cont : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
  have hf_supp : HasCompactSupport (fun x : ↥(halfSpaceX n) ↦ u x.1) :=
    IsCompact.of_isClosed_subset (isCompact_range hemb_cont) (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ ⟨⟨x.1, subset_tsupport u hx⟩, Subtype.ext rfl⟩)
        (isCompact_range hemb_cont).isClosed)
  let f : C_c(↥(halfSpaceX n), ℝ) :=
    ⟨⟨fun x ↦ u x.1, (continuous_koranyiTent ξ₀ (1 / 2)).comp continuous_subtype_val⟩, hf_supp⟩
  have hext_eq : extendZero f = u := by
    ext ξ; by_cases hξ : ξ ∈ halfSpaceX n
    · exact extendZero_coe f ⟨ξ, hξ⟩
    · rw [extendZero_of_notMem f hξ,
        (image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (htsupp hm)).symm]
  have henergy_lt : horizGagliardoEnergy (halfSpaceX n) p s α (extendZero f) < ⊤ := by
    rw [hext_eq]; exact horizGagliardoEnergy_koranyiTent_lt_top (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith) hs.1 (by dsimp [α]; positivity) (by dsimp [α]; linarith)
      (by dsimp [s, p, α]; linarith)
  obtain ⟨C, _, hC⟩ := fractional_hardy_halfSpaceX (n := n) hp hs hsp hα
  have hlhs_lt := (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top henergy_lt)
  have hlhs_pos : 0 < ∫⁻ ξ in halfSpaceX n, hsWeight p s α (extendZero f) ξ := by
    rw [hext_eq]; let B := Metric.ball ξ₀ (1 / 4)
    have hB_sub : B ⊆ halfSpaceX n := (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2))).trans hball_sub
    have hz₀_norm : ‖horizProj ξ₀‖ = 2 := by
      have hsq : ‖horizProj ξ₀‖ ^ 2 = 2 ^ 2 := by
        rw [norm_horizProj_sq]; simp [ξ₀, PiLp.norm_single]
      nlinarith [norm_nonneg (horizProj ξ₀)]
    let c₀ : ℝ := (1 / 4) ^ p / (3 ^ (s * p) * 3 ^ α)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hpt : ∀ ξ ∈ B, ENNReal.ofReal c₀ ≤ hsWeight p s α u ξ := fun ξ hξ ↦ by
      have hd : dist ξ ξ₀ < 1 / 4 := Metric.mem_ball.mp hξ
      have hu_ge : 1 / 4 ≤ |u ξ| := by
        have h1 : 1 / 4 ≤ u ξ := by
          dsimp only [u]; rw [koranyiTent_def]
          exact (by linarith : (1 : ℝ) / 4 ≤ 1 / 2 - dist ξ ξ₀).trans (le_max_right _ _)
        exact h1.trans (le_abs_self _)
      have hz_le : ‖horizProj ξ‖ ≤ 3 := by
        linarith [(norm_horizProj_sub_le_dist ξ ξ₀).trans hd.le,
          norm_sub_norm_le (horizProj ξ) (horizProj ξ₀), hz₀_norm]
      have hx_pos := mem_halfSpaceX_iff.mp (hB_sub hξ)
      have hz_pos := norm_horizProj_pos_of_mem_halfSpaceX (hB_sub hξ)
      have hnum := Real.rpow_le_rpow (by norm_num) hu_ge (zero_lt_one.trans_le hp).le
      have hden : (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α ≤ 3 ^ (s * p) * 3 ^ α :=
        mul_le_mul (Real.rpow_le_rpow hx_pos.le ((x_zero_le_norm_horizProj ξ).trans hz_le)
          (zero_lt_one.trans hsp).le)
          (Real.rpow_le_rpow hz_pos.le hz_le (by dsimp [α]; positivity))
          (by positivity) (by positivity)
      exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden))
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal c₀ * volume B := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
            (Metric.measure_ball_pos volume ξ₀ (by norm_num)).ne'
      _ = ∫⁻ _ in B, ENNReal.ofReal c₀ := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ξ in B, hsWeight p s α u ξ := setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ∫⁻ ξ in halfSpaceX n, hsWeight p s α u ξ := lintegral_mono_set hB_sub
  exact ⟨p, s, α, f, hp, hs, hsp, hα, hlhs_pos, hlhs_lt, henergy_lt⟩

end NonVacuityWitness

end Papers.arxiv_2412_07439
