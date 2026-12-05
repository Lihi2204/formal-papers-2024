module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality

/-!
# Low-Dimensional Packings, Maximality, and Spectra on Cubes

Maximal non-tiling cube packings in all dimensions $d \ge 1$, equivalence between maximality
and completeness of orthogonal exponential systems on $[-\frac{1}{2}, \frac{1}{2}]$ and
$[-\frac{1}{2}, \frac{1}{2}]^2$, and the Jorgensen–Pedersen shear spectra on the unit square.

## Main declarations

* `MeasureTheory.oneDimMaxPackingSetReal`, `MeasureTheory.maxNonTilingCubePacking`,
  `MeasureTheory.isMaximalCubePacking_maxNonTilingCubePacking`,
  `MeasureTheory.not_isCubeTiling_maxNonTilingCubePacking`,
  `MeasureTheory.exists_isMaximalCubePacking_not_isCubeTiling`: maximal non-tiling cube packings
  in dimensions $d \ge 1$.
* `exists_subset_isSpectrumExpSetReal_of_closedCenteredInterval`,
  `MeasureTheory.isMaximalOrthogonalExpSetReal_closedCenteredInterval_iff_isSpectrumExpSetReal`,
  `MeasureTheory.isMaximalOrthogonalExpSet_finOne_iff_isSpectrumExpSet`: maximality equals
  completeness for orthogonal exponentials in dimension $1$.
* `MeasureTheory.shearLattice2D`, `MeasureTheory.shearLattice2DSwap`,
  `MeasureTheory.isSpectrumExpSet_shearLattice2D`,
  `MeasureTheory.isSpectrumExpSet_shearLattice2DSwap`: two-dimensional shear spectra on the unit
  square $[-\frac{1}{2}, \frac{1}{2}]^2$.
* `MeasureTheory.exists_subset_isSpectrumExpSet_of_isOrthogonalExpSet_finTwo`,
  `MeasureTheory.isMaximalOrthogonalExpSet_finTwo_iff_isSpectrumExpSet`: every orthogonal
  exponential set for the unit square embeds in a spectrum, and maximality equals completeness
  in dimension $2$.

## Source correspondence

* `main.tex` (`arXiv:2410.12387`):
  * §1.2 (lines 298, 302–303): `oneDimMaxPackingSetReal`, `maxNonTilingCubePacking`,
    `isMaximalCubePacking_maxNonTilingCubePacking`, `not_isCubeTiling_maxNonTilingCubePacking`,
    `exists_isMaximalCubePacking_not_isCubeTiling`,
    `exists_subset_isSpectrumExpSetReal_of_closedCenteredInterval`,
    `isMaximalOrthogonalExpSetReal_closedCenteredInterval_iff_isSpectrumExpSetReal`,
    `isMaximalOrthogonalExpSet_finOne_iff_isSpectrumExpSet`.
  * §2 (`\label{sec:2d}`, lines 315–380): `\label{eq:squarespectrum}` (`shearLattice2D`,
    `shearLattice2DSwap`, `isSpectrumExpSet_shearLattice2D`, `isSpectrumExpSet_shearLattice2DSwap`)
    and `\label{thm2DIM}` (`exists_subset_isSpectrumExpSet_of_isOrthogonalExpSet_finTwo`,
    `isMaximalOrthogonalExpSet_finTwo_iff_isSpectrumExpSet`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Maximal non-tiling cube packings -/

section MaximalNonTilingPackings

/-- The 1D maximal non-tiling cube packing set $\{\pm (n - \frac{1}{4}) : n \ge 1\} \subset
\mathbb{R}$. -/
def oneDimMaxPackingSetReal : Set ℝ :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ (x = (n : ℝ) - 1 / 4 ∨ x = -((n : ℝ) - 1 / 4))}

lemma oneDimMaxPackingSetReal_def :
    oneDimMaxPackingSetReal =
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (x = (n : ℝ) - 1 / 4 ∨ x = -((n : ℝ) - 1 / 4))} := rfl

@[simp, grind =] lemma mem_oneDimMaxPackingSetReal_iff {x : ℝ} :
    x ∈ oneDimMaxPackingSetReal ↔
      ∃ n : ℕ, 1 ≤ n ∧ (x = (n : ℝ) - 1 / 4 ∨ x = -((n : ℝ) - 1 / 4)) := Iff.rfl

/-- Maximal non-tiling cube packing in $\mathbb{R}^d$ ($d \ge 1$) given by
$\{\pm(n - \frac{1}{4}) : n \ge 1\} \times \mathbb{Z}^{d - 1}$. -/
def maxNonTilingCubePacking (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x 0 ∈ oneDimMaxPackingSetReal ∧ ∀ i : Fin d, i ≠ 0 → ∃ k : ℤ, x i = (k : ℝ)}

lemma maxNonTilingCubePacking_def (d : ℕ) [NeZero d] :
    maxNonTilingCubePacking d =
      {x : EuclideanSpace ℝ (Fin d) |
        x 0 ∈ oneDimMaxPackingSetReal ∧ ∀ i : Fin d, i ≠ 0 → ∃ k : ℤ, x i = (k : ℝ)} := rfl

@[simp, grind =] lemma mem_maxNonTilingCubePacking_iff {d : ℕ} [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ maxNonTilingCubePacking d ↔
      x 0 ∈ oneDimMaxPackingSetReal ∧ ∀ i : Fin d, i ≠ 0 → ∃ k : ℤ, x i = (k : ℝ) := Iff.rfl

private lemma oneDimMaxPackingSetReal_sub_notMem_Ioo {u v : ℝ}
    (hu : u ∈ oneDimMaxPackingSetReal) (hv : v ∈ oneDimMaxPackingSetReal) (hne : u ≠ v) :
    u - v ∉ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨n, hn, rfl | rfl⟩ := mem_oneDimMaxPackingSetReal_iff.mp hu <;>
    obtain ⟨m, hm, rfl | rfl⟩ := mem_oneDimMaxPackingSetReal_iff.mp hv <;>
    simp only [Set.mem_Ioo, not_and, not_lt]
  · intro hgt
    have hnm : n ≠ m := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    intro _; linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    intro hgt; linarith
  · intro hgt
    have hnm : n ≠ m := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith

private lemma exists_mem_oneDimMaxPackingSetReal_sub_mem_Ioo (x : ℝ) :
    ∃ t ∈ oneDimMaxPackingSetReal, x - t ∈ Set.Ioo (-1 : ℝ) 1 := by
  by_cases hx : 0 ≤ x
  · let n : ℕ := ⌊x + 1 / 4⌋.toNat
    by_cases hn0 : n = 0
    · have hle : ⌊x + 1 / 4⌋ ≤ 0 := Int.toNat_eq_zero.mp hn0
      have hlt : x + 1 / 4 < 1 := by
        have := Int.lt_floor_add_one (x + 1 / 4)
        have hfl : (⌊x + 1 / 4⌋ : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      refine ⟨(1 : ℕ) - 1 / 4, mem_oneDimMaxPackingSetReal_iff.mpr ⟨1, le_rfl, Or.inl rfl⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hpos : 0 ≤ ⌊x + 1 / 4⌋ := Int.floor_nonneg.mpr (by linarith)
      have hfl : (n : ℝ) = (⌊x + 1 / 4⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      have h1 : (n : ℝ) ≤ x + 1 / 4 := hfl ▸ Int.floor_le (x + 1 / 4)
      have h2 : x + 1 / 4 < (n : ℝ) + 1 := hfl ▸ Int.lt_floor_add_one (x + 1 / 4)
      refine ⟨(n : ℝ) - 1 / 4, mem_oneDimMaxPackingSetReal_iff.mpr ⟨n, hn1, Or.inl rfl⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩
  · have hx' : x < 0 := lt_of_not_ge hx
    let n : ℕ := ⌊-x + 1 / 4⌋.toNat
    by_cases hn0 : n = 0
    · have hle : ⌊-x + 1 / 4⌋ ≤ 0 := Int.toNat_eq_zero.mp hn0
      have hlt : -x + 1 / 4 < 1 := by
        have := Int.lt_floor_add_one (-x + 1 / 4)
        have hfl : (⌊-x + 1 / 4⌋ : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      refine ⟨-((1 : ℕ) - 1 / 4), mem_oneDimMaxPackingSetReal_iff.mpr ⟨1, le_rfl, Or.inr rfl⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hpos : 0 ≤ ⌊-x + 1 / 4⌋ := Int.floor_nonneg.mpr (by linarith)
      have hfl : (n : ℝ) = (⌊-x + 1 / 4⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      have h1 : (n : ℝ) ≤ -x + 1 / 4 := hfl ▸ Int.floor_le (-x + 1 / 4)
      have h2 : -x + 1 / 4 < (n : ℝ) + 1 := hfl ▸ Int.lt_floor_add_one (-x + 1 / 4)
      refine ⟨-((n : ℝ) - 1 / 4), mem_oneDimMaxPackingSetReal_iff.mpr ⟨n, hn1, Or.inr rfl⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩

/-- For every dimension $d \ge 1$, `maxNonTilingCubePacking d` is a maximal cube packing. -/
theorem isMaximalCubePacking_maxNonTilingCubePacking (d : ℕ) [NeZero d] :
    IsMaximalCubePacking d (maxNonTilingCubePacking d) := by
  classical
  refine isMaximalCubePacking_iff.mpr ⟨?_, fun x hx hpack ↦ ?_⟩
  · rw [isCubePacking_iff_diff_notMem_openUnitCube]
    intro t₁ ht₁ t₂ ht₂ hne hmem
    have hdiff : ∃ i : Fin d, t₁ i ≠ t₂ i := by
      by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hdiff
    have hi_mem := hmem i
    change t₁ i - t₂ i ∈ Set.Ioo (-1 : ℝ) 1 at hi_mem
    by_cases hi0 : i = 0
    · subst hi0
      exact oneDimMaxPackingSetReal_sub_notMem_Ioo
        (mem_maxNonTilingCubePacking_iff.mp ht₁).1
        (mem_maxNonTilingCubePacking_iff.mp ht₂).1 hi hi_mem
    · obtain ⟨k₁, hk₁⟩ := (mem_maxNonTilingCubePacking_iff.mp ht₁).2 i hi0
      obtain ⟨k₂, hk₂⟩ := (mem_maxNonTilingCubePacking_iff.mp ht₂).2 i hi0
      rw [hk₁, hk₂, Set.mem_Ioo] at hi_mem
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hi (by rw [hk₁, hk₂, h])
      have hk_lt : (-1 : ℤ) < k₁ - k₂ ∧ k₁ - k₂ < 1 :=
        ⟨by exact_mod_cast (by push_cast; linarith [hi_mem.1] : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ)),
         by exact_mod_cast (by push_cast; linarith [hi_mem.2] : ((k₁ - k₂ : ℤ) : ℝ) < 1)⟩
      omega
  · obtain ⟨t₀, ht₀, hsub0⟩ := exists_mem_oneDimMaxPackingSetReal_sub_mem_Ioo (x 0)
    let t : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i = 0 then t₀ else (⌊x i⌋ : ℝ))
    have ht_mem : t ∈ maxNonTilingCubePacking d :=
      mem_maxNonTilingCubePacking_iff.mpr
        ⟨by simpa [t] using ht₀, fun i hi ↦ ⟨⌊x i⌋, by simp [t, hi]⟩⟩
    have hxt_ne : x ≠ t := fun h ↦ hx (h ▸ ht_mem)
    refine (isCubePacking_iff_diff_notMem_openUnitCube.mp hpack)
      x (Set.mem_insert x _) t (Set.mem_insert_of_mem x ht_mem) hxt_ne fun i ↦ ?_
    change x i - t i ∈ Set.Ioo (-1 : ℝ) 1
    by_cases hi0 : i = 0
    · subst hi0; simpa [t] using hsub0
    · simp only [t, hi0, ↓reduceIte, Set.mem_Ioo]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩

/-- For every dimension $d \ge 1$, `maxNonTilingCubePacking d` leaves the open slab
$(-\frac{1}{4}, \frac{1}{4}) \times (-\frac{1}{2}, \frac{1}{2})^{d-1}$ uncovered and hence
is not a cube tiling. -/
theorem not_isCubeTiling_maxNonTilingCubePacking (d : ℕ) [NeZero d] :
    ¬ IsCubeTiling d (maxNonTilingCubePacking d) := by
  classical
  intro htil
  have hcov := (isCubeTiling_iff.mp htil).2
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ∀ i : Fin d, y i ∈ Set.Ioo (if i = 0 then -(1 / 4 : ℝ) else -(1 / 2))
      (if i = 0 then (1 / 4 : ℝ) else 1 / 2)}
  have hU_sub : U ⊆ Set.univ \ ⋃ t ∈ maxNonTilingCubePacking d, t +ᵥ closedCenteredCube d := by
    intro y hy
    refine ⟨Set.mem_univ y, fun hycov ↦ ?_⟩
    obtain ⟨t, ht, hy_cube⟩ := Set.mem_iUnion₂.mp hycov
    have hyt : -t + y ∈ closedCenteredCube d :=
      Set.mem_vadd_set_iff_neg_vadd_mem.mp hy_cube
    have h0_cube := mem_closedCenteredCube_iff.mp hyt 0
    simp only [PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc] at h0_cube
    have hy0 := hy 0
    simp only [ite_true, Set.mem_Ioo] at hy0
    obtain ⟨n, hn, ht0 | ht0⟩ :=
      mem_oneDimMaxPackingSetReal_iff.mp (mem_maxNonTilingCubePacking_iff.mp ht).1
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [h0_cube.1, hy0.2, ht0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [h0_cube.2, hy0.1, ht0]
  have hU_vol : 0 < volume U := by
    have hpre : U = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun i : Fin d ↦
        Set.Ioo (if i = 0 then -(1 / 4 : ℝ) else -(1 / 2))
          (if i = 0 then (1 / 4 : ℝ) else 1 / 2)) := by
      ext y; simp only [U, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
    simp_rw [Real.volume_Ioo]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by split_ifs <;> norm_num]
    exact ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ by split_ifs <;> norm_num)
  have hzero : volume U ≤ 0 := (measure_mono hU_sub).trans hcov.le
  exact hU_vol.ne' (nonpos_iff_eq_zero.mp hzero)

/-- In every positive dimension $d \ge 1$, there exists a maximal cube packing that is not a
cube tiling. -/
theorem exists_isMaximalCubePacking_not_isCubeTiling (d : ℕ) [NeZero d] :
    ∃ T : Set (EuclideanSpace ℝ (Fin d)), IsMaximalCubePacking d T ∧ ¬ IsCubeTiling d T :=
  ⟨maxNonTilingCubePacking d, isMaximalCubePacking_maxNonTilingCubePacking d,
    not_isCubeTiling_maxNonTilingCubePacking d⟩

end MaximalNonTilingPackings

/-! ### 2. Maximality equals completeness in dimension 1 -/

section OneDim

private lemma image_finOneOfReal_closedCenteredInterval :
    finOneOfReal '' closedCenteredInterval = closedCenteredCube 1 := by
  ext x
  simp only [Set.mem_image, mem_closedCenteredInterval_iff, mem_closedCenteredCube_iff,
    Fin.forall_fin_one]
  refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun hx ↦ ⟨x 0, hx, ?_⟩⟩
  · simpa [← htx, finOneOfReal_apply] using ht
  · ext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    exact finOneOfReal_apply (x 0) 0

private lemma image_finOneOfReal_symm_closedCenteredCube :
    finOneOfReal.symm '' closedCenteredCube 1 = closedCenteredInterval := by
  rw [← image_finOneOfReal_closedCenteredInterval, Set.image_image]
  ext t; simp

private lemma isSpectrumExpSetReal_closedCenteredInterval_vadd_int (a : ℝ) :
    IsSpectrumExpSetReal closedCenteredInterval (a +ᵥ Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isSpectrumExpSet_image_finOneOfReal_iff, image_finOneOfReal_closedCenteredInterval]
  have himg : finOneOfReal '' (a +ᵥ Set.range (Int.cast : ℤ → ℝ)) =
      finOneOfReal a +ᵥ Set.range (zLatticeVec (d := 1)) := by
    ext x
    simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_range]
    constructor
    · rintro ⟨y, ⟨k, hk⟩, rfl⟩
      refine ⟨fun _ ↦ k, ?_⟩
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hk' : (k : ℝ) = -a + y := hk
      simp [finOneOfReal_apply, zLatticeVec_apply, hk']
    · rintro ⟨k, hk⟩
      refine ⟨a + (k 0 : ℝ), ⟨k 0, by simp⟩, ?_⟩
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hk' : (k 0 : ℝ) = -finOneOfReal a 0 + x 0 := by
        simpa [zLatticeVec_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hk
      rw [finOneOfReal_apply] at hk' ⊢
      linarith
  rw [himg, isSpectrumExpSet_vadd_iff]
  exact isSpectrumExpSet_closedCenteredCube_range_zLatticeVec 1

/-- Every orthogonal exponential set on $[-\frac{1}{2}, \frac{1}{2}]$ is contained in a
spectrum of $[-\frac{1}{2}, \frac{1}{2}]$. -/
theorem exists_subset_isSpectrumExpSetReal_of_closedCenteredInterval
    {Λ : Set ℝ} (hΛ : IsOrthogonalExpSetReal closedCenteredInterval Λ) :
    ∃ Γ : Set ℝ, Λ ⊆ Γ ∧ IsSpectrumExpSetReal closedCenteredInterval Γ := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨(0 : ℝ) +ᵥ Set.range (Int.cast : ℤ → ℝ), Set.empty_subset _,
      isSpectrumExpSetReal_closedCenteredInterval_vadd_int 0⟩
  · refine ⟨l₀ +ᵥ Set.range (Int.cast : ℤ → ℝ), fun l hl ↦ ?_,
      isSpectrumExpSetReal_closedCenteredInterval_vadd_int l₀⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_range]
    by_cases heq : l = l₀
    · exact ⟨0, by simp [heq]⟩
    · obtain ⟨k, _, hk⟩ :=
        isOrthogonalExpSetReal_closedCenteredInterval_iff.mp hΛ l hl l₀ hl₀ heq
      exact ⟨k, by linarith⟩

/-- An orthogonal exponential set for $[-\frac{1}{2}, \frac{1}{2}]$ is maximal if and only if
it is a spectrum of $[-\frac{1}{2}, \frac{1}{2}]$. -/
theorem isMaximalOrthogonalExpSetReal_closedCenteredInterval_iff_isSpectrumExpSetReal
    {Λ : Set ℝ} :
    IsMaximalOrthogonalExpSetReal closedCenteredInterval Λ ↔
      IsSpectrumExpSetReal closedCenteredInterval Λ := by
  refine ⟨fun hmax ↦ ?_, IsSpectrumExpSetReal.isMaximalOrthogonalExpSetReal⟩
  obtain ⟨hΛ, hno⟩ := isMaximalOrthogonalExpSetReal_iff.mp hmax
  obtain ⟨Γ, hsub, hΓ⟩ :=
    exists_subset_isSpectrumExpSetReal_of_closedCenteredInterval hΛ
  suffices hEq : Γ = Λ by rwa [← hEq]
  refine Set.Subset.antisymm (fun x hxΓ ↦ ?_) hsub
  by_contra hxΛ
  have hins : IsOrthogonalExpSetReal closedCenteredInterval (insert x Λ) := by
    rw [← isOrthogonalExpSet_image_finOneOfReal_iff, image_finOneOfReal_closedCenteredInterval,
      Set.image_insert_eq]
    have hΓ' : IsOrthogonalExpSet (closedCenteredCube 1) (finOneOfReal '' Γ) := by
      rw [← image_finOneOfReal_closedCenteredInterval, isOrthogonalExpSet_image_finOneOfReal_iff]
      exact hΓ.isOrthogonalExpSetReal
    exact hΓ'.mono (Set.insert_subset_iff.mpr
      ⟨Set.mem_image_of_mem _ hxΓ, Set.image_mono hsub⟩)
  exact hno x hxΛ hins

/-- An orthogonal exponential set for the one-dimensional unit cube $[-\frac{1}{2}, \frac{1}{2}]$
in `EuclideanSpace ℝ (Fin 1)` is maximal if and only if it is a spectrum. -/
theorem isMaximalOrthogonalExpSet_finOne_iff_isSpectrumExpSet
    {Λ : Set (EuclideanSpace ℝ (Fin 1))} :
    IsMaximalOrthogonalExpSet (closedCenteredCube 1) Λ ↔
      IsSpectrumExpSet (closedCenteredCube 1) Λ := by
  rw [isMaximalOrthogonalExpSet_finOne_iff, isSpectrumExpSet_finOne_iff,
    image_finOneOfReal_symm_closedCenteredCube]
  exact isMaximalOrthogonalExpSetReal_closedCenteredInterval_iff_isSpectrumExpSetReal

end OneDim

/-! ### 3. Two-dimensional shear spectra and maximality equals completeness -/

section TwoDim

/-- Two-dimensional shear lattice $\{(n, k + t(n)) : n, k \in \mathbb{Z}\} \subset
\mathbb{R}^2$. -/
def shearLattice2D (t : ℤ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ n k : ℤ, x 0 = (n : ℝ) ∧ x 1 = (k : ℝ) + t n}

lemma shearLattice2D_def (t : ℤ → ℝ) :
    shearLattice2D t =
      {x : EuclideanSpace ℝ (Fin 2) | ∃ n k : ℤ, x 0 = (n : ℝ) ∧ x 1 = (k : ℝ) + t n} := rfl

@[simp, grind =] lemma mem_shearLattice2D_iff {t : ℤ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shearLattice2D t ↔ ∃ n k : ℤ, x 0 = (n : ℝ) ∧ x 1 = (k : ℝ) + t n := Iff.rfl

/-- Coordinate-swapped two-dimensional shear lattice
$\{(k + t(n), n) : n, k \in \mathbb{Z}\} \subset \mathbb{R}^2$. -/
def shearLattice2DSwap (t : ℤ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ n k : ℤ, x 0 = (k : ℝ) + t n ∧ x 1 = (n : ℝ)}

lemma shearLattice2DSwap_def (t : ℤ → ℝ) :
    shearLattice2DSwap t =
      {x : EuclideanSpace ℝ (Fin 2) | ∃ n k : ℤ, x 0 = (k : ℝ) + t n ∧ x 1 = (n : ℝ)} := rfl

@[simp, grind =] lemma mem_shearLattice2DSwap_iff {t : ℤ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shearLattice2DSwap t ↔ ∃ n k : ℤ, x 0 = (k : ℝ) + t n ∧ x 1 = (n : ℝ) := Iff.rfl

private lemma tsum_ennreal_sincBox_sq_add_int (u : ℝ) :
    (∑' k : ℤ, ENNReal.ofReal (sincBox (u + k) ^ 2)) = 1 := by
  have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp
    (isSpectralPair_restrict_centeredCube 1) (finOneOfReal u)
  rw [spectralSum_def] at hQ
  let e : ℤ ≃ Set.range (zLatticeVec (d := 1)) :=
    (Equiv.funUnique (Fin 1) ℤ).symm.trans (Equiv.ofInjective _ (zLatticeVec_injective 1))
  rw [← e.tsum_eq] at hQ
  have hterm : ∀ k : ℤ, ‖fourierMeasure (volume.restrict (centeredCube 1))
      (finOneOfReal u + (e k).1)‖ ^ 2 = sincBox (u + k) ^ 2 := fun k ↦ by
    rw [volume_restrict_centeredCube_eq, fourierMeasure_closedCenteredCube, Fin.prod_univ_one]
    have hcoord : (finOneOfReal u + (e k).1) 0 = u + k := by
      simp [e, PiLp.add_apply, finOneOfReal_apply, zLatticeVec_apply]
    rw [hcoord, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm] at hQ
  have hs : Summable (fun k : ℤ ↦ sincBox (u + k) ^ 2) := by
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hQ; norm_num at hQ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, hQ, ENNReal.ofReal_one]

private def swap2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else x 0)

private lemma swap2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : swap2 x 0 = x 1 := rfl
private lemma swap2_apply_one (x : EuclideanSpace ℝ (Fin 2)) : swap2 x 1 = x 0 := rfl

private lemma swap2_swap2 (x : EuclideanSpace ℝ (Fin 2)) : swap2 (swap2 x) = x := by
  ext i; fin_cases i <;> rfl

private lemma swap2_add (x y : EuclideanSpace ℝ (Fin 2)) : swap2 (x + y) = swap2 x + swap2 y := by
  ext i; fin_cases i <;> simp [swap2_apply_zero, swap2_apply_one, PiLp.add_apply]

private lemma swap2_sub (x y : EuclideanSpace ℝ (Fin 2)) : swap2 (x - y) = swap2 x - swap2 y := by
  ext i; fin_cases i <;> simp [swap2_apply_zero, swap2_apply_one, PiLp.sub_apply]

private lemma image_swap2_shearLattice2D (t : ℤ → ℝ) :
    swap2 '' shearLattice2D t = shearLattice2DSwap t := by
  ext x
  rw [Set.mem_image, mem_shearLattice2DSwap_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, k, hy0, hy1⟩ := mem_shearLattice2D_iff.mp hy
    exact ⟨n, k, by simpa [swap2_apply_zero] using hy1, by simpa [swap2_apply_one] using hy0⟩
  · rintro ⟨n, k, hx0, hx1⟩
    refine ⟨swap2 x, mem_shearLattice2D_iff.mpr
      ⟨n, k, by simpa [swap2_apply_zero] using hx1, by simpa [swap2_apply_one] using hx0⟩,
      swap2_swap2 x⟩

/-- Every two-dimensional shear lattice $\{(n, k + t(n)) : n, k \in \mathbb{Z}\}$ is a
spectrum of the unit square $[-\frac{1}{2}, \frac{1}{2}]^2$. -/
theorem isSpectrumExpSet_shearLattice2D (t : ℤ → ℝ) :
    IsSpectrumExpSet (closedCenteredCube 2) (shearLattice2D t) := by
  rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one]
  intro ξ
  rw [spectralSum_def]
  let φ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (p.1 : ℝ) else (p.2 : ℝ) + t p.1)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ h
    have h0 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by
      simpa [φ] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    have hn : p₁.1 = p₂.1 := Int.cast_injective h0
    have h1 : (p₁.2 : ℝ) + t p₁.1 = (p₂.2 : ℝ) + t p₂.1 := by
      simpa [φ] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    rw [hn] at h1
    have hk_real : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by linarith
    exact Prod.ext hn (Int.cast_injective hk_real)
  have hφ_range : Set.range φ = shearLattice2D t := by
    ext x
    rw [Set.mem_range, mem_shearLattice2D_iff]
    constructor
    · rintro ⟨⟨n, k⟩, rfl⟩
      exact ⟨n, k, by simp [φ], by simp [φ]⟩
    · rintro ⟨n, k, hx0, hx1⟩
      refine ⟨(n, k), ?_⟩
      ext i; fin_cases i
      · simpa [φ] using hx0.symm
      · simpa [φ] using hx1.symm
  let e : ℤ × ℤ ≃ shearLattice2D t :=
    (Equiv.ofInjective φ hφ_inj).trans (Equiv.subtypeEquivRight fun x ↦ by rw [hφ_range])
  rw [← e.tsum_eq]
  let g : ℤ × ℤ → ℝ := fun p ↦ sincBox (ξ 0 + p.1) ^ 2 * sincBox ((ξ 1 + t p.1) + p.2) ^ 2
  have hterm : ∀ p : ℤ × ℤ,
      ‖fourierMeasure (volume.restrict (closedCenteredCube 2)) (ξ + (e p).1)‖ ^ 2 = g p := by
    intro p
    have he0 : (e p).1 0 = (p.1 : ℝ) := by simp [e, φ]
    have he1 : (e p).1 1 = (p.2 : ℝ) + t p.1 := by simp [e, φ]
    rw [fourierMeasure_closedCenteredCube, Fin.prod_univ_two, PiLp.add_apply, PiLp.add_apply,
      he0, he1, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp only [g]
    rw [show ξ 1 + ((p.2 : ℝ) + t p.1) = (ξ 1 + t p.1) + p.2 by ring]
  simp_rw [hterm]
  have hg_nn : ∀ p : ℤ × ℤ, 0 ≤ g p := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have henn : (∑' p : ℤ × ℤ, ENNReal.ofReal (g p)) = 1 := by
    simp_rw [g, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, tsum_ennreal_sincBox_sq_add_int, mul_one]
    exact tsum_ennreal_sincBox_sq_add_int (ξ 0)
  have hg_sum : Summable g :=
    summable_of_sum_le (c := 1) hg_nn fun u ↦ ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hg_nn p), ← henn]
      exact sum_le_tsum u
  have htr := congrArg ENNReal.toReal (henn ▸ ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hg_nn), ENNReal.toReal_one] at htr

/-- Every coordinate-swapped two-dimensional shear lattice
$\{(k + t(n), n) : n, k \in \mathbb{Z}\}$ is a spectrum of the unit square
$[-\frac{1}{2}, \frac{1}{2}]^2$. -/
theorem isSpectrumExpSet_shearLattice2DSwap (t : ℤ → ℝ) :
    IsSpectrumExpSet (closedCenteredCube 2) (shearLattice2DSwap t) := by
  have h2D := (isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one.mp
    (isSpectrumExpSet_shearLattice2D t))
  rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one]
  intro ξ
  rw [spectralSum_def]
  have hinj : Function.Injective swap2 := fun x y h ↦ by
    simpa [swap2_swap2] using congrArg swap2 h
  let e : shearLattice2D t ≃ shearLattice2DSwap t :=
    (Equiv.Set.image swap2 (shearLattice2D t) hinj).trans
      (Equiv.subtypeEquivRight fun x ↦ by rw [image_swap2_shearLattice2D])
  rw [← e.tsum_eq]
  have hterm : ∀ l : shearLattice2D t,
      ‖fourierMeasure (volume.restrict (closedCenteredCube 2)) (ξ + (e l).1)‖ ^ 2 =
        ‖fourierMeasure (volume.restrict (closedCenteredCube 2)) (swap2 ξ + l.1)‖ ^ 2 := by
    intro l
    have hev : (e l).1 = swap2 l.1 := rfl
    rw [hev, show ξ + swap2 l.1 = swap2 (swap2 ξ + l.1) by rw [swap2_add, swap2_swap2]]
    congr 2
    rw [fourierMeasure_closedCenteredCube, fourierMeasure_closedCenteredCube,
      Fin.prod_univ_two, Fin.prod_univ_two, swap2_apply_zero, swap2_apply_one, mul_comm]
  simp_rw [hterm]
  simpa [spectralSum_def] using h2D (swap2 ξ)

private lemma exists_subset_shearLattice2D_of_sub_int_first
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube 2) Λ)
    (hfirst : ∀ x ∈ Λ, ∃ n : ℤ, x 0 = (n : ℝ)) :
    ∃ t : ℤ → ℝ, Λ ⊆ shearLattice2D t := by
  classical
  let t : ℤ → ℝ := fun n ↦ if h : ∃ y ∈ Λ, y 0 = (n : ℝ) then h.choose 1 else 0
  refine ⟨t, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hfirst x hx
  have hex : ∃ y ∈ Λ, y 0 = (n : ℝ) := ⟨x, hx, hn⟩
  have ht : t n = hex.choose 1 := by simp [t, hex]
  let y := hex.choose
  have hy : y ∈ Λ := hex.choose_spec.1
  have hy0 : y 0 = (n : ℝ) := hex.choose_spec.2
  by_cases hxy : x = y
  · exact mem_shearLattice2D_iff.mpr ⟨n, 0, hn, by simp [ht, hxy, y]⟩
  · obtain ⟨j, k, hk, hjk⟩ := mem_cubeZeroSet_iff.mp
      ((isOrthogonalExpSet_closedCenteredCube_iff.mp hΛ) x hx y hy hxy)
    fin_cases j <;> dsimp only at hjk
    · have h0diff : (x - y) 0 = 0 := by rw [PiLp.sub_apply, hn, hy0, sub_self]
      have hjk0 : (x - y) 0 = (k : ℝ) := hjk
      rw [h0diff] at hjk0
      exact absurd (Int.cast_eq_zero.mp hjk0.symm) hk
    · have h1diff : x 1 - y 1 = (k : ℝ) := by simpa [PiLp.sub_apply] using hjk
      exact mem_shearLattice2D_iff.mpr ⟨n, k, hn, by linarith [ht]⟩

/-- Every orthogonal exponential set for the unit square $[-\frac{1}{2}, \frac{1}{2}]^2$ in
$\mathbb{R}^2$ is contained in a spectrum of $[-\frac{1}{2}, \frac{1}{2}]^2$. -/
theorem exists_subset_isSpectrumExpSet_of_isOrthogonalExpSet_finTwo
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube 2) Λ) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin 2)), Λ ⊆ Γ ∧ IsSpectrumExpSet (closedCenteredCube 2) Γ := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨shearLattice2D (fun _ ↦ 0), Set.empty_subset _,
      isSpectrumExpSet_shearLattice2D (fun _ ↦ 0)⟩
  · let Λ' : Set (EuclideanSpace ℝ (Fin 2)) := (-l₀) +ᵥ Λ
    have h0Λ' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ' := by
      simp [Λ', Set.mem_vadd_set_iff_neg_vadd_mem, hl₀]
    have hΛ' : IsOrthogonalExpSet (closedCenteredCube 2) Λ' :=
      (isOrthogonalExpSet_vadd_iff (-l₀)).mpr hΛ
    suffices h : ∃ Γ' : Set (EuclideanSpace ℝ (Fin 2)),
        Λ' ⊆ Γ' ∧ IsSpectrumExpSet (closedCenteredCube 2) Γ' by
      obtain ⟨Γ', hsub', hΓ'⟩ := h
      refine ⟨l₀ +ᵥ Γ', fun x hx ↦ ?_, (isSpectrumExpSet_vadd_iff l₀).mpr hΓ'⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      exact hsub' ⟨x, hx, rfl⟩
    let H₁ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {x | ∃ n : ℤ, x 0 = (n : ℝ)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩; exact ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
        neg_mem' := by rintro _ ⟨n, hn⟩; exact ⟨-n, by simp [hn]⟩ }
    let H₂ : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {x | ∃ n : ℤ, x 1 = (n : ℝ)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩; exact ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
        neg_mem' := by rintro _ ⟨n, hn⟩; exact ⟨-n, by simp [hn]⟩ }
    have hsub_union : Λ' - Λ' ⊆ (H₁ : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (H₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro z hz
      obtain ⟨l₁, hl₁, l₂, hl₂, rfl⟩ := Set.mem_sub.mp hz
      by_cases hne : l₁ = l₂
      · subst hne; rw [sub_self]; exact Or.inl H₁.zero_mem
      · obtain ⟨j, k, _, hjk⟩ := mem_cubeZeroSet_iff.mp
          ((isOrthogonalExpSet_closedCenteredCube_iff.mp hΛ') l₁ hl₁ l₂ hl₂ hne)
        fin_cases j <;> dsimp only at hjk
        · exact Or.inl ⟨k, hjk⟩
        · exact Or.inr ⟨k, hjk⟩
    rcases AddCommGroup.sub_subset_left_or_right_of_sub_subset_union hsub_union with hH₁ | hH₂
    · have hfirst : ∀ x ∈ Λ', ∃ n : ℤ, x 0 = (n : ℝ) := fun x hx ↦
        hH₁ (sub_zero x ▸ Set.sub_mem_sub hx h0Λ')
      obtain ⟨t, ht⟩ := exists_subset_shearLattice2D_of_sub_int_first hΛ' hfirst
      exact ⟨shearLattice2D t, ht, isSpectrumExpSet_shearLattice2D t⟩
    · have hΛ'_sw : IsOrthogonalExpSet (closedCenteredCube 2) (swap2 '' Λ') := by
        rw [isOrthogonalExpSet_closedCenteredCube_iff]
        rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne
        have hne' : l₁ ≠ l₂ := fun heq ↦ hne (congrArg swap2 heq)
        obtain ⟨j, k, hk, hjk⟩ := mem_cubeZeroSet_iff.mp
          ((isOrthogonalExpSet_closedCenteredCube_iff.mp hΛ') l₁ hl₁ l₂ hl₂ hne')
        rw [← swap2_sub]
        refine mem_cubeZeroSet_iff.mpr ?_
        fin_cases j <;> dsimp only at hjk
        · exact ⟨1, k, hk, by simpa [swap2_apply_one] using hjk⟩
        · exact ⟨0, k, hk, by simpa [swap2_apply_zero] using hjk⟩
      have hfirst_sw : ∀ x ∈ swap2 '' Λ', ∃ n : ℤ, x 0 = (n : ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := hH₂ (sub_zero x ▸ Set.sub_mem_sub hx h0Λ')
        exact ⟨n, by simpa [swap2_apply_zero] using hn⟩
      obtain ⟨t, ht⟩ := exists_subset_shearLattice2D_of_sub_int_first hΛ'_sw hfirst_sw
      refine ⟨shearLattice2DSwap t, fun x hx ↦ ?_, isSpectrumExpSet_shearLattice2DSwap t⟩
      rw [← image_swap2_shearLattice2D, ← swap2_swap2 x]
      exact Set.mem_image_of_mem swap2 (ht (Set.mem_image_of_mem swap2 hx))

/-- An orthogonal exponential set for the unit square $[-\frac{1}{2}, \frac{1}{2}]^2$ in
$\mathbb{R}^2$ is maximal if and only if it is a spectrum. -/
theorem isMaximalOrthogonalExpSet_finTwo_iff_isSpectrumExpSet
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} :
    IsMaximalOrthogonalExpSet (closedCenteredCube 2) Λ ↔
      IsSpectrumExpSet (closedCenteredCube 2) Λ := by
  refine ⟨fun hmax ↦ ?_, IsSpectrumExpSet.isMaximalOrthogonalExpSet⟩
  obtain ⟨hΛ, huniq⟩ := isMaximalOrthogonalExpSet_iff_forall_subset.mp hmax
  obtain ⟨Γ, hsub, hΓ⟩ := exists_subset_isSpectrumExpSet_of_isOrthogonalExpSet_finTwo hΛ
  rwa [← huniq Γ hΓ.isOrthogonalExpSet hsub]

end TwoDim

end MeasureTheory

end Papers.arxiv_2410_12387
