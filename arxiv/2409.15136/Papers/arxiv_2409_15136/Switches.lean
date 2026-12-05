module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marieke Heidema, Henk van Waarde, Bart
   Besselink, "Learning in memristive electrical circuits", arXiv:2409.15136v1,
   https://arxiv.org/abs/2409.15136v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15136.Memristors

/-!
# Necessity of Switches for Writing in Memristive Crossbar Arrays

Formalization of Section IV.A (`Writing/switches.tex`) of H. M. Heidema, H. J. van Waarde, and
B. Besselink, *Learning in Memristive Electrical Circuits* (`arXiv:2409.15136`).

## Main declarations

- **Desired and reachable memductance sets**: `desiredMemductances`, `reachableMemductances`,
  `mem_desiredMemductances_iff_of_array`, `memductanceMat_mem_desiredMemductances`,
  `memductanceMat_mem_reachableMemductances`, `reachableMemductances_subset_desiredMemductances`,
  `isCrossbarSolution_one_flux_sub_mem_range`,
  `mem_reachableMemductances_iff_exists_isCrossbarSolution`.
- **Flux injectivity on desired memductances**: `eq_flux_of_memductanceMat_eq`,
  `existsUnique_flux_of_mem_desiredMemductances`.
- **Necessity of switches for `m ≥ 2`, `n ≥ 2`**: `crossbarIncidence_mulVec_prod_eq_zero`,
  `vecMul_crossbarIncidence_transpose_prod_eq_zero`,
  `dotProduct_eq_zero_of_mem_range_crossbarIncidence_transpose`, `nonReachableDelta`,
  `nonReachableFlux`, `nonReachableFlux_sub_notMem_range`,
  `exists_notMem_range_crossbarIncidence_transpose`,
  `memductanceMat_nonReachableFlux_notMem_reachableMemductances`,
  `reachableMemductances_ssubset_desiredMemductances`.
- **Sharpness for `m = 1` and `n = 1`**: `mem_range_crossbarIncidence_transpose_of_m_eq_one`,
  `mem_range_crossbarIncidence_transpose_of_n_eq_one`,
  `reachableMemductances_eq_desiredMemductances_of_m_eq_one`,
  `reachableMemductances_eq_desiredMemductances_of_n_eq_one`.

## Source correspondence

- `Writing/switches.tex`: Reachable set `\mathcal{R}(φ₀)` (`reachableMemductances`), desired set
  `\mathcal{D}` in Eq. `\eqref{eqn: desired memductance matrices set}` (`desiredMemductances`),
  Lemma `\label{lemma 1}` (`eq_flux_of_memductanceMat_eq`,
  `existsUnique_flux_of_mem_desiredMemductances`), Proposition `\label{proposition 1}`
  (`reachableMemductances_ssubset_desiredMemductances`).

- Note: Positivity `0 < memductance (g k l) x` used to place `memductanceMat g φ` in
  `desiredMemductances g` requires `IsCrossbarMemristorArray g β`, i.e., both Assumptions 1 and 2,
  as recorded in `Memristors.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2409_15136

open scoped Matrix

/-! ### 1. Desired and reachable memductance sets -/

section MemductanceSets
variable {m n : ℕ}

/-- The set `\mathcal{D}` of entrywise positive `m × n` memductance matrices realizable as
`memductanceMat g φ` for some flux vector `φ : Fin n × Fin m → ℝ`. -/
def desiredMemductances (g : Fin m → Fin n → ℝ → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | (∀ k l, 0 < X k l) ∧ ∃ φ : Fin n × Fin m → ℝ, memductanceMat g φ = X}

theorem desiredMemductances_def (g : Fin m → Fin n → ℝ → ℝ) :
    desiredMemductances g =
      {X | (∀ k l, 0 < X k l) ∧ ∃ φ : Fin n × Fin m → ℝ, memductanceMat g φ = X} := rfl

@[simp, grind =]
theorem mem_desiredMemductances_iff {g : Fin m → Fin n → ℝ → ℝ}
    {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ desiredMemductances g ↔
      (∀ k l, 0 < X k l) ∧ ∃ φ : Fin n × Fin m → ℝ, memductanceMat g φ = X := Iff.rfl

/-- The set `\mathcal{R}(φ₀)` of entrywise positive `m × n` memductance matrices reachable from
initial flux `φ₀` with all switches closed (`φ - φ₀ ∈ im(Dᵀ)`). -/
def reachableMemductances (g : Fin m → Fin n → ℝ → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | (∀ k l, 0 < X k l) ∧
    ∃ φ : Fin n × Fin m → ℝ,
      (φ - φ₀ ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin) ∧
        memductanceMat g φ = X}

theorem reachableMemductances_def (g : Fin m → Fin n → ℝ → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances g φ₀ =
      {X | (∀ k l, 0 < X k l) ∧
        ∃ φ : Fin n × Fin m → ℝ,
          (φ - φ₀ ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin) ∧
            memductanceMat g φ = X} := rfl

@[simp, grind =]
theorem mem_reachableMemductances_iff {g : Fin m → Fin n → ℝ → ℝ}
    {φ₀ : Fin n × Fin m → ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ reachableMemductances g φ₀ ↔
      (∀ k l, 0 < X k l) ∧
        ∃ φ : Fin n × Fin m → ℝ,
          (φ - φ₀ ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin) ∧
            memductanceMat g φ = X := Iff.rfl

/-- Every reachable memductance matrix is a desired memductance matrix. -/
theorem reachableMemductances_subset_desiredMemductances (g : Fin m → Fin n → ℝ → ℝ)
    (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances g φ₀ ⊆ desiredMemductances g :=
  fun _ ⟨hpos, φ, _, hφ⟩ ↦ ⟨hpos, φ, hφ⟩

section ArraySets
variable {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}

/-- On a crossbar memristor array, entrywise positivity is automatic for `memductanceMat g φ`,
so `X ∈ desiredMemductances g` reduces to `∃ φ, memductanceMat g φ = X`. -/
theorem mem_desiredMemductances_iff_of_array (hg : IsCrossbarMemristorArray g β)
    {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ desiredMemductances g ↔ ∃ φ : Fin n × Fin m → ℝ, memductanceMat g φ = X := by
  refine ⟨fun h ↦ h.2, fun ⟨φ, hφ⟩ ↦ ⟨fun k l ↦ ?_, ⟨φ, hφ⟩⟩⟩
  rw [← hφ]
  exact hg.memductanceMat_pos φ k l

/-- Every `memductanceMat g φ` on a crossbar memristor array belongs to `desiredMemductances g`. -/
theorem memductanceMat_mem_desiredMemductances (hg : IsCrossbarMemristorArray g β)
    (φ : Fin n × Fin m → ℝ) :
    memductanceMat g φ ∈ desiredMemductances g :=
  (mem_desiredMemductances_iff_of_array hg).mpr ⟨φ, rfl⟩

/-- The initial memductance matrix `memductanceMat g φ₀` always lies in
`reachableMemductances g φ₀`. -/
theorem memductanceMat_mem_reachableMemductances (hg : IsCrossbarMemristorArray g β)
    (φ₀ : Fin n × Fin m → ℝ) :
    memductanceMat g φ₀ ∈ reachableMemductances g φ₀ :=
  ⟨fun k l ↦ hg.memductanceMat_pos φ₀ k l, φ₀, by rw [sub_self]; exact Submodule.zero_mem _, rfl⟩

end ArraySets

section DynamicalCharacterization

/-- Any crossbar array trajectory with all switches closed (`S = 1`) keeps the net flux change
`φ T - φ 0` inside `LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin`. -/
theorem isCrossbarSolution_one_flux_sub_mem_range {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ} {J : ℝ → Fin n ⊕ Fin m → ℝ}
    (h : IsCrossbarSolution g T (fun _ ↦ 1) P φ J) :
    φ T - φ 0 ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : φ T - φ 0 = 0 := by ext ⟨_, k⟩; exact k.elim0
    rw [hzero]; exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : φ T - φ 0 = 0 := by ext ⟨l, _⟩; exact l.elim0
    rw [hzero]; exact Submodule.zero_mem _
  have hT : T ∈ Set.Icc 0 T := ⟨h.1, le_rfl⟩
  have hint : IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 T := by
    simpa only [Matrix.one_mulVec] using isCrossbarSolution_intervalIntegrable h hT
  have hflux : φ T - φ 0 = ∫ u in (0 : ℝ)..T, (crossbarIncidence m n)ᵀ *ᵥ P u := by
    have hEq := isCrossbarSolution_flux_eq h hT
    simp only [Matrix.one_mulVec] at hEq
    rw [hEq, add_sub_cancel_left]
  let l₀ : Fin n := ⟨0, hn⟩
  let k₀ : Fin m := ⟨0, hm⟩
  let f : Fin n × Fin m → ℝ → ℝ := fun lk u ↦ ((crossbarIncidence m n)ᵀ *ᵥ P u) lk
  have hf_int : ∀ lk, IntervalIntegrable (f lk) MeasureTheory.volume 0 T := fun lk ↦
    let L : (Fin n × Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) lk
    ⟨L.integrable_comp hint.1, L.integrable_comp hint.2⟩
  refine ⟨Sum.elim (fun l ↦ ∫ u in (0 : ℝ)..T, f (l, k₀) u)
      (fun k ↦ ∫ u in (0 : ℝ)..T, (f (l₀, k₀) u - f (l₀, k) u)), ?_⟩
  ext ⟨l, k⟩
  rw [Matrix.mulVecLin_apply, crossbarIncidence_transpose_mulVec, Sum.elim_inl, Sum.elim_inr]
  dsimp only
  have hcoord : (φ T - φ 0) (l, k) = ∫ u in (0 : ℝ)..T, f (l, k) u := by
    rw [hflux]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (l, k)) hint).symm
  have hpt : ∀ u : ℝ, f (l, k) u = f (l, k₀) u - (f (l₀, k₀) u - f (l₀, k) u) := fun u ↦ by
    simp only [f, crossbarIncidence_transpose_mulVec]
    ring
  rw [hcoord, ← intervalIntegral.integral_sub (hf_int (l, k₀))
    ((hf_int (l₀, k₀)).sub (hf_int (l₀, k)))]
  exact intervalIntegral.integral_congr fun u _ ↦ (hpt u).symm

/-- On a crossbar memristor array, `X ∈ reachableMemductances g φ₀` holds if and only if `X`
is reached at some finite horizon `T ≥ 0` by a solution of the closed-switch dynamics starting
from `φ₀`. -/
theorem mem_reachableMemductances_iff_exists_isCrossbarSolution
    {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ} (hg : IsCrossbarMemristorArray g β)
    {φ₀ : Fin n × Fin m → ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ reachableMemductances g φ₀ ↔
      ∃ T ≥ 0, ∃ P φ J,
        IsCrossbarSolution g T (fun _ ↦ 1) P φ J ∧ φ 0 = φ₀ ∧ memductanceMat g (φ T) = X := by
  constructor
  · rintro ⟨_, φ₁, ⟨P₀, hP₀⟩, hX⟩
    refine ⟨1, zero_le_one, fun _ ↦ P₀, crossbarFlux (fun _ ↦ 1) (fun _ ↦ P₀) φ₀,
      crossbarCurrent g (fun _ ↦ 1) (fun _ ↦ P₀) φ₀, ?_, crossbarFlux_zero _ _ _, ?_⟩
    · exact isCrossbarSolution_crossbarFlux_of_integrable g zero_le_one _ _ _
        intervalIntegrable_const
    · have hflux1 : crossbarFlux (fun _ ↦ 1) (fun _ ↦ P₀) φ₀ 1 = φ₁ := by
        rw [crossbarFlux_def]
        simp only [Matrix.one_mulVec, intervalIntegral.integral_const, sub_zero, one_smul]
        rw [Matrix.mulVecLin_apply] at hP₀
        rw [hP₀, add_sub_cancel]
      rw [hflux1, hX]
  · rintro ⟨T, _, P, φ, J, hsol, rfl, rfl⟩
    refine ⟨fun k l ↦ hg.memductanceMat_pos (φ T) k l, φ T,
      isCrossbarSolution_one_flux_sub_mem_range hsol, rfl⟩

end DynamicalCharacterization

end MemductanceSets

/-! ### 2. Flux uniqueness on desired memductances -/

section FluxUniqueness
variable {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}

/-- On a crossbar memristor array, equal memductance matrices `X = Y` realized by `φ` and `θ`
arise from equal fluxes `φ = θ`. -/
theorem eq_flux_of_memductanceMat_eq (hg : IsCrossbarMemristorArray g β)
    {X Y : Matrix (Fin m) (Fin n) ℝ} {φ θ : Fin n × Fin m → ℝ}
    (hφ : memductanceMat g φ = X) (hθ : memductanceMat g θ = Y) (hXY : X = Y) :
    φ = θ := by
  have hsum_zero :
      ∑ k : Fin m, ∑ l : Fin n,
        (memductance (g k l) (φ (l, k)) - memductance (g k l) (θ (l, k))) *
          (φ (l, k) - θ (l, k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hkl : memductance (g k l) (φ (l, k)) = memductance (g k l) (θ (l, k)) := by
      rw [← memductanceMat_apply g φ k l, ← memductanceMat_apply g θ k l, hφ, hθ, hXY]
    simp [hkl]
  have hnonneg :
      ∀ k : Fin m, ∀ l : Fin n,
        0 ≤ (memductance (g k l) (φ (l, k)) - memductance (g k l) (θ (l, k))) *
          (φ (l, k) - θ (l, k)) := fun k l ↦ by
    rcases le_total (φ (l, k)) (θ (l, k)) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((hg.memductance_strictMono k l).monotone hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr ((hg.memductance_strictMono k l).monotone hle)) (sub_nonneg.mpr hle)
  have hterm_zero :
      ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ l ∈ (Finset.univ : Finset (Fin n)),
        (memductance (g k l) (φ (l, k)) - memductance (g k l) (θ (l, k))) *
          (φ (l, k) - θ (l, k)) = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ hnonneg k l).mp hsum_zero
    intro k hk l hl
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hnonneg k l').mp (hrow k hk) l hl
  ext ⟨l, k⟩
  by_contra hne
  have hpos :
      0 < (memductance (g k l) (φ (l, k)) - memductance (g k l) (θ (l, k))) *
        (φ (l, k) - θ (l, k)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (hg.memductance_strictMono k l hlt)) (sub_neg.mpr hlt)
    · exact mul_pos
        (sub_pos.mpr (hg.memductance_strictMono k l hgt)) (sub_pos.mpr hgt)
  exact hpos.ne' (hterm_zero k (Finset.mem_univ k) l (Finset.mem_univ l))

/-- Every desired memductance matrix `X ∈ desiredMemductances g` on a crossbar memristor array
is realized by a unique flux vector `φ : Fin n × Fin m → ℝ`. -/
theorem existsUnique_flux_of_mem_desiredMemductances (hg : IsCrossbarMemristorArray g β)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ desiredMemductances g) :
    ∃! φ : Fin n × Fin m → ℝ, memductanceMat g φ = X := by
  obtain ⟨φ, hφ⟩ := hX.2
  exact ⟨φ, hφ, fun θ hθ ↦ eq_flux_of_memductanceMat_eq hg hθ hφ rfl⟩

end FluxUniqueness

/-! ### 3. Strict inclusion when `m ≥ 2` and `n ≥ 2` -/

section ProperSubset
variable {m n : ℕ}

/-- For vectors `w : Fin n → ℝ` and `v : Fin m → ℝ` with zero coordinate sums, the rank-one
tensor `lk ↦ w lk.1 * v lk.2` lies in the right kernel of `crossbarIncidence m n`. -/
theorem crossbarIncidence_mulVec_prod_eq_zero {w : Fin n → ℝ} {v : Fin m → ℝ}
    (hw : ∑ l : Fin n, w l = 0) (hv : ∑ k : Fin m, v k = 0) :
    crossbarIncidence m n *ᵥ (fun lk : Fin n × Fin m ↦ w lk.1 * v lk.2) = 0 := by
  ext i
  rcases i with l | k
  · simp [← Finset.mul_sum, hv]
  · simp [← Finset.sum_mul, hw]

/-- Dual left-kernel form: if `w : Fin n → ℝ` and `v : Fin m → ℝ` both sum to `0`, then
`lk ↦ w lk.1 * v lk.2` annihilates `(crossbarIncidence m n)ᵀ` on the left. -/
theorem vecMul_crossbarIncidence_transpose_prod_eq_zero {w : Fin n → ℝ} {v : Fin m → ℝ}
    (hw : ∑ l : Fin n, w l = 0) (hv : ∑ k : Fin m, v k = 0) :
    (fun lk : Fin n × Fin m ↦ w lk.1 * v lk.2) ᵥ* (crossbarIncidence m n)ᵀ = 0 := by
  rw [Matrix.vecMul_transpose]
  exact crossbarIncidence_mulVec_prod_eq_zero hw hv

/-- Any rank-one tensor `lk ↦ w lk.1 * v lk.2` with zero-sum factors is orthogonal to
`LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin`. -/
theorem dotProduct_eq_zero_of_mem_range_crossbarIncidence_transpose
    {w : Fin n → ℝ} {v : Fin m → ℝ} (hw : ∑ l : Fin n, w l = 0) (hv : ∑ k : Fin m, v k = 0)
    {y : Fin n × Fin m → ℝ}
    (hy : y ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin) :
    (fun lk : Fin n × Fin m ↦ w lk.1 * v lk.2) ⬝ᵥ y = 0 := by
  obtain ⟨P, rfl⟩ := hy
  rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
    vecMul_crossbarIncidence_transpose_prod_eq_zero hw hv, zero_dotProduct]

/-- Explicit alternating rank-one vector `w ⊗ v` supported on `{0, 1} × {0, 1}` whose row and
column sums vanish whenever `2 ≤ m` and `2 ≤ n`. -/
def nonReachableDelta (m n : ℕ) (lk : Fin n × Fin m) : ℝ :=
  (if lk.1.val = 0 then (1 : ℝ) else if lk.1.val = 1 then -1 else 0) *
    (if lk.2.val = 0 then (1 : ℝ) else if lk.2.val = 1 then -1 else 0)

theorem nonReachableDelta_def (m n : ℕ) :
    nonReachableDelta m n = fun lk ↦
      (if lk.1.val = 0 then (1 : ℝ) else if lk.1.val = 1 then -1 else 0) *
        (if lk.2.val = 0 then (1 : ℝ) else if lk.2.val = 1 then -1 else 0) := rfl

@[simp, grind =]
theorem nonReachableDelta_apply (m n : ℕ) (lk : Fin n × Fin m) :
    nonReachableDelta m n lk =
      (if lk.1.val = 0 then (1 : ℝ) else if lk.1.val = 1 then -1 else 0) *
        (if lk.2.val = 0 then (1 : ℝ) else if lk.2.val = 1 then -1 else 0) := rfl

/-- Explicit flux perturbation `φ₀ + nonReachableDelta m n` that cannot be reached from `φ₀`
with all switches closed whenever `2 ≤ m` and `2 ≤ n`. -/
def nonReachableFlux (φ₀ : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  φ₀ + nonReachableDelta m n

theorem nonReachableFlux_def (φ₀ : Fin n × Fin m → ℝ) :
    nonReachableFlux φ₀ = φ₀ + nonReachableDelta m n := rfl

@[simp, grind =]
theorem nonReachableFlux_apply (φ₀ : Fin n × Fin m → ℝ) (lk : Fin n × Fin m) :
    nonReachableFlux φ₀ lk = φ₀ lk + nonReachableDelta m n lk := rfl

private lemma sum_altPair_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin k, (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0) = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

private lemma sum_altPair_sq_eq_two {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin k,
      (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0) *
        (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0) = 2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; norm_num

/-- Whenever `2 ≤ m` and `2 ≤ n`, `nonReachableFlux φ₀ - φ₀` lies outside
`LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin`. -/
theorem nonReachableFlux_sub_notMem_range (hm : 2 ≤ m) (hn : 2 ≤ n)
    (φ₀ : Fin n × Fin m → ℝ) :
    nonReachableFlux φ₀ - φ₀ ∉ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin := by
  intro hmem
  have hsub : nonReachableFlux φ₀ - φ₀ = nonReachableDelta m n := by
    rw [nonReachableFlux_def, add_sub_cancel_left]
  rw [hsub] at hmem
  have hdot_zero : nonReachableDelta m n ⬝ᵥ nonReachableDelta m n = 0 :=
    dotProduct_eq_zero_of_mem_range_crossbarIncidence_transpose
      (sum_altPair_eq_zero hn) (sum_altPair_eq_zero hm) hmem
  have hdot_four : nonReachableDelta m n ⬝ᵥ nonReachableDelta m n = 4 := by
    have hprod :
        nonReachableDelta m n ⬝ᵥ nonReachableDelta m n =
          (∑ l : Fin n,
            (if l.val = 0 then (1 : ℝ) else if l.val = 1 then -1 else 0) *
              (if l.val = 0 then (1 : ℝ) else if l.val = 1 then -1 else 0)) *
          (∑ k : Fin m,
            (if k.val = 0 then (1 : ℝ) else if k.val = 1 then -1 else 0) *
              (if k.val = 0 then (1 : ℝ) else if k.val = 1 then -1 else 0)) := by
      simp only [dotProduct, Fintype.sum_prod_type, nonReachableDelta_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod, sum_altPair_sq_eq_two hn, sum_altPair_sq_eq_two hm]
    norm_num
  linarith

/-- Whenever `2 ≤ m` and `2 ≤ n`, for every `φ₀` there exists a flux `φ` such that
`φ - φ₀ ∉ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin`. -/
theorem exists_notMem_range_crossbarIncidence_transpose (hm : 2 ≤ m) (hn : 2 ≤ n)
    (φ₀ : Fin n × Fin m → ℝ) :
    ∃ φ : Fin n × Fin m → ℝ,
      φ - φ₀ ∉ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin :=
  ⟨nonReachableFlux φ₀, nonReachableFlux_sub_notMem_range hm hn φ₀⟩

section ArrayProperSubset
variable {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}

/-- On a crossbar memristor array with `2 ≤ m` and `2 ≤ n`, the desired memductance matrix
`memductanceMat g (nonReachableFlux φ₀)` does not lie in `reachableMemductances g φ₀`. -/
theorem memductanceMat_nonReachableFlux_notMem_reachableMemductances
    (hg : IsCrossbarMemristorArray g β) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (φ₀ : Fin n × Fin m → ℝ) :
    memductanceMat g (nonReachableFlux φ₀) ∉ reachableMemductances g φ₀ := by
  intro ⟨_, φ, hrange, hφ⟩
  have hfeq : φ = nonReachableFlux φ₀ :=
    eq_flux_of_memductanceMat_eq hg hφ rfl rfl
  rw [hfeq] at hrange
  exact nonReachableFlux_sub_notMem_range hm hn φ₀ hrange

/-- For an `m × n` memristive crossbar array with `2 ≤ m`, `2 ≤ n`, and all switches closed,
the reachable memductance set is a strict subset of the desired memductance set. -/
theorem reachableMemductances_ssubset_desiredMemductances
    (hg : IsCrossbarMemristorArray g β) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances g φ₀ ⊂ desiredMemductances g := by
  refine ssubset_iff_subset_ne.mpr ⟨reachableMemductances_subset_desiredMemductances g φ₀, ?_⟩
  intro heq
  have hmem : memductanceMat g (nonReachableFlux φ₀) ∈ reachableMemductances g φ₀ := by
    rw [heq]
    exact memductanceMat_mem_desiredMemductances hg (nonReachableFlux φ₀)
  exact memductanceMat_nonReachableFlux_notMem_reachableMemductances hg hm hn φ₀ hmem

end ArrayProperSubset

end ProperSubset

/-! ### 4. Sharpness for `m = 1` and `n = 1` -/

section Sharpness
variable {m n : ℕ}

/-- When `m = 1`, `(crossbarIncidence m n)ᵀ.mulVecLin` is surjective onto `Fin n × Fin m → ℝ`. -/
theorem mem_range_crossbarIncidence_transpose_of_m_eq_one (hm : m = 1)
    (v : Fin n × Fin m → ℝ) :
    v ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin := by
  subst hm
  refine ⟨Sum.elim (fun l ↦ v (l, 0)) (fun _ ↦ 0), ?_⟩
  ext ⟨l, k⟩
  rw [Matrix.mulVecLin_apply, crossbarIncidence_transpose_mulVec, Sum.elim_inl, Sum.elim_inr,
    sub_zero, Fin.eq_zero k]

/-- When `n = 1`, `(crossbarIncidence m n)ᵀ.mulVecLin` is surjective onto `Fin n × Fin m → ℝ`. -/
theorem mem_range_crossbarIncidence_transpose_of_n_eq_one (hn : n = 1)
    (v : Fin n × Fin m → ℝ) :
    v ∈ LinearMap.range (crossbarIncidence m n)ᵀ.mulVecLin := by
  subst hn
  refine ⟨Sum.elim (fun _ ↦ 0) (fun k ↦ -v (0, k)), ?_⟩
  ext ⟨l, k⟩
  rw [Matrix.mulVecLin_apply, crossbarIncidence_transpose_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_sub, neg_neg, Fin.eq_zero l]

/-- Sharpness of `2 ≤ m`: when `m = 1`, all desired memductance matrices are reachable without
open switches (`reachableMemductances g φ₀ = desiredMemductances g`). -/
theorem reachableMemductances_eq_desiredMemductances_of_m_eq_one (hm : m = 1)
    (g : Fin m → Fin n → ℝ → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances g φ₀ = desiredMemductances g := by
  refine Set.Subset.antisymm (reachableMemductances_subset_desiredMemductances g φ₀) ?_
  intro X ⟨hpos, φ, hφ⟩
  exact ⟨hpos, φ, mem_range_crossbarIncidence_transpose_of_m_eq_one hm (φ - φ₀), hφ⟩

/-- Sharpness of `2 ≤ n`: when `n = 1`, all desired memductance matrices are reachable without
open switches (`reachableMemductances g φ₀ = desiredMemductances g`). -/
theorem reachableMemductances_eq_desiredMemductances_of_n_eq_one (hn : n = 1)
    (g : Fin m → Fin n → ℝ → ℝ) (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances g φ₀ = desiredMemductances g := by
  refine Set.Subset.antisymm (reachableMemductances_subset_desiredMemductances g φ₀) ?_
  intro X ⟨hpos, φ, hφ⟩
  exact ⟨hpos, φ, mem_range_crossbarIncidence_transpose_of_n_eq_one hn (φ - φ₀), hφ⟩

end Sharpness

/-! ### 5. Concrete non-degenerate realization -/

section ConcreteModel
variable {m n : ℕ}

/-- On a `sqrtAddCharge` crossbar array with entrywise positive scale matrix `A`, the desired
memductance set coincides with all entrywise positive `m × n` matrices. -/
theorem desiredMemductances_sqrtAddCharge (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ k l, 0 < A k l) :
    desiredMemductances (fun k l ↦ sqrtAddCharge (A k l)) =
      {X : Matrix (Fin m) (Fin n) ℝ | ∀ k l, 0 < X k l} := by
  ext X
  simp only [mem_desiredMemductances_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hX ↦ ⟨hX, exists_memductanceMat_sqrtAddCharge_eq A X hA hX⟩⟩

/-- Concrete non-vacuity check: on a `sqrtAddCharge` crossbar array with `2 ≤ m` and `2 ≤ n`,
`reachableMemductances` is a nonempty proper subset of `{X | ∀ k l, 0 < X k l}`. -/
theorem reachableMemductances_ssubset_pos_sqrtAddCharge (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ k l, 0 < A k l) (hm : 2 ≤ m) (hn : 2 ≤ n) (φ₀ : Fin n × Fin m → ℝ) :
    reachableMemductances (fun k l ↦ sqrtAddCharge (A k l)) φ₀ ⊂
      {X : Matrix (Fin m) (Fin n) ℝ | ∀ k l, 0 < X k l} := by
  rw [← desiredMemductances_sqrtAddCharge A hA]
  exact reachableMemductances_ssubset_desiredMemductances
    (sqrtAdd_isCrossbarMemristorArray A hA) hm hn φ₀

end ConcreteModel

end Papers.arxiv_2409_15136
