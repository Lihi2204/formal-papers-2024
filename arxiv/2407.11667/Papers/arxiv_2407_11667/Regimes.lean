module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-Radius Asymptotic Regimes and Concrete Polynomial Witnesses

This module defines the joint large-radius asymptotic limit `(N, c, R)_0 → ∞` (`(2.6)`) and all
walk and triangle scaling regimes used throughout `arXiv:2407.11667`, together with concrete
polynomial witness sequences proving that every regime is non-vacuously inhabited under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.11667».IsLargeRadiusLimit`,
  `Papers.«arxiv-2407.11667».IsDenseWalkRegime`,
  `Papers.«arxiv-2407.11667».IsDiluteWalkRegime`,
  `Papers.«arxiv-2407.11667».IsSparseWalkRegime`,
  `Papers.«arxiv-2407.11667».IsConstantConcSparseRegime`,
  `Papers.«arxiv-2407.11667».IsDenseTriangleRegime`,
  `Papers.«arxiv-2407.11667».IsDiluteTriangleRegime`,
  `Papers.«arxiv-2407.11667».IsSparseTriangleRegime`,
  `Papers.«arxiv-2407.11667».IsPoissonTriangleRegime`,
  `Papers.«arxiv-2407.11667».IsGaussianSparseTriangleRegime`,
  `Papers.«arxiv-2407.11667».IsFiniteDegreeTriangleRegime`.
- `Papers.«arxiv-2407.11667».exists_denseWalkRegime`,
  `Papers.«arxiv-2407.11667».exists_diluteWalkRegime`,
  `Papers.«arxiv-2407.11667».exists_sparseWalkRegime`,
  `Papers.«arxiv-2407.11667».exists_constantConcSparseRegime`,
  `Papers.«arxiv-2407.11667».exists_denseTriangleRegime`,
  `Papers.«arxiv-2407.11667».exists_diluteTriangleRegime`,
  `Papers.«arxiv-2407.11667».exists_sparseTriangleRegime`,
  `Papers.«arxiv-2407.11667».exists_poissonTriangleRegime`,
  `Papers.«arxiv-2407.11667».exists_gaussianSparseTriangleRegime`,
  `Papers.«arxiv-2407.11667».exists_finiteDegreeTriangleRegime`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 2, `(2.6)`, Theorems 2.1–2.3, Remark 1: `IsLargeRadiusLimit`, `IsDenseWalkRegime`,
  `IsDiluteWalkRegime`, `IsSparseWalkRegime`, `IsConstantConcSparseRegime`,
  `IsDenseTriangleRegime`, `IsDiluteTriangleRegime`, `IsSparseTriangleRegime`.
- Section 6, `(6.10)`, Theorem 6.2(iii), `(6.15)`: `IsPoissonTriangleRegime`,
  `IsGaussianSparseTriangleRegime`, `IsFiniteDegreeTriangleRegime`.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open Filter Topology

/-- The joint large-radius asymptotic limit `(N, c, R)_0 → ∞` of `(2.6)`: `N = 2n + 1 → ∞`,
`c → ∞`, `R → ∞`, `R / N → 0`, and `c / N → 0`. -/
def IsLargeRadiusLimit {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) : Prop :=
  Tendsto n l atTop ∧ Tendsto c l atTop ∧ Tendsto R l atTop ∧
    Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0) ∧
    Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0)

/-- Dense walk regime `(N, c, R)_0^{(1)} → ∞`: `IsLargeRadiusLimit` with `c R / N → ∞`. -/
def IsDenseWalkRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l atTop

/-- Dilute walk regime `(N, c, R)_0^{(2)} → ∞`: `IsLargeRadiusLimit` with `c R / N → s`. -/
def IsDiluteWalkRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) (s : ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s)

/-- Sparse walk regime `(N, c, R)_0^{(3)} → ∞`: `IsLargeRadiusLimit` with `c R / N → 0`. -/
def IsSparseWalkRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0)

/-- Constant-concentration sparse regime (Remark 1 of Section 2): `c` constant `> 0`, `n → ∞`,
`R → ∞`, `R / N → 0`. -/
def IsConstantConcSparseRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c₀ : ℝ) (R : ι → ℝ) :
    Prop :=
  0 < c₀ ∧ Tendsto n l atTop ∧ Tendsto R l atTop ∧
    Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0)

/-- Dense triangle regime `(N, c, R)_0^{(i)} → ∞`:
`IsLargeRadiusLimit` with `c^2 R / N^2 → ∞`. -/
def IsDenseTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l atTop

/-- Dilute triangle regime `(N, c, R)_0^{(ii)} → ∞`:
`IsLargeRadiusLimit` with `c^2 R / N^2 → s`. -/
def IsDiluteTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) (s : ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l (𝓝 s)

/-- Sparse triangle regime `(N, c, R)_0^{(iii)} → ∞`:
`IsLargeRadiusLimit` with `c^2 R / N^2 → 0`. -/
def IsSparseTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) : Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l (𝓝 0)

/-- Poisson / compound Poisson triangle threshold `(6.10)`: `c^2 R / N^2 → 0` and
`c^3 R^2 / N^2 → Λ`. -/
def IsPoissonTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) (Λ : ℝ) :
    Prop :=
  IsSparseTriangleRegime l n c R ∧
    Tendsto (fun i ↦ c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l (𝓝 Λ)

/-- Sparse Gaussian triangle regime (Theorem 6.2(iii)):
`c^2 R / N^2 → 0` and `c^3 R^2 / N^2 → ∞`. -/
def IsGaussianSparseTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) :
    Prop :=
  IsSparseTriangleRegime l n c R ∧
    Tendsto (fun i ↦ c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l atTop

/-- Finite-degree large-triangle regime `(6.15)`: `IsLargeRadiusLimit` with `c R / N → δ`. -/
def IsFiniteDegreeTriangleRegime {ι : Type*} (l : Filter ι) (n : ι → ℕ) (c R : ι → ℝ) (δ : ℝ) :
    Prop :=
  IsLargeRadiusLimit l n c R ∧
    Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 δ)

private lemma tendsto_pow_div_card_zero {a b m : ℕ} (hb : 0 < b) (hab : a < b * m) (A : ℝ) :
    Tendsto (fun k : ℕ ↦ A * (k : ℝ) ^ a / (Fintype.card (Vertex (k ^ b)) : ℝ) ^ m)
      atTop (𝓝 0) := by
  have hev : ∀ᶠ k : ℕ in atTop, A * (k : ℝ) ^ a / (Fintype.card (Vertex (k ^ b)) : ℝ) ^ m =
      A * ((k : ℝ) ^ (b * m - a))⁻¹ / (2 + ((k : ℝ) ^ b)⁻¹) ^ m := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (k : ℝ) ^ (b * m - a) * (k : ℝ) ^ a = (k : ℝ) ^ (b * m) := by
      rw [← pow_add, Nat.sub_add_cancel hab.le]
    rw [vertexCard_real, Nat.cast_pow]
    simp_rw [inv_eq_one_div]
    rw [add_div' _ _ _ (pow_ne_zero b hk0), div_pow, ← pow_mul]
    field_simp
    rw [← hpow]; ring
  rw [tendsto_congr' hev, show (0 : ℝ) = A * 0 / (2 + 0) ^ m by simp]
  exact (tendsto_const_nhds.mul ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hab)).comp
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop).div ((tendsto_const_nhds.add
      ((tendsto_pow_atTop hb.ne').comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).pow m)
    (by positivity)

private lemma tendsto_pow_div_card_atTop {a b m : ℕ} (hb : 0 < b) (hba : b * m < a) {A : ℝ}
    (hA : 0 < A) :
    Tendsto (fun k : ℕ ↦ A * (k : ℝ) ^ a / (Fintype.card (Vertex (k ^ b)) : ℝ) ^ m)
      atTop atTop := by
  have hev : ∀ᶠ k : ℕ in atTop, A * (k : ℝ) ^ a / (Fintype.card (Vertex (k ^ b)) : ℝ) ^ m =
      A * (k : ℝ) ^ (a - b * m) * ((2 + ((k : ℝ) ^ b)⁻¹) ^ m)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (k : ℝ) ^ (a - b * m) * (k : ℝ) ^ (b * m) = (k : ℝ) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hba.le]
    rw [vertexCard_real, Nat.cast_pow]
    simp_rw [inv_eq_one_div]
    rw [add_div' _ _ _ (pow_ne_zero b hk0), div_pow, ← pow_mul]
    field_simp
    exact hpow.symm
  rw [tendsto_congr' hev]
  exact (((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hba)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hA).atTop_mul_pos (by positivity)
    (((tendsto_const_nhds.add ((tendsto_pow_atTop hb.ne').comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).pow m).inv₀ (by positivity))

private lemma isLargeRadiusLimit_pow {b p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpb : p < b)
    (hqb : q < b) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsLargeRadiusLimit (atTop : Filter ℕ) (fun k ↦ k ^ b) (fun k ↦ A * (k : ℝ) ^ p)
      (fun k ↦ B * (k : ℝ) ^ q) :=
  ⟨tendsto_pow_atTop (by omega),
    ((tendsto_pow_atTop hp.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hA,
    ((tendsto_pow_atTop hq.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hB,
    (by simpa using tendsto_pow_div_card_zero (a := q) (b := b) (m := 1) (by omega) (by omega) B),
    (by simpa using tendsto_pow_div_card_zero (a := p) (b := b) (m := 1) (by omega) (by omega) A)⟩

/-- Concrete polynomial witness for `IsDenseWalkRegime`. -/
theorem exists_denseWalkRegime :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsDenseWalkRegime atTop n c R := by
  refine ⟨fun k ↦ k ^ 5, fun k ↦ (k : ℝ) ^ 3, fun k ↦ (k : ℝ) ^ 3, ?_, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 5) (p := 3) (q := 3) (by omega) (by omega)
      (by omega) (by omega) one_pos one_pos
  · simpa [← pow_add] using tendsto_pow_div_card_atTop (a := 6) (b := 5) (m := 1)
      (by omega) (by omega) one_pos

/-- Concrete polynomial witness for `IsDiluteWalkRegime` for every `s > 0`. -/
theorem exists_diluteWalkRegime {s : ℝ} (hs : 0 < s) :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsDiluteWalkRegime atTop n c R s := by
  refine ⟨fun k ↦ k ^ 4, fun k ↦ s * (Fintype.card (Vertex (k ^ 4)) : ℝ) / (k : ℝ),
    fun k ↦ (k : ℝ), ⟨tendsto_pow_atTop (by omega), ?_, tendsto_natCast_atTop_atTop, ?_, ?_⟩, ?_⟩
  · have h : ∀ᶠ k : ℕ in atTop, s * (Fintype.card (Vertex (k ^ 4)) : ℝ) / (k : ℝ) =
        s * (k : ℝ) ^ 3 * (2 + ((k : ℝ) ^ 4)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [vertexCard_real, Nat.cast_pow]; field_simp
    rw [tendsto_congr' h]
    exact (((tendsto_pow_atTop (by decide)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hs).atTop_mul_pos (by norm_num)
      (tendsto_const_nhds.add ((tendsto_pow_atTop (by decide)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  · simpa using tendsto_pow_div_card_zero (a := 1) (b := 4) (m := 1) (by omega) (by omega) 1
  · have h : ∀ᶠ k : ℕ in atTop,
        (s * (Fintype.card (Vertex (k ^ 4)) : ℝ) / (k : ℝ)) /
          (Fintype.card (Vertex (k ^ 4)) : ℝ) = s / (k : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      field_simp [vertexCard_ne_zero (k ^ 4)]
    rw [tendsto_congr' h]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [vertexCard_ne_zero (k ^ 4)]

/-- Concrete polynomial witness for `IsSparseWalkRegime`. -/
theorem exists_sparseWalkRegime :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsSparseWalkRegime atTop n c R := by
  refine ⟨fun k ↦ k ^ 4, fun k ↦ (k : ℝ), fun k ↦ (k : ℝ), ?_, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 4) (p := 1) (q := 1) (by omega) (by omega)
      (by omega) (by omega) one_pos one_pos
  · simpa [sq] using tendsto_pow_div_card_zero (a := 2) (b := 4) (m := 1)
      (by omega) (by omega) 1

/-- Concrete polynomial witness for `IsConstantConcSparseRegime` for every `c₀ > 0`. -/
theorem exists_constantConcSparseRegime {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (n : ℕ → ℕ) (R : ℕ → ℝ), IsConstantConcSparseRegime atTop n c₀ R := by
  refine ⟨fun k ↦ k ^ 2, fun k ↦ (k : ℝ), hc₀, tendsto_pow_atTop (by omega),
    tendsto_natCast_atTop_atTop, ?_⟩
  simpa using tendsto_pow_div_card_zero (a := 1) (b := 2) (m := 1) (by omega) (by omega) 1

/-- Concrete polynomial witness for `IsDenseTriangleRegime`. -/
theorem exists_denseTriangleRegime :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsDenseTriangleRegime atTop n c R := by
  refine ⟨fun k ↦ k ^ 6, fun k ↦ (k : ℝ) ^ 5, fun k ↦ (k : ℝ) ^ 3, ?_, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 6) (p := 5) (q := 3) (by omega) (by omega)
      (by omega) (by omega) one_pos one_pos
  · simpa [← pow_mul, ← pow_add] using tendsto_pow_div_card_atTop (a := 13) (b := 6) (m := 2)
      (by omega) (by omega) one_pos

/-- Concrete polynomial witness for `IsDiluteTriangleRegime` for every `s > 0`. -/
theorem exists_diluteTriangleRegime {s : ℝ} (hs : 0 < s) :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsDiluteTriangleRegime atTop n c R s := by
  refine ⟨fun k ↦ k ^ 5, fun k ↦ Real.sqrt s * (Fintype.card (Vertex (k ^ 5)) : ℝ) / (k : ℝ),
    fun k ↦ (k : ℝ) ^ 2, ⟨tendsto_pow_atTop (by omega), ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h : ∀ᶠ k : ℕ in atTop,
        Real.sqrt s * (Fintype.card (Vertex (k ^ 5)) : ℝ) / (k : ℝ) =
          Real.sqrt s * (k : ℝ) ^ 4 * (2 + ((k : ℝ) ^ 5)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [vertexCard_real, Nat.cast_pow]; field_simp
    rw [tendsto_congr' h]
    exact (((tendsto_pow_atTop (by decide)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (Real.sqrt_pos.mpr hs)).atTop_mul_pos
      (by norm_num) (tendsto_const_nhds.add ((tendsto_pow_atTop (by decide)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  · exact (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  · simpa using tendsto_pow_div_card_zero (a := 2) (b := 5) (m := 1) (by omega) (by omega) 1
  · have h : ∀ᶠ k : ℕ in atTop,
        (Real.sqrt s * (Fintype.card (Vertex (k ^ 5)) : ℝ) / (k : ℝ)) /
          (Fintype.card (Vertex (k ^ 5)) : ℝ) = Real.sqrt s / (k : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      field_simp [vertexCard_ne_zero (k ^ 5)]
    rw [tendsto_congr' h]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp [vertexCard_ne_zero (k ^ 5)]; rw [hsq]

/-- Concrete polynomial witness for `IsSparseTriangleRegime`. -/
theorem exists_sparseTriangleRegime :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsSparseTriangleRegime atTop n c R := by
  refine ⟨fun k ↦ k ^ 6, fun k ↦ (k : ℝ) ^ 3, fun k ↦ (k : ℝ) ^ 3, ?_, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 6) (p := 3) (q := 3) (by omega) (by omega)
      (by omega) (by omega) one_pos one_pos
  · simpa [← pow_mul, ← pow_add] using tendsto_pow_div_card_zero (a := 9) (b := 6) (m := 2)
      (by omega) (by omega) 1

/-- Concrete polynomial witness for `IsPoissonTriangleRegime` for every `Λ > 0`. -/
theorem exists_poissonTriangleRegime {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsPoissonTriangleRegime atTop n c R Λ := by
  let A : ℝ := (4 * Λ) ^ ((1 : ℝ) / 3)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hA3 : A ^ 3 = 4 * Λ := by
    rw [← Real.rpow_natCast A 3, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨fun k ↦ k ^ 6, fun k ↦ A * (k : ℝ) ^ 2, fun k ↦ (k : ℝ) ^ 3, ⟨?_, ?_⟩, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 6) (p := 2) (q := 3) (by omega) (by omega)
      (by omega) (by omega) hA one_pos
  · simpa [mul_pow, ← pow_mul, mul_assoc, ← pow_add] using
      tendsto_pow_div_card_zero (a := 7) (b := 6) (m := 2) (by omega) (by omega) (A ^ 2)
  · have h : ∀ᶠ k : ℕ in atTop,
        (A * (k : ℝ) ^ 2) ^ 3 * ((k : ℝ) ^ 3) ^ 2 / (Fintype.card (Vertex (k ^ 6)) : ℝ) ^ 2 =
          (4 * Λ) / (2 + ((k : ℝ) ^ 6)⁻¹) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [vertexCard_real, Nat.cast_pow, inv_eq_one_div, add_div' _ _ _ (pow_ne_zero 6 hk0),
        div_pow]
      field_simp; rw [hA3]
    have hlim : Tendsto (fun k : ℕ ↦ (4 * Λ) / (2 + ((k : ℝ) ^ 6)⁻¹) ^ 2)
        atTop (𝓝 ((4 * Λ) / (2 + 0) ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.add ((tendsto_pow_atTop (n := 6)
        (by decide)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).pow 2)
        (show (2 + 0 : ℝ) ^ 2 ≠ 0 by norm_num)
    rw [tendsto_congr' h]
    convert hlim using 2
    ring

/-- Concrete polynomial witness for `IsGaussianSparseTriangleRegime`. -/
theorem exists_gaussianSparseTriangleRegime :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsGaussianSparseTriangleRegime atTop n c R := by
  refine ⟨fun k ↦ k ^ 6, fun k ↦ (k : ℝ) ^ 2, fun k ↦ (k : ℝ) ^ 4, ⟨?_, ?_⟩, ?_⟩
  · simpa using isLargeRadiusLimit_pow (b := 6) (p := 2) (q := 4) (by omega) (by omega)
      (by omega) (by omega) one_pos one_pos
  · simpa [← pow_mul, ← pow_add] using tendsto_pow_div_card_zero (a := 8) (b := 6) (m := 2)
      (by omega) (by omega) 1
  · simpa [← pow_mul, ← pow_add] using tendsto_pow_div_card_atTop (a := 14) (b := 6) (m := 2)
      (by omega) (by omega) one_pos

/-- Concrete polynomial witness for `IsFiniteDegreeTriangleRegime` for every `δ > 0`. -/
theorem exists_finiteDegreeTriangleRegime {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ → ℕ) (c R : ℕ → ℝ), IsFiniteDegreeTriangleRegime atTop n c R δ :=
  exists_diluteWalkRegime hδ

end Papers.arxiv_2407_11667
