module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2404_07201.Recovery

import Mathlib.Data.Finset.Fold
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Interleaved Algebraic Geometry Codes from Virtual Projections and BMS Linear System

This module formalizes the interleaved-code formulation of virtual projections from Section 3.2
(`\label{S:interleaved_vp}`) and the algebraic Brown–Minder–Shokrollahi (BMS) linear system for
one-point algebraic geometry codes from Section 3.3 (`\label{s:decoding_interleaved}`) of
`arXiv:2404.07201v1`.

## Main declarations

- `Papers.«arxiv-2404.07201».interleavedCode`,
  `Papers.«arxiv-2404.07201».homogeneousInterleavedCode`,
  `Papers.«arxiv-2404.07201».interleavedAGCode`,
  `Papers.«arxiv-2404.07201».homogeneousInterleavedAGCode`: heterogeneous and homogeneous
  interleaved linear and algebraic geometry codes over `B`.
- `Papers.«arxiv-2404.07201».virtualProjArrayLinearMap`,
  `Papers.«arxiv-2404.07201».virtualProjArrayLinearMap_range_le_interleavedAGCode`,
  `Papers.«arxiv-2404.07201».homogeneousVirtualProjDivisor`,
  `Papers.«arxiv-2404.07201».virtualProjArrayLinearMap_range_le_homogeneousInterleavedAGCode`:
  the `m × n` array of virtual projection evaluations as a subcode of heterogeneous and
  homogeneous interleaved algebraic geometry codes.
- `Papers.«arxiv-2404.07201».bmsMatrixV`, `Papers.«arxiv-2404.07201».bmsMatrixW`,
  `Papers.«arxiv-2404.07201».bmsBlockW`, `Papers.«arxiv-2404.07201».bmsFullMatrix`:
  the BMS linear system matrix `A` for one-point codes `C_l(β P_∞)`, with generator-matrix
  span and linear independence `span_transpose_bmsMatrixV_eq_goppaEvalCode`,
  `linearIndependent_transpose_bmsMatrixV`, `span_transpose_bmsMatrixW_eq_goppaEvalCode`,
  and `linearIndependent_transpose_bmsMatrixW`.
- `Papers.«arxiv-2404.07201».mem_ker_bmsFullMatrix_iff`,
  `Papers.«arxiv-2404.07201».bms_unused_rows_eq_zero`,
  `Papers.«arxiv-2404.07201».exists_bms_true_solution`,
  `Papers.«arxiv-2404.07201».recover_of_bms_unique_ratio`: kernel characterization, vanishing
  on unused block rows, existence of a nonzero error-locator kernel vector up to `t'` errors,
  and deterministic recovery of `f` and `ev(f)` from `N_t / Λ = T_t(f)`.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`):
  - Subsection `\label{S:interleaved_vp}` (lines 480–536): `interleavedCode`,
    `homogeneousInterleavedCode`, `interleavedAGCode`, `homogeneousInterleavedAGCode`,
    `virtualProjArrayLinearMap_range_le_interleavedAGCode`, `homogeneousVirtualProjDivisor`,
    `virtualProjArrayLinearMap_range_le_homogeneousInterleavedAGCode`.
  - Subsection `\label{s:decoding_interleaved}` (lines 552–599): `bmsMatrixV`, `bmsMatrixW`,
    `bmsBlockW`, `bmsFullMatrix`, `mem_ker_bmsFullMatrix_iff`, `bms_unused_rows_eq_zero`,
    `exists_bms_true_solution`, `recover_of_bms_unique_ratio`.
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section InterleavedCodes

/-- Heterogeneous interleaved linear code `IC(C_1, ..., C_m)` whose `t`-th row lies in `C t`. -/
def interleavedCode {B ι : Type*} [Semiring B] {m : ℕ}
    (C : Fin m → LinearCode B ι) : Submodule B (Fin m → ι → B) :=
  Submodule.pi Set.univ C

theorem interleavedCode_def {B ι : Type*} [Semiring B] {m : ℕ}
    (C : Fin m → LinearCode B ι) :
    interleavedCode C = Submodule.pi Set.univ C := by
  rfl

@[simp, grind =]
theorem mem_interleavedCode_iff {B ι : Type*} [Semiring B] {m : ℕ}
    {C : Fin m → LinearCode B ι} {x : Fin m → ι → B} :
    x ∈ interleavedCode C ↔ ∀ t : Fin m, x t ∈ C t := by
  simp [interleavedCode_def, Submodule.mem_pi]

theorem interleavedCode_mono {B ι : Type*} [Semiring B] {m : ℕ}
    {C₁ C₂ : Fin m → LinearCode B ι} (h : ∀ t : Fin m, C₁ t ≤ C₂ t) :
    interleavedCode C₁ ≤ interleavedCode C₂ := by
  intro x hx
  rw [mem_interleavedCode_iff] at hx ⊢
  exact fun t ↦ h t (hx t)

/-- Homogeneous interleaved linear code `IC(C, m)` of depth `m` over `C`. -/
def homogeneousInterleavedCode {B ι : Type*} [Semiring B]
    (C : LinearCode B ι) (m : ℕ) : Submodule B (Fin m → ι → B) :=
  interleavedCode (fun _ : Fin m ↦ C)

theorem homogeneousInterleavedCode_def {B ι : Type*} [Semiring B]
    (C : LinearCode B ι) (m : ℕ) :
    homogeneousInterleavedCode C m = interleavedCode (fun _ : Fin m ↦ C) := by
  rfl

@[simp, grind =]
theorem mem_homogeneousInterleavedCode_iff {B ι : Type*} [Semiring B]
    {C : LinearCode B ι} {m : ℕ} {x : Fin m → ι → B} :
    x ∈ homogeneousInterleavedCode C m ↔ ∀ t : Fin m, x t ∈ C := by
  simp [homogeneousInterleavedCode_def]

/-- Heterogeneous interleaved algebraic geometry code `IC(D, G_1, ..., G_m)`. -/
noncomputable def interleavedAGCode {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) {m : ℕ}
    {G : Fin m → Divisor B K} (hG : ∀ t j, (G t).coeff (P j) = 0) :
    Submodule B (Fin m → ι → B) :=
  interleavedCode (fun t ↦ Divisor.goppaEvalCode hP (hG t))

theorem interleavedAGCode_def {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) {m : ℕ}
    {G : Fin m → Divisor B K} (hG : ∀ t j, (G t).coeff (P j) = 0) :
    interleavedAGCode hP hG = interleavedCode (fun t ↦ Divisor.goppaEvalCode hP (hG t)) := by
  rfl

@[simp, grind =]
theorem mem_interleavedAGCode_iff {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} {hP : ∀ j, (P j).degree = 1} {m : ℕ}
    {G : Fin m → Divisor B K} {hG : ∀ t j, (G t).coeff (P j) = 0} {x : Fin m → ι → B} :
    x ∈ interleavedAGCode hP hG ↔ ∀ t : Fin m, x t ∈ Divisor.goppaEvalCode hP (hG t) := by
  simp [interleavedAGCode_def]

/-- Homogeneous interleaved algebraic geometry code `IC(D, G, m)`. -/
noncomputable def homogeneousInterleavedAGCode {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (m : ℕ) :
    Submodule B (Fin m → ι → B) :=
  homogeneousInterleavedCode (Divisor.goppaEvalCode hP hG) m

theorem homogeneousInterleavedAGCode_def {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (m : ℕ) :
    homogeneousInterleavedAGCode hP hG m =
      homogeneousInterleavedCode (Divisor.goppaEvalCode hP hG) m := by
  rfl

@[simp, grind =]
theorem mem_homogeneousInterleavedAGCode_iff {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    {P : ι → Place B K} {hP : ∀ j, (P j).degree = 1}
    {G : Divisor B K} {hG : ∀ j, G.coeff (P j) = 0} {m : ℕ} {x : Fin m → ι → B} :
    x ∈ homogeneousInterleavedAGCode hP hG m ↔
      ∀ t : Fin m, x t ∈ Divisor.goppaEvalCode hP hG := by
  simp [homogeneousInterleavedAGCode_def]

theorem homogeneousInterleavedAGCode_eq_interleavedAGCode {B K ι : Type*} [Field B] [Field K]
    [Algebra B K] {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (m : ℕ) :
    homogeneousInterleavedAGCode hP hG m = interleavedAGCode hP (fun _ ↦ hG) := by
  rfl

section VirtualProjArray

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- The `B`-linear map sending `f ∈ L_l(G)` to the `m × n` array whose `t`-th row is the
evaluation vector `ev(T_t(f))`. -/
noncomputable def virtualProjArrayLinearMap
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t j, p t ∈ (P j).integers) :
    riemannRochSpace (Divisor.conorm F K_l G) →ₗ[B] (Fin m → ι → B) :=
  LinearMap.pi fun t ↦ virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t)

theorem virtualProjArrayLinearMap_def
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t j, p t ∈ (P j).integers) :
    virtualProjArrayLinearMap hexK hcc hK hP hG hm ζ p hpP =
      LinearMap.pi fun t ↦ virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) := by
  rfl

@[simp, grind =]
theorem virtualProjArrayLinearMap_apply
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t j, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (t : Fin m) :
    virtualProjArrayLinearMap hexK hcc hK hP hG hm ζ p hpP f t =
      virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) f := by
  rw [virtualProjArrayLinearMap_def, LinearMap.pi_apply]

/-- `virtualProjDivisor hK G l m p` avoids any place `Q` where `G` vanishes and `p` is regular. -/
theorem coeff_virtualProjDivisor_of_mem_integers (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} {p : K} {Q : Place B K}
    (hG : G.coeff Q = 0) (hpQ : p ∈ Q.integers) :
    (virtualProjDivisor hK G l m p).coeff Q = 0 := by
  have hp_pole : (poleDivisor hK p).coeff Q = 0 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [coeff_poleDivisor hK hp0, max_eq_right_iff, neg_nonpos]
      exact (Q.mem_integers_iff_ord_nonneg).mp hpQ
  rw [virtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, hG, hp_pole,
    mul_zero, add_zero]

/-- Heterogeneous subcode inclusion (lines 511–522): the virtual projection arrays of `L_l(G)`
form a subcode of `IC(D, G_1, ..., G_m)` with `G_t = G + (l - m)(p_t)_∞`. -/
theorem virtualProjArrayLinearMap_range_le_interleavedAGCode
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t j, p t ∈ (P j).integers) :
    LinearMap.range (virtualProjArrayLinearMap hexK hcc hK hP hG hm ζ p hpP) ≤
      interleavedAGCode hP (G := fun t ↦ virtualProjDivisor hK G l m (p t))
        (fun t j ↦ coeff_virtualProjDivisor_of_mem_integers hK (hG j) (hpP t j)) := by
  rintro x ⟨f, rfl⟩
  rw [mem_interleavedAGCode_iff]
  intro t
  have hmem : virtualProjArrayLinearMap hexK hcc hK hP hG hm ζ p hpP f t ∈
      virtualProjection hexK hcc hK hP hG hm ζ p t (hpP t) := by
    rw [virtualProjArrayLinearMap_apply, mem_virtualProjection_iff]
    exact ⟨f, rfl⟩
  exact virtualProjection_le_goppaEvalCode hexK hcc hK hP hG hm ζ p t (hpP t) hmem

end VirtualProjArray

section HomogeneousDivisor

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- Repaired homogeneous ambient divisor `G + (l - m) sup_{t} (p_t)_∞` containing all virtual
projections `T_t(f)` for `f ∈ L_l(G)` (defined via `Finset.fold max 0` so `m = 0` is total). -/
noncomputable def homogeneousVirtualProjDivisor (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) : Divisor B K :=
  G + ((l - m : ℕ) : ℤ) •
    Finset.univ.fold max (0 : Divisor B K) (fun t : Fin m ↦ poleDivisor hK (p t))

theorem homogeneousVirtualProjDivisor_def (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) :
    homogeneousVirtualProjDivisor hK G l m p =
      G + ((l - m : ℕ) : ℤ) •
        Finset.univ.fold max (0 : Divisor B K) (fun t : Fin m ↦ poleDivisor hK (p t)) := by
  rfl

private theorem coeff_fold_max_poleDivisor (hK : IsFunctionField B K) {m : ℕ}
    (p : Fin m → K) (Q : Place B K) :
    (Finset.univ.fold max (0 : Divisor B K) (fun t : Fin m ↦ poleDivisor hK (p t))).coeff Q =
      Finset.univ.fold max (0 : ℤ) (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) :=
  (Finset.fold_hom (α := Fin m) (β := Divisor B K) (γ := ℤ) (op := max) (op' := max)
    (m := fun D ↦ D.coeff Q) (f := fun t ↦ poleDivisor hK (p t)) (b := 0) (s := Finset.univ)
    (fun x y ↦ WeilDivisor.coeff_sup x y Q)).symm

private theorem fold_max_poleDivisor_coeff_eq_sup'_of_nonempty (hK : IsFunctionField B K)
    {m : ℕ} (H : (Finset.univ : Finset (Fin m)).Nonempty) (p : Fin m → K) (Q : Place B K) :
    Finset.univ.fold max (0 : ℤ) (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) =
      Finset.univ.sup' H (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    obtain ⟨t₀, ht₀⟩ := H
    refine ⟨?_, fun t ht ↦ Finset.le_sup' (fun s ↦ (poleDivisor hK (p s)).coeff Q) ht⟩
    exact (WeilDivisor.coeff_nonneg (poleDivisor_nonneg hK (p t₀)) Q).trans
      (Finset.le_sup' (fun s ↦ (poleDivisor hK (p s)).coeff Q) ht₀)
  · rw [Finset.sup'_le_iff]
    intro t ht
    rw [Finset.le_fold_max]
    exact Or.inr ⟨t, ht, le_rfl⟩

/-- For `m > 0`, the fold over `0` agrees with `Finset.univ.sup'` over `poleDivisor hK (p t)`. -/
theorem homogeneousVirtualProjDivisor_eq_add_zsmul_sup' (hK : IsFunctionField B K)
    (G : Divisor B K) (l : ℕ) {m : ℕ} (H : (Finset.univ : Finset (Fin m)).Nonempty)
    (p : Fin m → K) :
    homogeneousVirtualProjDivisor hK G l m p =
      G + ((l - m : ℕ) : ℤ) • Finset.univ.sup' H (fun t : Fin m ↦ poleDivisor hK (p t)) := by
  rw [homogeneousVirtualProjDivisor_def]
  congr 2
  apply WeilDivisor.ext
  intro Q
  rw [coeff_fold_max_poleDivisor, fold_max_poleDivisor_coeff_eq_sup'_of_nonempty hK H]
  exact (Finset.apply_sup'_eq_sup'_comp H (fun D : Divisor B K ↦ D.coeff Q)
    (fun x y ↦ WeilDivisor.coeff_sup x y Q) (f := fun t : Fin m ↦ poleDivisor hK (p t))).symm

/-- Each heterogeneous divisor `G + (l - m)(p_t)_∞` is bounded above by the homogeneous divisor
`G + (l - m) sup_s (p_s)_∞`. -/
theorem virtualProjDivisor_le_homogeneousVirtualProjDivisor (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) (t : Fin m) :
    virtualProjDivisor hK G l m (p t) ≤ homogeneousVirtualProjDivisor hK G l m p := by
  rw [virtualProjDivisor_def, homogeneousVirtualProjDivisor_def]
  refine add_le_add_right ?_ G
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul, coeff_fold_max_poleDivisor]
  refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg (l - m))
  rw [Finset.le_fold_max]
  exact Or.inr ⟨t, Finset.mem_univ t, le_rfl⟩

/-- Coefficient formula for `homogeneousVirtualProjDivisor` at an arbitrary place `Q`. -/
theorem coeff_homogeneousVirtualProjDivisor (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) (Q : Place B K) :
    (homogeneousVirtualProjDivisor hK G l m p).coeff Q =
      G.coeff Q + ((l - m : ℕ) : ℤ) *
        (Finset.univ.sup (fun t : Fin m ↦ ((poleDivisor hK (p t)).coeff Q).toNat) : ℕ) := by
  rw [homogeneousVirtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    coeff_fold_max_poleDivisor]
  congr 2
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨Int.natCast_nonneg _, fun t ht ↦ ?_⟩
    have hnn := WeilDivisor.coeff_nonneg (poleDivisor_nonneg hK (p t)) Q
    have hle : ((poleDivisor hK (p t)).coeff Q).toNat ≤
        Finset.univ.sup (fun s : Fin m ↦ ((poleDivisor hK (p s)).coeff Q).toNat) :=
      Finset.le_sup (f := fun s : Fin m ↦ ((poleDivisor hK (p s)).coeff Q).toNat) ht
    have hcast : (((poleDivisor hK (p t)).coeff Q).toNat : ℤ) = (poleDivisor hK (p t)).coeff Q :=
      Int.toNat_of_nonneg hnn
    have hleZ : (((poleDivisor hK (p t)).coeff Q).toNat : ℤ) ≤
        ((Finset.univ.sup (fun s : Fin m ↦ ((poleDivisor hK (p s)).coeff Q).toNat) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hle
    omega
  · have hnat : Finset.univ.sup (fun t : Fin m ↦ ((poleDivisor hK (p t)).coeff Q).toNat) ≤
        (Finset.univ.fold max (0 : ℤ)
          (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q)).toNat := by
      rw [Finset.sup_le_iff]
      intro t ht
      have hle : (poleDivisor hK (p t)).coeff Q ≤
          Finset.univ.fold max (0 : ℤ) (fun s : Fin m ↦ (poleDivisor hK (p s)).coeff Q) := by
        rw [Finset.le_fold_max]
        exact Or.inr ⟨t, ht, le_rfl⟩
      exact Int.toNat_le_toNat hle
    have h0 : (0 : ℤ) ≤
        Finset.univ.fold max (0 : ℤ) (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) := by
      rw [Finset.le_fold_max]
      exact Or.inl le_rfl
    have hcast : ((Finset.univ.fold max (0 : ℤ)
        (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q)).toNat : ℤ) =
        Finset.univ.fold max (0 : ℤ) (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) :=
      Int.toNat_of_nonneg h0
    have hleZ := Int.ofNat_le.mpr hnat
    omega

/-- Outside `⋃ t, supp (p_t)_∞`, `homogeneousVirtualProjDivisor` has coefficient `G.coeff Q`. -/
theorem coeff_homogeneousVirtualProjDivisor_of_notMem_iUnion (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) {Q : Place B K}
    (hQ : Q ∉ ⋃ t : Fin m, ((poleDivisor hK (p t)).support : Set (Place B K))) :
    (homogeneousVirtualProjDivisor hK G l m p).coeff Q = G.coeff Q := by
  rw [homogeneousVirtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    coeff_fold_max_poleDivisor]
  have hzero : ∀ t : Fin m, (poleDivisor hK (p t)).coeff Q = 0 := by
    intro t
    by_contra hne
    exact hQ (Set.mem_iUnion.mpr ⟨t, WeilDivisor.mem_support_iff.mpr hne⟩)
  have hfold :
      Finset.univ.fold max (0 : ℤ) (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.fold_max_le]
      exact ⟨le_rfl, fun t _ ↦ (hzero t).le⟩
    · rw [Finset.le_fold_max]
      exact Or.inl le_rfl
  rw [hfold, mul_zero, add_zero]

/-- Inside `⋃ t, supp (p_t)_∞`, `homogeneousVirtualProjDivisor` adds
`(l - m) sup_t (p_t)_∞(Q)`. -/
theorem coeff_homogeneousVirtualProjDivisor_of_mem_iUnion (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : Fin m → K) {Q : Place B K}
    (hQ : Q ∈ ⋃ t : Fin m, ((poleDivisor hK (p t)).support : Set (Place B K))) :
    (homogeneousVirtualProjDivisor hK G l m p).coeff Q =
      G.coeff Q + ((l - m : ℕ) : ℤ) *
        Finset.univ.sup'
          (by obtain ⟨t, _⟩ := Set.mem_iUnion.mp hQ; exact ⟨t, Finset.mem_univ t⟩)
          (fun t : Fin m ↦ (poleDivisor hK (p t)).coeff Q) := by
  obtain ⟨t₀, _⟩ := Set.mem_iUnion.mp hQ
  have H : (Finset.univ : Finset (Fin m)).Nonempty := ⟨t₀, Finset.mem_univ t₀⟩
  rw [homogeneousVirtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    coeff_fold_max_poleDivisor, fold_max_poleDivisor_coeff_eq_sup'_of_nonempty hK H]

/-- Regularity at `Q`: if `G.coeff Q = 0` and every `p t` is regular at `Q`, then
`homogeneousVirtualProjDivisor` vanishes at `Q`. -/
theorem coeff_homogeneousVirtualProjDivisor_of_mem_integers (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} {p : Fin m → K} {Q : Place B K}
    (hG : G.coeff Q = 0) (hpQ : ∀ t : Fin m, p t ∈ Q.integers) :
    (homogeneousVirtualProjDivisor hK G l m p).coeff Q = 0 := by
  refine (coeff_homogeneousVirtualProjDivisor_of_notMem_iUnion hK G l m p ?_).trans hG
  intro hmem
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hmem
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff] at ht
  apply ht
  by_cases hpt0 : p t = 0
  · simp [hpt0]
  · rw [coeff_poleDivisor hK hpt0, max_eq_right_iff, neg_nonpos]
    exact (Q.mem_integers_iff_ord_nonneg).mp (hpQ t)

/-- Monotonicity of Goppa evaluation codes with respect to the divisor `G`. -/
theorem goppaEvalCode_mono {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G₁ G₂ : Divisor B K} (hG₁ : ∀ j, G₁.coeff (P j) = 0) (hG₂ : ∀ j, G₂.coeff (P j) = 0)
    (hle : G₁ ≤ G₂) :
    Divisor.goppaEvalCode hP hG₁ ≤ Divisor.goppaEvalCode hP hG₂ := by
  rintro c hc
  rw [Divisor.mem_goppaEvalCode_iff] at hc ⊢
  obtain ⟨f, rfl⟩ := hc
  refine ⟨⟨f.1, riemannRochSpace_mono hle f.2⟩, funext fun j ↦ ?_⟩
  rw [Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply]

/-- Homogeneous subcode inclusion (lines 523–534): the virtual projection arrays of `L_l(G)`
form a subcode of `IC(D, G + (l - m) sup_t (p_t)_∞, m)`. -/
theorem virtualProjArrayLinearMap_range_le_homogeneousInterleavedAGCode
    {F K_l ι : Type*} [Field F] [Field K_l]
    [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t j, p t ∈ (P j).integers) :
    LinearMap.range (virtualProjArrayLinearMap hexK hcc hK hP hG hm ζ p hpP) ≤
      homogeneousInterleavedAGCode hP
        (G := homogeneousVirtualProjDivisor hK G l m p)
        (fun j ↦ coeff_homogeneousVirtualProjDivisor_of_mem_integers hK (hG j)
          (fun t ↦ hpP t j)) m := by
  refine (virtualProjArrayLinearMap_range_le_interleavedAGCode hexK hcc hK hP hG hm ζ p hpP).trans
    ?_
  rw [homogeneousInterleavedAGCode_eq_interleavedAGCode]
  exact interleavedCode_mono fun t ↦ goppaEvalCode_mono hP _ _
    (virtualProjDivisor_le_homogeneousVirtualProjDivisor hK G l m p t)

end HomogeneousDivisor

end InterleavedCodes

section BMSLinearSystem

/-- A one-point divisor `n • P_inf` vanishes at every place `P ≠ P_inf`. -/
private theorem coeff_zsmul_ofPoint_eq_zero_of_ne {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P Q : Place B K} (hPQ : P ≠ Q) (n : ℤ) :
    (n • WeilDivisor.ofPoint Q).coeff P = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]

section BMSMatrices

variable {B K ι : Type*} [Field B] [Field K] [Algebra B K]

/-- The evaluation matrix `V ∈ B^{n × s}` of a `B`-basis `bN` of `L((g + t' + α) P_∞)`. -/
noncomputable def bmsMatrixV {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' α s : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    Matrix ι (Fin s) B :=
  Matrix.of fun j c ↦ (P j).evalAtRational (hP j)
    ⟨(bN c : K), Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bN c).2⟩

theorem bmsMatrixV_def {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' α s : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    bmsMatrixV hP hPne bN = Matrix.of fun j c ↦ (P j).evalAtRational (hP j)
      ⟨(bN c : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
        (bN c).2⟩ := by
  rfl

@[simp, grind =]
theorem bmsMatrixV_apply {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' α s : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (j : ι) (c : Fin s) :
    bmsMatrixV hP hPne bN j c = (P j).evalAtRational (hP j)
      ⟨(bN c : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
        (bN c).2⟩ := by
  rfl

/-- The rows of `V^T` span `C((g + t' + α) P_∞)` (line 574). -/
theorem span_transpose_bmsMatrixV_eq_goppaEvalCode {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' α s : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    Submodule.span B (Set.range (Matrix.transpose (bmsMatrixV hP hPne bN))) =
      Divisor.goppaEvalCode hP
        (G := ((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]) := by
  let ev := Divisor.goppaEvalLinearMap hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' + α : ℕ) : ℤ))
  have hcol : Set.range (Matrix.transpose (bmsMatrixV hP hPne bN)) = ev '' Set.range bN := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨bN c, ⟨c, rfl⟩, funext fun j ↦ ?_⟩
      rw [Divisor.goppaEvalLinearMap_apply, Matrix.transpose_apply, bmsMatrixV_apply]
    · rintro ⟨f, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, funext fun j ↦ ?_⟩
      rw [Matrix.transpose_apply, bmsMatrixV_apply, Divisor.goppaEvalLinearMap_apply]
  rw [hcol, ← Submodule.map_span, bN.span_eq, Submodule.map_top, Divisor.goppaEvalCode_def]

/-- When `g + t' + α < |ι|`, the rows of `V^T` are `B`-linearly independent, forming a basis
(generator matrix) of `C((g + t' + α) P_∞)` (line 574). -/
theorem linearIndependent_transpose_bmsMatrixV [Fintype ι] (hK : IsFunctionField B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1) {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {t' α s : ℕ} (hdeg : genus B K + t' + α < Fintype.card ι)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    LinearIndependent B (Matrix.transpose (bmsMatrixV hP hPne bN)) := by
  let ev := Divisor.goppaEvalLinearMap hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' + α : ℕ) : ℤ))
  have hdegG : Divisor.degree (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) <
      Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one]
    exact Int.ofNat_lt.mpr hdeg
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' + α : ℕ) : ℤ))
    hdegG
  have hfun : Matrix.transpose (bmsMatrixV hP hPne bN) = ev ∘ bN := by
    ext c j
    rw [Function.comp_apply, Matrix.transpose_apply, bmsMatrixV_apply,
      Divisor.goppaEvalLinearMap_apply]
  rw [hfun]
  exact bN.linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr hinj)

/-- The evaluation matrix `W ∈ B^{n × s'}` of a `B`-basis `bD` of `L((g + t') P_∞)`. -/
noncomputable def bmsMatrixW {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    Matrix ι (Fin s') B :=
  Matrix.of fun j c ↦ (P j).evalAtRational (hP j)
    ⟨(bD c : K), Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bD c).2⟩

theorem bmsMatrixW_def {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    bmsMatrixW hP hPne bD = Matrix.of fun j c ↦ (P j).evalAtRational (hP j)
      ⟨(bD c : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
        (bD c).2⟩ := by
  rfl

@[simp, grind =]
theorem bmsMatrixW_apply {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (j : ι) (c : Fin s') :
    bmsMatrixW hP hPne bD j c = (P j).evalAtRational (hP j)
      ⟨(bD c : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
        (bD c).2⟩ := by
  rfl

/-- The rows of `W^T` span `C((g + t') P_∞)` (line 574). -/
theorem span_transpose_bmsMatrixW_eq_goppaEvalCode {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    Submodule.span B (Set.range (Matrix.transpose (bmsMatrixW hP hPne bD))) =
      Divisor.goppaEvalCode hP
        (G := ((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]) := by
  let ev := Divisor.goppaEvalLinearMap hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' : ℕ) : ℤ))
  have hcol : Set.range (Matrix.transpose (bmsMatrixW hP hPne bD)) = ev '' Set.range bD := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨bD c, ⟨c, rfl⟩, funext fun j ↦ ?_⟩
      rw [Divisor.goppaEvalLinearMap_apply, Matrix.transpose_apply, bmsMatrixW_apply]
    · rintro ⟨f, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, funext fun j ↦ ?_⟩
      rw [Matrix.transpose_apply, bmsMatrixW_apply, Divisor.goppaEvalLinearMap_apply]
  rw [hcol, ← Submodule.map_span, bD.span_eq, Submodule.map_top, Divisor.goppaEvalCode_def]

/-- When `g + t' < |ι|`, the rows of `W^T` are `B`-linearly independent, forming a basis
(generator matrix) of `C((g + t') P_∞)` (line 574). -/
theorem linearIndependent_transpose_bmsMatrixW [Fintype ι] (hK : IsFunctionField B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1) {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {t' s' : ℕ} (hdeg : genus B K + t' < Fintype.card ι)
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    LinearIndependent B (Matrix.transpose (bmsMatrixW hP hPne bD)) := by
  let ev := Divisor.goppaEvalLinearMap hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' : ℕ) : ℤ))
  have hdegG : Divisor.degree (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) <
      Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one]
    exact Int.ofNat_lt.mpr hdeg
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) ((genus B K + t' : ℕ) : ℤ))
    hdegG
  have hfun : Matrix.transpose (bmsMatrixW hP hPne bD) = ev ∘ bD := by
    ext c j
    rw [Function.comp_apply, Matrix.transpose_apply, bmsMatrixW_apply,
      Divisor.goppaEvalLinearMap_apply]
  rw [hfun]
  exact bD.linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr hinj)

/-- The BMS received-word block `W_t ∈ B^{n × s'}` with `(j, c)` entry `-w_row j * φ_c(P_j)`
(fixing the repeated `P_1` typo on rows `2..n` of `\label{E:W_array}`). -/
noncomputable def bmsBlockW {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w_row : ι → B) : Matrix ι (Fin s') B :=
  Matrix.of fun j c ↦ -w_row j * bmsMatrixW hP hPne bD j c

theorem bmsBlockW_def {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w_row : ι → B) :
    bmsBlockW hP hPne bD w_row =
      Matrix.of fun j c ↦ -w_row j * bmsMatrixW hP hPne bD j c := by
  rfl

@[simp, grind =]
theorem bmsBlockW_apply {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {t' s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w_row : ι → B) (j : ι) (c : Fin s') :
    bmsBlockW hP hPne bD w_row j c =
      -w_row j * (P j).evalAtRational (hP j)
        ⟨(bD c : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (bD c).2⟩ := by
  rfl

/-- The full BMS block matrix `A ∈ B^{(l × ι) × (l × s + s')}`: diagonal blocks `V` on
`Fin l × Fin s`, blocks `W_t` (`t < m`) and `0` (`m ≤ t`) in the last `s'` columns. -/
noncomputable def bmsFullMatrix {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) : Matrix (Fin l × ι) (Fin l × Fin s ⊕ Fin s') B :=
  Matrix.of fun row ↦ Sum.elim
    (fun (p : Fin l × Fin s) ↦ if p.1 = row.1 then bmsMatrixV hP hPne bN row.2 p.2 else 0)
    (fun c ↦
      if ht : row.1.1 < m then bmsBlockW hP hPne bD (w ⟨row.1.1, ht⟩) row.2 c else 0)

theorem bmsFullMatrix_def {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) :
    bmsFullMatrix hP hPne bN bD w = Matrix.of fun row ↦ Sum.elim
      (fun (p : Fin l × Fin s) ↦ if p.1 = row.1 then bmsMatrixV hP hPne bN row.2 p.2 else 0)
      (fun c ↦
        if ht : row.1.1 < m then bmsBlockW hP hPne bD (w ⟨row.1.1, ht⟩) row.2 c else 0) := by
  rfl

@[simp, grind =]
theorem bmsFullMatrix_apply_inl {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) (t t'' : Fin l) (j : ι) (c : Fin s) :
    bmsFullMatrix hP hPne bN bD w (t, j) (Sum.inl (t'', c)) =
      if t'' = t then bmsMatrixV hP hPne bN j c else 0 := by
  rfl

@[simp, grind =]
theorem bmsFullMatrix_apply_inr {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) (t : Fin l) (j : ι) (c : Fin s') :
    bmsFullMatrix hP hPne bN bD w (t, j) (Sum.inr c) =
      if ht : t.1 < m then bmsBlockW hP hPne bD (w ⟨t.1, ht⟩) j c else 0 := by
  rfl

end BMSMatrices

section BMSKernelAndRecovery

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- Numerator section `N_t = ∑ c, v_{t, c} φ_c ∈ L((g + t' + α) P_∞)` extracted from a BMS
vector `v : (Fin l × Fin s ⊕ Fin s') → B`. -/
noncomputable def bmsNumSection {P_inf : Place B K} {l t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (t : Fin l) :
    ((Fin l × Fin s ⊕ Fin s') → B) →ₗ[B]
      riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) where
  toFun v := ∑ c : Fin s, v (Sum.inl (t, c)) • bN c
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem bmsNumSection_def {P_inf : Place B K} {l t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (t : Fin l) (v : (Fin l × Fin s ⊕ Fin s') → B) :
    bmsNumSection (s' := s') bN t v = ∑ c : Fin s, v (Sum.inl (t, c)) • bN c := by
  rfl

/-- Error-locator denominator section `Λ = ∑ c, v_{l+1, c} φ_c ∈ L((g + t') P_∞)` extracted
from a BMS vector `v`. -/
noncomputable def bmsDenSection {P_inf : Place B K} {l t' s s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))) :
    ((Fin l × Fin s ⊕ Fin s') → B) →ₗ[B]
      riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) where
  toFun v := ∑ c : Fin s', v (Sum.inr c) • bD c
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem bmsDenSection_def {P_inf : Place B K} {l t' s s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) :
    bmsDenSection (l := l) (s := s) bD v = ∑ c : Fin s', v (Sum.inr c) • bD c := by
  rfl

/-- The BMS rational-function ratio `T^t(f) := N_t / Λ` (line 596). -/
noncomputable def bmsRecoveredProj {P_inf : Place B K} {l m t' α s s' : ℕ} (hm : m ≤ l)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) (t : Fin m) : K :=
  (bmsNumSection (s' := s') bN ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ v : K) /
    (bmsDenSection (l := l) (s := s) bD v : K)

theorem bmsRecoveredProj_def {P_inf : Place B K} {l m t' α s s' : ℕ} (hm : m ≤ l)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) (t : Fin m) :
    bmsRecoveredProj hm bN bD v t =
      (bmsNumSection (s' := s') bN ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ v : K) /
        (bmsDenSection (l := l) (s := s) bD v : K) := by
  rfl

private theorem coe_finset_sum_integers {P : Place B K} {κ : Type*}
    (u : Finset κ) (g : κ → P.integers) :
    ((∑ c ∈ u, g c : P.integers) : K) = ∑ c ∈ u, (g c : K) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert a u ha ih => simp [Finset.sum_insert ha, ih]

private theorem evalAtRational_bmsNumSection {ι : Type*} {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (t : Fin l) (v : (Fin l × Fin s ⊕ Fin s') → B) (j : ι) :
    (P j).evalAtRational (hP j)
        ⟨(bmsNumSection (s' := s') bN t v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ =
      ∑ c : Fin s, bmsMatrixV hP hPne bN j c * v (Sum.inl (t, c)) := by
  have hcoe : (⟨(bmsNumSection (s' := s') bN t v : K),
      Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ :
      (P j).integers) =
      ∑ c : Fin s, v (Sum.inl (t, c)) •
        ⟨(bN c : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bN c).2⟩ := by
    apply Subtype.ext
    rw [coe_finset_sum_integers, bmsNumSection_def]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
    rfl
  rw [hcoe, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm, bmsMatrixV_apply]

private theorem evalAtRational_bmsDenSection {ι : Type*} {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l t' s s' : ℕ}
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) (j : ι) :
    (P j).evalAtRational (hP j)
        ⟨(bmsDenSection (l := l) (s := s) bD v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ =
      ∑ c : Fin s', bmsMatrixW hP hPne bD j c * v (Sum.inr c) := by
  have hcoe : (⟨(bmsDenSection (l := l) (s := s) bD v : K),
      Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ :
      (P j).integers) =
      ∑ c : Fin s', v (Sum.inr c) •
        ⟨(bD c : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bD c).2⟩ := by
    apply Subtype.ext
    rw [coe_finset_sum_integers, bmsDenSection_def]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
    rfl
  rw [hcoe, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_comm, bmsMatrixW_apply]

private theorem bmsFullMatrix_mulVec_apply {ι : Type*} {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) (v : (Fin l × Fin s ⊕ Fin s') → B) (t : Fin l) (j : ι) :
    (bmsFullMatrix hP hPne bN bD w).mulVec v (t, j) =
      (P j).evalAtRational (hP j)
        ⟨(bmsNumSection (s' := s') bN t v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ -
      if ht : t.1 < m then
        w ⟨t.1, ht⟩ j * (P j).evalAtRational (hP j)
          ⟨(bmsDenSection (l := l) (s := s) bD v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩
      else 0 := by
  rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Matrix.row_apply]
  have hleft : (∑ t'' : Fin l, ∑ c : Fin s,
      bmsFullMatrix hP hPne bN bD w (t, j) (Sum.inl (t'', c)) * v (Sum.inl (t'', c))) =
      (P j).evalAtRational (hP j)
        ⟨(bmsNumSection (s' := s') bN t v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ := by
    rw [evalAtRational_bmsNumSection hP hPne bN t v j]
    rw [Finset.sum_eq_single t]
    · simp [bmsFullMatrix_apply_inl]
    · intro t'' _ ht''
      simp [bmsFullMatrix_apply_inl, ht'']
    · intro htmem
      exact absurd (Finset.mem_univ t) htmem
  have hright : (∑ c : Fin s',
      bmsFullMatrix hP hPne bN bD w (t, j) (Sum.inr c) * v (Sum.inr c)) =
      -(if ht : t.1 < m then
        w ⟨t.1, ht⟩ j * (P j).evalAtRational (hP j)
          ⟨(bmsDenSection (l := l) (s := s) bD v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩
      else 0) := by
    by_cases ht : t.1 < m
    · rw [dite_eq_left ht, evalAtRational_bmsDenSection hP hPne bD v j, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [bmsFullMatrix_apply_inr, dite_eq_left ht, bmsBlockW_apply]
      change -w ⟨t.1, ht⟩ j * bmsMatrixW hP hPne bD j c * v (Sum.inr c) =
        -(w ⟨t.1, ht⟩ j * (bmsMatrixW hP hPne bD j c * v (Sum.inr c)))
      ring
    · rw [dite_eq_right ht, neg_zero]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [bmsFullMatrix_apply_inr, dite_eq_right ht, zero_mul]
  rw [hleft, hright, sub_eq_add_neg]

/-- Characterization of the kernel of the BMS linear system matrix `A` in terms of `N_t` and `Λ`:
for `t < m`, `N_t(P_j) = w_{t, j} Λ(P_j)`; for `m ≤ t`, `N_t(P_j) = 0`. -/
theorem mem_ker_bmsFullMatrix_iff {ι : Type*} {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf) {l m t' α s s' : ℕ}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) (v : (Fin l × Fin s ⊕ Fin s') → B) :
    v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin ↔
      (∀ (t : Fin l) (ht : t.1 < m) (j : ι),
        (P j).evalAtRational (hP j)
          ⟨(bmsNumSection (s' := s') bN t v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                mul_zero])
              (bmsNumSection bN t v).2⟩ =
          w ⟨t.1, ht⟩ j * (P j).evalAtRational (hP j)
            ⟨(bmsDenSection (l := l) (s := s) bD v : K),
              Divisor.mem_integers_of_mem_riemannRochSpace
                (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                  mul_zero])
                (bmsDenSection bD v).2⟩) ∧
      (∀ (t : Fin l), m ≤ t.1 → ∀ (j : ι),
        (P j).evalAtRational (hP j)
          ⟨(bmsNumSection (s' := s') bN t v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                mul_zero])
              (bmsNumSection bN t v).2⟩ = 0) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Prod.forall]
  simp only [Pi.zero_apply]
  constructor
  · intro hv
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · have htj := hv t j
      rw [bmsFullMatrix_mulVec_apply, dite_eq_left ht, sub_eq_zero] at htj
      exact htj
    · have htj := hv t j
      have hnot : ¬ t.1 < m := Nat.not_lt.mpr ht
      rw [bmsFullMatrix_mulVec_apply, dite_eq_right hnot, sub_zero] at htj
      exact htj
  · rintro ⟨h1, h2⟩ t j
    rw [bmsFullMatrix_mulVec_apply]
    by_cases ht : t.1 < m
    · rw [dite_eq_left ht, sub_eq_zero]
      exact h1 t ht j
    · rw [dite_eq_right ht, sub_zero]
      exact h2 t (Nat.le_of_not_lt ht) j

/-- When `g + t' + α < |ι|`, every kernel vector of `A` vanishes on the unused rows `m ≤ t`. -/
theorem bms_unused_rows_eq_zero {ι : Type*} [Fintype ι] (hK : IsFunctionField B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1) {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {l m t' α s s' : ℕ} (hdeg : genus B K + t' + α < Fintype.card ι)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) {v : (Fin l × Fin s ⊕ Fin s') → B}
    (hv : v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin)
    (t : Fin l) (ht : m ≤ t.1) :
    bmsNumSection (s' := s') bN t v = 0 ∧ ∀ c : Fin s, v (Sum.inl (t, c)) = 0 := by
  have hzero := ((mem_ker_bmsFullMatrix_iff hP hPne bN bD w v).mp hv).2 t ht
  have hdegG : Divisor.degree (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) <
      Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one]
    exact Int.ofNat_lt.mpr hdeg
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) hdegG
  have hev : Divisor.goppaEvalLinearMap hP
      (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _)
      (bmsNumSection (s' := s') bN t v) = 0 := by
    ext j
    rw [Divisor.goppaEvalLinearMap_apply, Pi.zero_apply]
    exact hzero j
  have hN0 : bmsNumSection (s' := s') bN t v = 0 := hinj (hev.trans (map_zero _).symm)
  refine ⟨hN0, fun c ↦ ?_⟩
  rw [bmsNumSection_def] at hN0
  exact Fintype.linearIndependent_iff.mp bN.linearIndependent (fun c' ↦ v (Sum.inl (t, c')))
    hN0 c

private theorem exists_nonzero_vanishing_on_finset {ι : Type*} (hK : IsFunctionField B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1) {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {t' : ℕ} {E : Finset ι} (hEcard : E.card ≤ t') :
    ∃ Λ : riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf),
      (Λ : K) ≠ 0 ∧ ∀ j ∈ E, (P j).evalAtRational (hP j)
        ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ = 0 := by
  let G_den : Divisor B K := ((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
  let D_err : Divisor B K := ∑ j ∈ E, WeilDivisor.ofPoint (P j)
  have hDerr_nonneg : 0 ≤ D_err :=
    Finset.sum_nonneg fun j _ ↦ WeilDivisor.ofPoint_nonneg (P j)
  have hdeg : Divisor.degree (G_den - D_err) =
      (genus B K : ℤ) + (t' : ℤ) - (E.card : ℤ) := by
    have hGdeg : Divisor.degree G_den = (genus B K : ℤ) + (t' : ℤ) := by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one,
        Nat.cast_add]
    have hEdeg : Divisor.degree D_err = (E.card : ℤ) := by
      rw [map_sum]
      simp [hP]
    rw [Divisor.degree_sub, hGdeg, hEdeg]
  have hdim_le := Divisor.degree_add_one_sub_genus_le_dim hK (G_den - D_err)
  rw [hdeg] at hdim_le
  have hdim_pos : 1 ≤ Divisor.dim (G_den - D_err) := by omega
  have hne_bot := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hK (G_den - D_err)).mp hdim_pos
  obtain ⟨Λ₀, hΛ₀_mem, hΛ₀_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  have hsub_le : G_den - D_err ≤ G_den := sub_le_self G_den hDerr_nonneg
  refine ⟨⟨Λ₀, riemannRochSpace_mono hsub_le hΛ₀_mem⟩, hΛ₀_ne, fun j hjE ↦ ?_⟩
  rw [(P j).evalAtRational_eq_zero_iff_valuation_lt_one (hP j)]
  have hval := mem_riemannRochSpace_iff.mp hΛ₀_mem (P j)
  have hG0 : G_den.coeff (P j) = 0 := coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _
  have hDge : 1 ≤ D_err.coeff (P j) := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, ← WeilDivisor.coeff_ofPoint_self (P j)]
    exact Finset.single_le_sum (f := fun i : ι ↦ (WeilDivisor.ofPoint (P i)).coeff (P j))
      (fun i _ ↦ WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg (P i)) (P j)) hjE
  have hcoeff_le : (G_den - D_err).coeff (P j) ≤ -1 := by
    rw [WeilDivisor.coeff_sub, hG0]
    omega
  exact hval.trans_lt (WithZero.exp_lt_exp.mpr (by omega))

/-- Existence of a true BMS kernel solution up to `t'` error locations: for any `f ∈ L_l(G)`
whose virtual projections `T_t(f)` lie in `L(α P_∞)`, if the received matrix `w` has error
positions contained in a set `E` of size `≤ t'`, then `ker A` contains a vector `v` with nonzero
denominator `Λ`, `Λ` vanishing on `E`, and `N_t = Λ * T_t(f)` (`N_t / Λ = T_t(f)`). -/
theorem exists_bms_true_solution {F K_l ι : Type*} [Field F] [Field K_l]
    [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {G : Divisor B K} {l m t' α s s' : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (w err : Fin m → ι → B)
    (hw : ∀ (t : Fin m) (j : ι),
      w t j = (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          Divisor.mem_integers_of_mem_riemannRochSpace
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
            (hTt t)⟩ + err t j)
    (E : Finset ι) (hE : ∀ (t : Fin m) (j : ι), j ∉ E → err t j = 0) (hEcard : E.card ≤ t') :
    ∃ v : (Fin l × Fin s ⊕ Fin s') → B,
      v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin ∧
      (fun c ↦ v (Sum.inr c)) ≠ 0 ∧
      (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 ∧
      (∀ t : Fin l, m ≤ t.1 → ∀ c : Fin s, v (Sum.inl (t, c)) = 0) ∧
      (∀ j ∈ E, (P j).evalAtRational (hP j)
        ⟨(bmsDenSection (l := l) (s := s) bD v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
            (bmsDenSection bD v).2⟩ = 0) ∧
      (∀ t : Fin m,
        (bmsNumSection (s' := s') bN ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ v : K) =
          (bmsDenSection (l := l) (s := s) bD v : K) *
            virtualProjFun hexK hcc hK hm ζ p t f) ∧
      (∀ t : Fin m, bmsRecoveredProj hm bN bD v t = virtualProjFun hexK hcc hK hm ζ p t f) := by
  obtain ⟨Λ, hΛ0, hΛE⟩ := exists_nonzero_vanishing_on_finset hK hPinf hP hPne hEcard
  have hNmem : ∀ t : Fin m, (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) := by
    intro t
    have hdiv : (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf +
        (α : ℤ) • WeilDivisor.ofPoint P_inf) =
        ((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf := by
      rw [← add_smul, ← Nat.cast_add]
    rw [← hdiv]
    exact mul_mem_riemannRochSpace_add Λ.2 (hTt t)
  let N_sec : Fin m →
      riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) :=
    fun t ↦ ⟨(Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f, hNmem t⟩
  let v : (Fin l × Fin s ⊕ Fin s') → B := Sum.elim
    (fun (p : Fin l × Fin s) ↦ if ht : p.1.1 < m then bN.repr (N_sec ⟨p.1.1, ht⟩) p.2 else 0)
    (fun c ↦ bD.repr Λ c)
  have hΛ_eq : bmsDenSection (l := l) (s := s) bD v = Λ := by
    rw [bmsDenSection_def]
    symm
    conv_lhs => rw [← bD.linearCombination_repr Λ, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hN_eq : ∀ (t : Fin l) (ht : t.1 < m),
      bmsNumSection (s' := s') bN t v = N_sec ⟨t.1, ht⟩ := by
    intro t ht
    rw [bmsNumSection_def]
    have hv_eq : (∑ c : Fin s, v (Sum.inl (t, c)) • bN c) =
        ∑ c : Fin s, bN.repr (N_sec ⟨t.1, ht⟩) c • bN c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [v, ht]
    rw [hv_eq]
    symm
    conv_lhs =>
      rw [← bN.linearCombination_repr (N_sec ⟨t.1, ht⟩), Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hN_zero : ∀ (t : Fin l), m ≤ t.1 → bmsNumSection (s' := s') bN t v = 0 := by
    intro t ht
    rw [bmsNumSection_def]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot : ¬ t.1 < m := Nat.not_lt.mpr ht
    simp [v, hnot]
  have hv_ker : v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin := by
    rw [mem_ker_bmsFullMatrix_iff]
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · have hN_coe : (bmsNumSection (s' := s') bN t v : K) =
          (Λ : K) * virtualProjFun hexK hcc hK hm ζ p ⟨t.1, ht⟩ f := by
        rw [hN_eq t ht]
      have hmul_int : (⟨(bmsNumSection (s' := s') bN t v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ :
          (P j).integers) =
          ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ *
          ⟨virtualProjFun hexK hcc hK hm ζ p ⟨t.1, ht⟩ f,
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (hTt ⟨t.1, ht⟩)⟩ := by
        apply Subtype.ext
        exact hN_coe
      have hΛ_coe : (⟨(bmsDenSection (l := l) (s := s) bD v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ :
          (P j).integers) =
          ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ := by
        apply Subtype.ext
        rw [hΛ_eq]
      rw [hmul_int, hΛ_coe, map_mul]
      by_cases hjE : j ∈ E
      · rw [hΛE j hjE, zero_mul, mul_zero]
      · have herr0 := hE ⟨t.1, ht⟩ j hjE
        have hw_eq := hw ⟨t.1, ht⟩ j
        rw [herr0, add_zero] at hw_eq
        rw [hw_eq, mul_comm]
    · have hN0 : (⟨(bmsNumSection (s' := s') bN t v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ :
          (P j).integers) = 0 := by
        apply Subtype.ext
        rw [hN_zero t ht, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      rw [hN0, map_zero]
  have hv_inr_ne : (fun c ↦ v (Sum.inr c)) ≠ 0 := by
    intro h0
    apply hΛ0
    have hrep0 : bD.repr Λ = 0 := Finsupp.ext fun c ↦ congrFun h0 c
    have hΛ_sec0 : Λ = 0 := bD.repr.injective (hrep0.trans (map_zero _).symm)
    exact congrArg Subtype.val hΛ_sec0
  have hΛ_den_ne : (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 := by
    rw [hΛ_eq]
    exact hΛ0
  refine ⟨v, hv_ker, hv_inr_ne, hΛ_den_ne, fun t ht c ↦ ?_, fun j hjE ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_⟩
  · have hnot : ¬ t.1 < m := Nat.not_lt.mpr ht
    simp [v, hnot]
  · have hcoe : (⟨(bmsDenSection (l := l) (s := s) bD v : K),
        Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ :
        (P j).integers) =
        ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ :=
      Subtype.ext (by rw [hΛ_eq])
    rw [hcoe]
    exact hΛE j hjE
  · rw [hΛ_eq, hN_eq ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ t.2]
  · rw [bmsRecoveredProj_def, hΛ_eq, hN_eq ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ t.2]
    exact mul_div_cancel_left₀ _ hΛ0

/-- Filtered-error specialization of `exists_bms_true_solution` with error set
`E = Finset.univ.filter (fun j ↦ ∃ t, err t j ≠ 0)`. -/
theorem exists_bms_true_solution_filter {F K_l ι : Type*} [Field F] [Field K_l]
    [DecidableEq B] [Fintype ι]
    [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {G : Divisor B K} {l m t' α s s' : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (w err : Fin m → ι → B)
    (hw : ∀ (t : Fin m) (j : ι),
      w t j = (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          Divisor.mem_integers_of_mem_riemannRochSpace
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
            (hTt t)⟩ + err t j)
    (hEcard : (Finset.univ.filter (fun j ↦ ∃ t : Fin m, err t j ≠ 0)).card ≤ t') :
    ∃ v : (Fin l × Fin s ⊕ Fin s') → B,
      v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin ∧
      (fun c ↦ v (Sum.inr c)) ≠ 0 ∧
      (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 ∧
      (∀ t : Fin l, m ≤ t.1 → ∀ c : Fin s, v (Sum.inl (t, c)) = 0) ∧
      (∀ t : Fin m, bmsRecoveredProj hm bN bD v t = virtualProjFun hexK hcc hK hm ζ p t f) := by
  have hE : ∀ (t : Fin m) (j : ι),
      j ∉ Finset.univ.filter (fun j ↦ ∃ t : Fin m, err t j ≠ 0) → err t j = 0 := by
    intro t j hj
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, t, hne⟩)
  obtain ⟨v, hv1, hv2, hv3, hv4, _, _, hv7⟩ :=
    exists_bms_true_solution hexK hcc hK hPinf hP hPne hm ζ p bN bD f hTt w err hw
      (Finset.univ.filter (fun j ↦ ∃ t : Fin m, err t j ≠ 0)) hE hEcard
  exact ⟨v, hv1, hv2, hv3, hv4, hv7⟩

section RecoveryFromBMS

variable {F K_l ι : Type*} [Field F] [Field K_l]
  [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- Recovery map `Fin m → K` to `L_l(G)` inverting `f ↦ (T_t(f))_{t : Fin m}`. -/
noncomputable def virtualProjRecover
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) (G : Divisor B K) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (T : Fin m → K) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  Function.invFun (fun f : riemannRochSpace (Divisor.conorm F K_l G) ↦
    fun t : Fin m ↦ virtualProjFun hexK hcc hK hm ζ p t f) T

theorem virtualProjRecover_def
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) (G : Divisor B K) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (T : Fin m → K) :
    virtualProjRecover hexK hcc hK G hm ζ p T =
      Function.invFun (fun f : riemannRochSpace (Divisor.conorm F K_l G) ↦
        fun t : Fin m ↦ virtualProjFun hexK hcc hK hm ζ p t f) T := by
  rfl

/-- Under the hypotheses of `eq_of_virtualProjFun_eq`, `virtualProjRecover` recovers `f` from
`(T_t(f))_{t : Fin m}`. -/
theorem virtualProjRecover_eq_of_eq (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG))
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    {T : Fin m → K} (hT : ∀ t : Fin m, T t = virtualProjFun hexK hcc hK hm ζ p t f) :
    virtualProjRecover hexK hcc hK G hm ζ p T = f := by
  have hTeq : T = fun t ↦ virtualProjFun hexK hcc hK hm ζ p t f := funext hT
  rw [hTeq, virtualProjRecover_def]
  refine Function.leftInverse_invFun (fun f₁ f₂ hf ↦ ?_) f
  exact eq_of_virtualProjFun_eq hK hexK hcc hP hG hinjEval hm0 hm hDual p hpt0 hpP A hAnn
    hIsub hI (fun t ↦ congrFun hf t)

/-- Section recovered from a BMS vector `v` via `T^t(f) := N_t / Λ`. -/
noncomputable def bmsRecoverSection
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) (G : Divisor B K) {l m t' α s s' : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) {P_inf : Place B K}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  virtualProjRecover hexK hcc hK G hm ζ p (bmsRecoveredProj hm bN bD v)

theorem bmsRecoverSection_def
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) (G : Divisor B K) {l m t' α s s' : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) {P_inf : Place B K}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) :
    bmsRecoverSection hexK hcc hK G hm ζ p bN bD v =
      virtualProjRecover hexK hcc hK G hm ζ p (bmsRecoveredProj hm bN bD v) := by
  rfl

/-- Evaluated codeword in `C_l(G, D)` recovered from a BMS vector `v` via `T^t(f) := N_t / Λ`. -/
noncomputable def bmsRecoverEval
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m t' α s s' : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) {P_inf : Place B K}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) : ι → F :=
  Divisor.goppaEvalLinearMap
    (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))
    (bmsRecoverSection hexK hcc hK G hm ζ p bN bD v)

theorem bmsRecoverEval_def
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m t' α s s' : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) {P_inf : Place B K}
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (v : (Fin l × Fin s ⊕ Fin s') → B) :
    bmsRecoverEval hexK hcc hK hP hG hm ζ p bN bD v =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))
        (bmsRecoverSection hexK hcc hK G hm ζ p bN bD v) := by
  rfl

/-- Deterministic BMS recovery theorem (Section 3.3, lines 596–597): given a kernel solution
`v ∈ ker A` with `Λ ≠ 0` such that `N_t / Λ = T_t(f)` for all `t ∈ Fin m`, together with the
hypotheses of `eq_of_virtualProjFun_eq` for the one-point code `C_l(β P_∞)` (`deg(β P_∞) < |ι|`),
`T^t(f) := N_t / Λ` uniquely recovers `f` and `ev(f)`, and `Λ` vanishes wherever
`T_t(f)(P_j) ≠ w_{t,j}`. -/
theorem recover_of_bms_unique_ratio [Fintype ι] (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m t' α s s' : ℕ} (hβ : β < Fintype.card ι) (hm0 : 0 < m) (hm : m ≤ l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP
      (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero])) I)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) {v : (Fin l × Fin s ⊕ Fin s') → B}
    (hv : v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin)
    (hΛ : (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0)
    (f : riemannRochSpace
      (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hRatio : ∀ t : Fin m,
      bmsRecoveredProj hm bN bD v t = virtualProjFun hexK hcc hK hm ζ p t f) :
    bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf) hm ζ p bN bD v = f ∧
    bmsRecoverEval hexK hcc hK hP (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero]) hm ζ p bN bD v =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
            mul_zero])) f ∧
    (∀ f' : riemannRochSpace
        (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)),
      (∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f' = bmsRecoveredProj hm bN bD v t) →
      f' = f ∧
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
            mul_zero])) f' =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
            mul_zero])) f) ∧
    (∀ (t : Fin m) (j : ι),
      (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (hpP t j)⟩ ≠ w t j →
      (P j).evalAtRational (hP j) ⟨(bmsDenSection (l := l) (s := s) bD v : K),
        Divisor.mem_integers_of_mem_riemannRochSpace
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (bmsDenSection bD v).2⟩ = 0) := by
  have hG : ∀ j, ((β : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0 :=
    fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) (β : ℤ)
  have hdegG : Divisor.degree ((β : ℤ) • WeilDivisor.ofPoint P_inf) < Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one]
    exact Int.ofNat_lt.mpr hβ
  have hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG) :=
    Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP hG hdegG
  have hf_rec : bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf)
      hm ζ p bN bD v = f :=
    virtualProjRecover_eq_of_eq hK hexK hcc hP hG hinjEval hm0 hm hDual p hpt0 hpP A hAnn
      hIsub hI f hRatio
  have hev_rec : bmsRecoverEval hexK hcc hK hP hG hm ζ p bN bD v =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
    rw [bmsRecoverEval_def, hf_rec]
  refine ⟨hf_rec, hev_rec, fun f' hf' ↦ ?_, fun t j hne ↦ ?_⟩
  · have hfeq : f' = f := eq_of_virtualProjFun_eq hK hexK hcc hP hG hinjEval hm0 hm hDual p
      hpt0 hpP A hAnn hIsub hI (fun t ↦ (hf' t).trans (hRatio t))
    exact ⟨hfeq, by rw [hfeq]⟩
  · let tL : Fin l := ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩
    have hker := ((mem_ker_bmsFullMatrix_iff hP hPne bN bD w v).mp hv).1 tL t.2 j
    have hN_mul : (bmsNumSection (s' := s') bN tL v : K) =
        (bmsDenSection (l := l) (s := s) bD v : K) *
          virtualProjFun hexK hcc hK hm ζ p t f := by
      have hR := hRatio t
      rw [bmsRecoveredProj_def] at hR
      exact ((div_eq_iff hΛ).mp hR).trans (mul_comm _ _)
    have hN_int : (⟨(bmsNumSection (s' := s') bN tL v : K),
        Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN tL v).2⟩ :
        (P j).integers) =
        ⟨(bmsDenSection (l := l) (s := s) bD v : K),
          Divisor.mem_integers_of_mem_riemannRochSpace
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ *
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP t j)⟩ := by
      apply Subtype.ext
      exact hN_mul
    rw [hN_int, map_mul] at hker
    have hfin : (⟨tL.1, t.2⟩ : Fin m) = t := Fin.ext rfl
    rw [hfin] at hker
    by_contra hΛj
    have hsub : (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP t j)⟩ = w t j := by
      apply mul_left_cancel₀ hΛj
      rw [hker, mul_comm (w t j)]
    exact hne hsub

end RecoveryFromBMS

end BMSKernelAndRecovery

end BMSLinearSystem

end Papers.arxiv_2404_07201
