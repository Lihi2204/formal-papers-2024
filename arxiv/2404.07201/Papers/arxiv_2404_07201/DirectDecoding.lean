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

public import Papers.arxiv_2404_07201.Recovery
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Fractional Decoding Directly from Virtual Projections

This module formalizes the direct fractional decoding procedure of Section 3.1
(`\label{s:directly}`) of `arXiv:2404.07201v1`: downloading the `m × n'` base-field matrix
`π(w)` from a received word `w = ev(f) + e`, unique-decoding each row in the base-field
algebraic geometry code `C(D, G + (l - m)(p_t)_∞)` to recover `T_t(f) ∈ L(G + (l - m)(p_t)_∞)`,
and reconstructing `f ∈ L_l(G)` and `ev(f)` via `eq_of_virtualProjFun_eq`, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2404.07201».directDownloadEntry`,
  `Papers.«arxiv-2404.07201».directDownloadArray`,
  `Papers.«arxiv-2404.07201».directDownloadMatrix`: downloaded base-field entries `\label{E:dit}`
  and array `\label{E:dit_array}`, with linearity and Hamming-distance bounds
  `directDownloadArray_goppaEvalLinearMap` and `hammingDist_directDownloadArray_le`.
- `Papers.«arxiv-2404.07201».uniqueDecode`,
  `Papers.«arxiv-2404.07201».uniqueDecode_goppaEvalLinearMap_eq`: bounded-distance unique decoding
  for linear codes and algebraic geometry evaluation codes.
- `Papers.«arxiv-2404.07201».fractionalDirectDecodeRadius`,
  `Papers.«arxiv-2404.07201».decodeVirtualProjRow`,
  `Papers.«arxiv-2404.07201».solveFromVirtualProj`,
  `Papers.«arxiv-2404.07201».fractionalDirectDecode`,
  `Papers.«arxiv-2404.07201».fractionalDirectDecodeOn`: the 3-step direct fractional decoder
  operating strictly on the downloaded `m × n'` base-field entries.
- `Papers.«arxiv-2404.07201».fractionalDirectDecode_eq_goppaEval`,
  `Papers.«arxiv-2404.07201».fractionalDirectDecodeOn_eq_goppaEval`,
  `Papers.«arxiv-2404.07201».directDownloadArray_eq_unique`: repaired Theorem
  `\label{T:main_decoding}` on full `ι` (`m * |ι|` entries) and subsets `S` (`m * |S|` entries).
- `Papers.«arxiv-2404.07201».fractionalDirectDecode_eq_goppaEval_of_not_principal`,
  `Papers.«arxiv-2404.07201».fractionalDirectDecodeOn_eq_goppaEval_of_not_principal`: repaired
  Corollary via non-principality.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 3.1
  (`\label{s:directly}`):
  - Equations `\label{E:dit}` and `\label{E:dit_array}`: `directDownloadEntry`,
    `directDownloadArray`, `directDownloadMatrix`, `directDownloadArray_goppaEvalLinearMap`.
  - Equation `\label{e_value}` and Theorem `\label{T:main_decoding}` (repaired):
    `fractionalDirectDecodeRadius`, `fractionalDirectDecode`, `fractionalDirectDecodeOn`,
    `fractionalDirectDecode_eq_goppaEval`, `fractionalDirectDecodeOn_eq_goppaEval`,
    `directDownloadArray_eq_unique`.
  - Section 3.1 Corollary (repaired): `fractionalDirectDecode_eq_goppaEval_of_not_principal`,
    `fractionalDirectDecodeOn_eq_goppaEval_of_not_principal`.
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section DirectDownload

/-- Downloaded `B`-entry `w_i^t` (`\label{E:dit}`) from a received symbol `wi : F` and
annihilator evaluation vector `pVal : Fin m → B`:
`Tr(ζ_{l - m + t} w_i) pVal(t)^{l - m} + ∑_{s < l - m} Tr(ζ_s w_i) pVal(t)^s`. -/
@[expose] noncomputable def directDownloadEntry {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (wi : F) (t : Fin m) : B :=
  Algebra.trace B F (ζ ⟨l - m + t.1, by omega⟩ * wi) * pVal t ^ (l - m) +
    ∑ s : Fin (l - m), Algebra.trace B F (ζ ⟨s.1, by omega⟩ * wi) * pVal t ^ s.1

theorem directDownloadEntry_def {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (wi : F) (t : Fin m) :
    directDownloadEntry hm ζ pVal wi t =
      Algebra.trace B F (ζ ⟨l - m + t.1, by omega⟩ * wi) * pVal t ^ (l - m) +
        ∑ s : Fin (l - m), Algebra.trace B F (ζ ⟨s.1, by omega⟩ * wi) * pVal t ^ s.1 :=
  rfl

@[simp]
theorem directDownloadEntry_zero {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (t : Fin m) :
    directDownloadEntry hm ζ pVal 0 t = 0 := by
  simp [directDownloadEntry_def]

@[simp]
theorem directDownloadEntry_add {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (x y : F) (t : Fin m) :
    directDownloadEntry hm ζ pVal (x + y) t =
      directDownloadEntry hm ζ pVal x t + directDownloadEntry hm ζ pVal y t := by
  simp only [directDownloadEntry_def, mul_add, map_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp]
theorem directDownloadEntry_smul {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (a : B) (x : F) (t : Fin m) :
    directDownloadEntry hm ζ pVal (a • x) t = a • directDownloadEntry hm ζ pVal x t := by
  simp only [directDownloadEntry_def, Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, ← mul_add]

@[simp]
theorem directDownloadEntry_neg {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (x : F) (t : Fin m) :
    directDownloadEntry hm ζ pVal (-x) t = -directDownloadEntry hm ζ pVal x t := by
  simp only [directDownloadEntry_def, mul_neg, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp]
theorem directDownloadEntry_sub {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → B) (x y : F) (t : Fin m) :
    directDownloadEntry hm ζ pVal (x - y) t =
      directDownloadEntry hm ζ pVal x t - directDownloadEntry hm ζ pVal y t := by
  rw [sub_eq_add_neg, directDownloadEntry_add, directDownloadEntry_neg, ← sub_eq_add_neg]

/-- Downloaded `m × |ι|` array `π(w)` (`\label{E:dit_array}`) with entries `w_i^t : B`. -/
@[expose] noncomputable def directDownloadArray {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F) :
    Fin m → ι → B :=
  fun t i ↦ directDownloadEntry hm ζ (fun s ↦ pVal s i) (w i) t

theorem directDownloadArray_def {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F) :
    directDownloadArray hm ζ pVal w =
      fun t i ↦ directDownloadEntry hm ζ (fun s ↦ pVal s i) (w i) t :=
  rfl

@[simp]
theorem directDownloadArray_apply {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F)
    (t : Fin m) (i : ι) :
    directDownloadArray hm ζ pVal w t i = directDownloadEntry hm ζ (fun s ↦ pVal s i) (w i) t :=
  rfl

@[simp]
theorem directDownloadArray_zero {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) :
    directDownloadArray hm ζ pVal 0 = 0 := by
  ext t i
  simp

@[simp]
theorem directDownloadArray_add {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w₁ w₂ : ι → F) :
    directDownloadArray hm ζ pVal (w₁ + w₂) =
      directDownloadArray hm ζ pVal w₁ + directDownloadArray hm ζ pVal w₂ := by
  ext t i
  simp

@[simp]
theorem directDownloadArray_smul {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (a : B) (w : ι → F) :
    directDownloadArray hm ζ pVal (a • w) = a • directDownloadArray hm ζ pVal w := by
  ext t i
  simp

@[simp]
theorem directDownloadArray_sub {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w₁ w₂ : ι → F) :
    directDownloadArray hm ζ pVal (w₁ - w₂) =
      directDownloadArray hm ζ pVal w₁ - directDownloadArray hm ζ pVal w₂ := by
  ext t i
  simp

theorem directDownloadArray_eq_zero_of_eq_zero {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) {w : ι → F} {i : ι}
    (hi : w i = 0) (t : Fin m) :
    directDownloadArray hm ζ pVal w t i = 0 := by
  rw [directDownloadArray_apply, hi, directDownloadEntry_zero]

theorem directDownloadArray_eq_of_eq {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) {w₁ w₂ : ι → F} {i : ι}
    (hi : w₁ i = w₂ i) (t : Fin m) :
    directDownloadArray hm ζ pVal w₁ t i = directDownloadArray hm ζ pVal w₂ t i := by
  rw [directDownloadArray_apply, directDownloadArray_apply, hi]

/-- Downloaded `m × |ι|` matrix `π(w)` (`\label{E:dit_array}`) over `B`. -/
@[expose] noncomputable def directDownloadMatrix {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F) :
    Matrix (Fin m) ι B :=
  Matrix.of (directDownloadArray hm ζ pVal w)

theorem directDownloadMatrix_def {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F) :
    directDownloadMatrix hm ζ pVal w = Matrix.of (directDownloadArray hm ζ pVal w) :=
  rfl

@[simp]
theorem directDownloadMatrix_apply {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F)
    (t : Fin m) (i : ι) :
    directDownloadMatrix hm ζ pVal w t i = directDownloadArray hm ζ pVal w t i :=
  rfl

theorem directDownloadMatrix_row {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w : ι → F)
    (t : Fin m) :
    directDownloadMatrix hm ζ pVal w t = directDownloadArray hm ζ pVal w t :=
  rfl

@[simp]
theorem directDownloadMatrix_add {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (w₁ w₂ : ι → F) :
    directDownloadMatrix hm ζ pVal (w₁ + w₂) =
      directDownloadMatrix hm ζ pVal w₁ + directDownloadMatrix hm ζ pVal w₂ := by
  ext t i
  simp

@[simp]
theorem directDownloadMatrix_smul {B F ι : Type*} [Field B] [Field F] [Algebra B F]
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (pVal : Fin m → ι → B) (a : B) (w : ι → F) :
    directDownloadMatrix hm ζ pVal (a • w) = a • directDownloadMatrix hm ζ pVal w := by
  ext t i
  simp

section VirtualProjectionBridge

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- On an error-free codeword `ev(f)` with `f ∈ L_l(G)`, the `(t, i)` downloaded entry equals
`(T_t(f))(P_i)`. -/
theorem directDownloadArray_goppaEvalLinearMap (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (t : Fin m) (i : ι) :
    directDownloadArray hm ζ pVal
        (Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f) t i =
      (P i).evalAtRational (hP i)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG i) (hpP t i)⟩ := by
  rw [directDownloadArray_apply, directDownloadEntry_def, Divisor.goppaEvalLinearMap_apply,
    trace_mul_evalAtRational_eq_evalAtRational_sProj hexK hcc hK hDual (hP i) (hG i) f,
    hpVal t i,
    evalAtRational_virtualProjFun hexK hcc hK hm ζ p t f (hP i) (hG i) (hpP t i)]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [trace_mul_evalAtRational_eq_evalAtRational_sProj hexK hcc hK hDual (hP i) (hG i) f]

/-- Row-level bridge: downloading from `ev(f)` yields the `t`-virtual projection codeword
`virtualProjEvalLinearMap ... f`. -/
theorem directDownloadArray_goppaEvalLinearMap_eq_virtualProjEvalLinearMap
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (t : Fin m) :
    directDownloadArray hm ζ pVal
        (Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f) t =
      virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) f :=
  funext fun i ↦ directDownloadArray_goppaEvalLinearMap hexK hcc hK hP hG hm hDual p hpP
    pVal hpVal f t i

private theorem hammingNorm_comp_le_of_injective {α κ ι' : Type*} [Zero α] [DecidableEq α]
    [Fintype κ] [Fintype ι'] {col : κ → ι'} (hcol : Function.Injective col) (e : ι' → α) :
    hammingNorm (fun j : κ ↦ e (col j)) ≤ hammingNorm e := by
  classical
  let sκ : Finset κ := Finset.univ.filter fun j ↦ e (col j) ≠ 0
  let sι : Finset ι' := Finset.univ.filter fun i ↦ e i ≠ 0
  have hsub : sκ.image col ⊆ sι := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  calc
    hammingNorm (fun j : κ ↦ e (col j)) = sκ.card := by simp [hammingNorm, sκ]
    _ = (sκ.image col).card := (Finset.card_image_of_injective sκ hcol).symm
    _ ≤ sι.card := Finset.card_le_card hsub
    _ = hammingNorm e := by simp [hammingNorm, sι]

/-- For `w = ev(f) + e`, every downloaded row `π(w)_t` has Hamming distance at most `wt(e)`
from `virtualProjEvalLinearMap ... f`. -/
theorem hammingDist_directDownloadArray_le [Fintype ι] [DecidableEq B] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e) (t : Fin m) :
    hammingDist (directDownloadArray hm ζ pVal w t)
        (virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) f) ≤
      hammingNorm e := by
  let evf : ι → F := Divisor.goppaEvalLinearMap
    (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f
  have hrow : directDownloadArray hm ζ pVal evf t =
      virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) f :=
    directDownloadArray_goppaEvalLinearMap_eq_virtualProjEvalLinearMap hexK hcc hK hP hG hm
      hDual p hpP pVal hpVal f t
  calc
    hammingDist (directDownloadArray hm ζ pVal w t)
        (virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t (hpP t) f)
        = hammingDist (directDownloadArray hm ζ pVal w t)
            (directDownloadArray hm ζ pVal evf t) := by rw [hrow]
    _ ≤ hammingDist w evf :=
          hammingDist_comp_le_hammingDist
            (fun i wi ↦ directDownloadEntry hm ζ (fun s ↦ pVal s i) wi t)
    _ = hammingNorm e := by
          rw [hw, hammingDist_eq_hammingNorm]
          have hsub : -(evf + e) + evf = -e := by abel
          rw [hsub]
          exact hammingNorm_comp (fun _ x ↦ -x) (fun _ ↦ neg_injective) (fun _ ↦ neg_zero)

/-- Subset version of `hammingDist_directDownloadArray_le`: restricting the downloaded row `t` to
a column subset `S : Finset ι` has distance at most `wt(e|_S) ≤ wt(e)` from the `S`-restricted
virtual projection codeword. -/
theorem hammingDist_directDownloadArray_subtype_le [Fintype ι] [DecidableEq B] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (S : Finset ι) (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e) (t : Fin m) :
    hammingDist (fun j : ↥S ↦ directDownloadArray hm ζ pVal w t j.1)
        (virtualProjEvalLinearMap hexK hcc hK (fun j : ↥S ↦ hP j.1) (fun j : ↥S ↦ hG j.1)
          hm ζ p t (fun j : ↥S ↦ hpP t j.1) f) ≤
      hammingNorm e := by
  have hS := hammingDist_directDownloadArray_le hexK hcc hK (fun j : ↥S ↦ hP j.1)
    (fun j : ↥S ↦ hG j.1) hm hDual p (fun t j ↦ hpP t j.1) (fun t j ↦ pVal t j.1)
    (fun t j ↦ hpVal t j.1) f (fun j : ↥S ↦ e j.1) (fun j : ↥S ↦ w j.1)
    (funext fun j ↦ by simpa [Divisor.goppaEvalLinearMap_apply] using congrFun hw j.1) t
  exact hS.trans (hammingNorm_comp_le_of_injective Subtype.coe_injective e)

end VirtualProjectionBridge

end DirectDownload

section UniqueDecoding

/-- Two codewords within radius `r` of `y` with `2 * r < d(C)` must coincide. -/
theorem eq_of_two_mul_hammingDist_lt_hammingMinDist {B ι : Type*} [Semiring B]
    [DecidableEq B] [Fintype ι] {C : LinearCode B ι} {u v : ι → B}
    (hu : u ∈ C) (hv : v ∈ C) {y : ι → B} {r : ℕ}
    (huy : hammingDist u y ≤ r) (hvy : hammingDist v y ≤ r)
    (hr : 2 * r < Set.hammingMinDist (C : Set (ι → B))) : u = v := by
  by_contra huv
  have hmin : Set.hammingMinDist (C : Set (ι → B)) ≤ hammingDist u v :=
    Set.hammingMinDist_le hu hv huv
  have htri : hammingDist u v ≤ hammingDist u y + hammingDist v y :=
    hammingDist_triangle_right u v y
  omega

/-- Bounded-distance unique decoder for a linear code `C : LinearCode B ι`: returns the unique
codeword `c ∈ C` with `2 * hammingDist c y < d(C)` if one exists, and `0` otherwise. -/
@[expose] noncomputable def uniqueDecode {B ι : Type*} [Semiring B] [DecidableEq B] [Fintype ι]
    (C : LinearCode B ι) (y : ι → B) : ι → B :=
  @dite _ (∃ c ∈ C, 2 * hammingDist c y < Set.hammingMinDist (C : Set (ι → B)))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem uniqueDecode_def {B ι : Type*} [Semiring B] [DecidableEq B] [Fintype ι]
    (C : LinearCode B ι) (y : ι → B) :
    uniqueDecode C y =
      @dite _ (∃ c ∈ C, 2 * hammingDist c y < Set.hammingMinDist (C : Set (ι → B)))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

theorem uniqueDecode_mem {B ι : Type*} [Semiring B] [DecidableEq B] [Fintype ι]
    (C : LinearCode B ι) (y : ι → B) : uniqueDecode C y ∈ C := by
  rw [uniqueDecode_def]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact C.zero_mem

@[simp]
theorem uniqueDecode_bot {B ι : Type*} [Semiring B] [DecidableEq B] [Fintype ι]
    (y : ι → B) : uniqueDecode (⊥ : LinearCode B ι) y = 0 := by
  have hmin : Set.hammingMinDist ((⊥ : LinearCode B ι) : Set (ι → B)) = 0 :=
    Set.hammingMinDist_eq_zero_of_subsingleton fun x hx z hz ↦ by
      simp only [SetLike.mem_coe, Submodule.mem_bot] at hx hz
      rw [hx, hz]
  rw [uniqueDecode_def]
  split_ifs with h
  · exfalso
    obtain ⟨_, _, hc⟩ := h
    rw [hmin] at hc
    omega
  · rfl

theorem uniqueDecode_eq_of_two_mul_hammingDist_lt {B ι : Type*} [Semiring B] [DecidableEq B]
    [Fintype ι] {C : LinearCode B ι} {c y : ι → B} (hc : c ∈ C)
    (hlt : 2 * hammingDist c y < Set.hammingMinDist (C : Set (ι → B))) :
    uniqueDecode C y = c := by
  rw [uniqueDecode_def]
  split_ifs with h
  · have hc' := Classical.choose_spec h
    let r := max (hammingDist (Classical.choose h) y) (hammingDist c y)
    have hr : 2 * r < Set.hammingMinDist (C : Set (ι → B)) := by
      dsimp [r]
      rcases le_total (hammingDist (Classical.choose h) y) (hammingDist c y) with hle | hle
      · rw [max_eq_right hle]
        exact hlt
      · rw [max_eq_left hle]
        exact hc'.2
    exact eq_of_two_mul_hammingDist_lt_hammingMinDist hc'.1 hc (le_max_left _ _)
      (le_max_right _ _) hr
  · exact absurd ⟨c, hc, hlt⟩ h

theorem uniqueDecode_eq_of_le_of_two_mul_lt {B ι : Type*} [Semiring B] [DecidableEq B]
    [Fintype ι] {C : LinearCode B ι} {c y : ι → B} {r : ℕ} (hc : c ∈ C)
    (hdist : hammingDist c y ≤ r) (hlt : 2 * r < Set.hammingMinDist (C : Set (ι → B))) :
    uniqueDecode C y = c :=
  uniqueDecode_eq_of_two_mul_hammingDist_lt hc (by omega)

/-- Unique decoding on a functional Goppa code `C(D, H)`: if `f ∈ L(H)`, `d(ev(f), y) ≤ r`,
and `2 * r < |ι| - deg H`, then `deg H < |ι|` (injective evaluation) and `uniqueDecode` recovers
`ev(f)` exactly. -/
theorem uniqueDecode_goppaEvalLinearMap_eq {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [DecidableEq B] [Fintype ι] (hF : IsFunctionField B K) {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) {H : Divisor B K}
    (hH : ∀ i, H.coeff (P i) = 0) (f : riemannRochSpace H) (y : ι → B) (r : ℕ)
    (hdist : hammingDist (Divisor.goppaEvalLinearMap hP hH f) y ≤ r)
    (hr : (2 * r : ℤ) < Fintype.card ι - Divisor.degree H) :
    Divisor.degree H < Fintype.card ι ∧
      uniqueDecode (Divisor.goppaEvalCode hP hH) y = Divisor.goppaEvalLinearMap hP hH f := by
  refine ⟨by omega, ?_⟩
  by_cases hbot : Divisor.goppaEvalCode hP hH = ⊥
  · have hf0 : Divisor.goppaEvalLinearMap hP hH f = 0 := by
      have hmem : Divisor.goppaEvalLinearMap hP hH f ∈ Divisor.goppaEvalCode hP hH :=
        Divisor.mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    rw [hbot, uniqueDecode_bot, hf0]
  · have hmin : (Fintype.card ι : ℤ) - Divisor.degree H ≤
        (Set.hammingMinDist (Divisor.goppaEvalCode hP hH : Set (ι → B)) : ℤ) :=
      Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hH hbot
    have hlt : 2 * hammingDist (Divisor.goppaEvalLinearMap hP hH f) y <
        Set.hammingMinDist (Divisor.goppaEvalCode hP hH : Set (ι → B)) := by
      omega
    exact uniqueDecode_eq_of_two_mul_hammingDist_lt
      (Divisor.mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩) hlt

end UniqueDecoding

section FractionalDirectDecoding

/-- Repaired fractional direct decoding radius
`\lfloor (n - (deg G + (l - m) maxPoleDeg) - 1) / 2 \rfloor` from Equation `\label{e_value}` of
`arXiv:2404.07201v1`. -/
@[expose] def fractionalDirectDecodeRadius (l m n : ℕ) (degG maxPoleDeg : ℤ) : ℤ :=
  ((n : ℤ) - (degG + ((l - m : ℕ) : ℤ) * maxPoleDeg) - 1) / 2

theorem fractionalDirectDecodeRadius_def (l m n : ℕ) (degG maxPoleDeg : ℤ) :
    fractionalDirectDecodeRadius l m n degG maxPoleDeg =
      ((n : ℤ) - (degG + ((l - m : ℕ) : ℤ) * maxPoleDeg) - 1) / 2 :=
  rfl

/-- Maximum degree of the pole divisors `(p_t)_∞` over `t : Fin m` (for `0 < m`). -/
@[expose] noncomputable def maxPoleDegree {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {m : ℕ} (hm0 : 0 < m) (p : Fin m → K) : ℤ :=
  (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    fun t ↦ Divisor.degree (poleDivisor hK (p t))

theorem maxPoleDegree_def {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {m : ℕ} (hm0 : 0 < m) (p : Fin m → K) :
    maxPoleDegree hK hm0 p =
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
        fun t ↦ Divisor.degree (poleDivisor hK (p t)) :=
  rfl

theorem degree_poleDivisor_le_maxPoleDegree {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {m : ℕ} (hm0 : 0 < m) (p : Fin m → K) (t : Fin m) :
    Divisor.degree (poleDivisor hK (p t)) ≤ maxPoleDegree hK hm0 p :=
  Finset.le_sup' (fun s : Fin m ↦ Divisor.degree (poleDivisor hK (p s))) (Finset.mem_univ t)

theorem maxPoleDegree_nonneg {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {m : ℕ} (hm0 : 0 < m) (p : Fin m → K) :
    0 ≤ maxPoleDegree hK hm0 p := by
  let t0 : Fin m := ⟨0, hm0⟩
  exact (Divisor.degree_nonneg (poleDivisor_nonneg hK (p t0))).trans
    (degree_poleDivisor_le_maxPoleDegree hK hm0 p t0)

theorem coeff_virtualProjDivisor_eq_zero {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {G : Divisor B K} {l m : ℕ} {p : K} {Q : Place B K}
    (hG : G.coeff Q = 0) (hpQ : p ∈ Q.integers) :
    (virtualProjDivisor hK G l m p).coeff Q = 0 := by
  have hp_pole : (poleDivisor hK p).coeff Q = 0 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [coeff_poleDivisor hK hp0, max_eq_right_iff, neg_nonpos]
      exact (Q.mem_integers_iff_ord_nonneg).mp hpQ
  rw [virtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, hG, hp_pole,
    mul_zero, add_zero]

theorem degree_virtualProjDivisor {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) (G : Divisor B K) (l m : ℕ) (p : K) :
    Divisor.degree (virtualProjDivisor hK G l m p) =
      Divisor.degree G + ((l - m : ℕ) : ℤ) * Divisor.degree (poleDivisor hK p) := by
  rw [virtualProjDivisor_def, Divisor.degree_add, Divisor.degree_zsmul]

theorem degree_le_degree_virtualProjDivisor {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) (G : Divisor B K) (l m : ℕ) (p : K) :
    Divisor.degree G ≤ Divisor.degree (virtualProjDivisor hK G l m p) := by
  rw [degree_virtualProjDivisor]
  have hnonneg : 0 ≤ ((l - m : ℕ) : ℤ) * Divisor.degree (poleDivisor hK p) :=
    mul_nonneg (Nat.cast_nonneg _) (Divisor.degree_nonneg (poleDivisor_nonneg hK p))
  omega

theorem two_mul_lt_sub_degree_virtualProjDivisor_of_le_radius {B K : Type*} [Field B] [Field K]
    [Algebra B K] (hK : IsFunctionField B K) (G : Divisor B K) {l m n r : ℕ}
    (hm0 : 0 < m) (p : Fin m → K)
    (hr : (r : ℤ) ≤ fractionalDirectDecodeRadius l m n (Divisor.degree G)
      (maxPoleDegree hK hm0 p)) :
    (∀ t : Fin m, (2 * r : ℤ) < (n : ℤ) - Divisor.degree (virtualProjDivisor hK G l m (p t))) ∧
      Divisor.degree G < n := by
  rw [fractionalDirectDecodeRadius_def] at hr
  have hbound : (2 * r : ℤ) <
      (n : ℤ) - (Divisor.degree G + ((l - m : ℕ) : ℤ) * maxPoleDegree hK hm0 p) := by
    omega
  have hrow : ∀ t : Fin m,
      (2 * r : ℤ) < (n : ℤ) - Divisor.degree (virtualProjDivisor hK G l m (p t)) := by
    intro t
    have hpt : ((l - m : ℕ) : ℤ) * Divisor.degree (poleDivisor hK (p t)) ≤
        ((l - m : ℕ) : ℤ) * maxPoleDegree hK hm0 p :=
      mul_le_mul_of_nonneg_left (degree_poleDivisor_le_maxPoleDegree hK hm0 p t)
        (Nat.cast_nonneg _)
    rw [degree_virtualProjDivisor]
    omega
  refine ⟨hrow, ?_⟩
  let t0 : Fin m := ⟨0, hm0⟩
  have h0 := hrow t0
  have hG_le := degree_le_degree_virtualProjDivisor hK G l m (p t0)
  omega

/-- Step 2 of direct fractional decoding on a single row `y : κ → B`: unique-decodes `y` in
`C(D, G + (l - m)(p_t)_∞)` and lifts the resulting codeword along `goppaEvalLinearMap` to an
element of `L(G + (l - m)(p_t)_∞)`. -/
@[expose] noncomputable def decodeVirtualProjRow {B K κ : Type*} [Field B] [Field K] [Algebra B K]
    [DecidableEq B] [Fintype κ] (hK : IsFunctionField B K) {Q : κ → Place B K}
    (hQ : ∀ j, (Q j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (Q j) = 0)
    (l : ℕ) {m : ℕ} (p : Fin m → K) (hpQ : ∀ t : Fin m, ∀ j : κ, p t ∈ (Q j).integers)
    (t : Fin m) (y : κ → B) :
    riemannRochSpace (virtualProjDivisor hK G l m (p t)) :=
  Classical.choose (Divisor.mem_goppaEvalCode_iff.mp
    (uniqueDecode_mem (Divisor.goppaEvalCode (G := virtualProjDivisor hK G l m (p t)) hQ
      (fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j))) y))

theorem decodeVirtualProjRow_def {B K κ : Type*} [Field B] [Field K] [Algebra B K]
    [DecidableEq B] [Fintype κ] (hK : IsFunctionField B K) {Q : κ → Place B K}
    (hQ : ∀ j, (Q j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (Q j) = 0)
    (l : ℕ) {m : ℕ} (p : Fin m → K) (hpQ : ∀ t : Fin m, ∀ j : κ, p t ∈ (Q j).integers)
    (t : Fin m) (y : κ → B) :
    decodeVirtualProjRow hK hQ hG l p hpQ t y =
      Classical.choose (Divisor.mem_goppaEvalCode_iff.mp
        (uniqueDecode_mem (Divisor.goppaEvalCode (G := virtualProjDivisor hK G l m (p t)) hQ
          (fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j))) y)) :=
  rfl

theorem goppaEvalLinearMap_decodeVirtualProjRow {B K κ : Type*} [Field B] [Field K] [Algebra B K]
    [DecidableEq B] [Fintype κ] (hK : IsFunctionField B K) {Q : κ → Place B K}
    (hQ : ∀ j, (Q j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (Q j) = 0)
    (l : ℕ) {m : ℕ} (p : Fin m → K) (hpQ : ∀ t : Fin m, ∀ j : κ, p t ∈ (Q j).integers)
    (t : Fin m) (y : κ → B) :
    Divisor.goppaEvalLinearMap hQ
        (fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j))
        (decodeVirtualProjRow hK hQ hG l p hpQ t y) =
      uniqueDecode (Divisor.goppaEvalCode (G := virtualProjDivisor hK G l m (p t)) hQ
        (fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j))) y :=
  Classical.choose_spec (Divisor.mem_goppaEvalCode_iff.mp
    (uniqueDecode_mem (Divisor.goppaEvalCode (G := virtualProjDivisor hK G l m (p t)) hQ
      (fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j))) y))

section SolverAndProcedures

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- When row `y` is within radius `r` of `virtualProjEvalLinearMap ... f` and
`2 * r < |κ| - deg(G + (l - m)(p_t)_∞)`, `decodeVirtualProjRow` recovers `virtualProjLinearMap`
on `f` exactly. -/
theorem decodeVirtualProjRow_eq_virtualProjLinearMap {κ : Type*} [DecidableEq B] [Fintype κ]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {Q : κ → Place B K} (hQinj : Function.Injective Q)
    (hQ : ∀ j, (Q j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (Q j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpQ : ∀ t : Fin m, ∀ j : κ, p t ∈ (Q j).integers) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (y : κ → B) (r : ℕ)
    (hdist : hammingDist (virtualProjEvalLinearMap hexK hcc hK hQ hG hm ζ p t (hpQ t) f) y ≤ r)
    (hr : (2 * r : ℤ) < Fintype.card κ - Divisor.degree (virtualProjDivisor hK G l m (p t))) :
    decodeVirtualProjRow hK hQ hG l p hpQ t y =
      virtualProjLinearMap hexK hcc hK G hm ζ p t f := by
  let hGt : ∀ j : κ, (virtualProjDivisor hK G l m (p t)).coeff (Q j) = 0 :=
    fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpQ t j)
  let vf := virtualProjLinearMap hexK hcc hK G hm ζ p t f
  have hev_eq : Divisor.goppaEvalLinearMap hQ hGt vf =
      virtualProjEvalLinearMap hexK hcc hK hQ hG hm ζ p t (hpQ t) f :=
    funext fun j ↦ by
      rw [Divisor.goppaEvalLinearMap_apply, virtualProjEvalLinearMap_apply]
      rfl
  obtain ⟨hdeg, hdec⟩ := uniqueDecode_goppaEvalLinearMap_eq hK hQinj hQ hGt vf y r
    (by simpa [hev_eq] using hdist) hr
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hQinj hQ hGt hdeg
  apply hinj
  rw [goppaEvalLinearMap_decodeVirtualProjRow]
  exact hdec

/-- Step 3 of direct fractional decoding: given decoded rational functions `T : Fin m → K`,
solves for a section `f ∈ L_l(G)` satisfying `T_t(f) = T t` for all `t : Fin m` (returning `0`
if no such section exists). -/
@[expose] noncomputable def solveFromVirtualProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (T : Fin m → K) : riemannRochSpace (Divisor.conorm F K_l G) :=
  @dite _ (∃ f : riemannRochSpace (Divisor.conorm F K_l G),
      ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f = T t)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem solveFromVirtualProj_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (T : Fin m → K) :
    solveFromVirtualProj hexK hcc hK G hm ζ p T =
      @dite _ (∃ f : riemannRochSpace (Divisor.conorm F K_l G),
          ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f = T t)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

theorem solveFromVirtualProj_eq {ι : Type*} (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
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
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (T : Fin m → K)
    (hT : ∀ t : Fin m, T t = virtualProjFun hexK hcc hK hm ζ p t f) :
    solveFromVirtualProj hexK hcc hK G hm ζ p T = f := by
  rw [solveFromVirtualProj_def]
  split_ifs with h
  · have hf' := Classical.choose_spec h
    exact eq_of_virtualProjFun_eq hK hexK hcc hP hG hinjEval hm0 hm hDual p hpt0 hpP A hAnn
      hIsub hI (fun t ↦ (hf' t).trans (hT t))
  · exact absurd ⟨f, fun t ↦ (hT t).symm⟩ h

/-- Steps 2–3 operating strictly from a downloaded `Fin m → κ → B` matrix `π` along column map
`col : κ → ι`, recovering a section in `L_l(G)`. -/
@[expose] noncomputable def fractionalDirectDecodeSectionFromColArray {ι κ : Type*}
    [DecidableEq B] [Fintype κ] (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers) (col : κ → ι) (π : Fin m → κ → B) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  let T : Fin m → K := fun t ↦
    (decodeVirtualProjRow hK (fun j ↦ hP (col j)) (fun j ↦ hG (col j)) l p
      (fun s j ↦ hpP s (col j)) t (π t) : K)
  solveFromVirtualProj hexK hcc hK G hm ζ p T

/-- Steps 2–3 operating strictly from a downloaded `Fin m → κ → B` matrix `π` along column map
`col : κ → ι`, returning the full decoded codeword in `ι → F`. -/
@[expose] noncomputable def fractionalDirectDecodeFromColArray {ι κ : Type*} [DecidableEq B]
    [Fintype κ] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (col : κ → ι) (π : Fin m → κ → B) : ι → F :=
  Divisor.goppaEvalLinearMap
    (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))
    (fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP col π)

/-- Steps 2–3 operating strictly from a full `Fin m → ι → B` downloaded matrix `π`, recovering
a section in `L_l(G)`. -/
@[expose] noncomputable def fractionalDirectDecodeSectionFromArray {ι : Type*} [DecidableEq B]
    [Fintype ι] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (π : Fin m → ι → B) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP id π

/-- Steps 2–3 operating strictly from a full `Fin m → ι → B` downloaded matrix `π`, returning the
decoded codeword in `ι → F`. -/
@[expose] noncomputable def fractionalDirectDecodeFromArray {ι : Type*} [DecidableEq B]
    [Fintype ι] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (π : Fin m → ι → B) : ι → F :=
  fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP id π

/-- Complete 3-step direct fractional decoder recovering `f ∈ L_l(G)` from `m * |ι|` downloaded
`B`-entries of `w : ι → F`. -/
@[expose] noncomputable def fractionalDirectDecodeSection {ι : Type*} [DecidableEq B]
    [Fintype ι] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (w : ι → F) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  let pVal : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
  fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG hm ζ p hpP
    (directDownloadArray hm ζ pVal w)

/-- Complete 3-step direct fractional decoder recovering `ev(f) : ι → F` from `m * |ι|`
downloaded `B`-entries of `w : ι → F`. -/
@[expose] noncomputable def fractionalDirectDecode {ι : Type*} [DecidableEq B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (w : ι → F) : ι → F :=
  let pVal : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
  fractionalDirectDecodeFromArray hexK hcc hK hP hG hm ζ p hpP
    (directDownloadArray hm ζ pVal w)

/-- Complete 3-step direct fractional decoder recovering `f ∈ L_l(G)` using only the `m * |S|`
downloaded `B`-entries at columns `S : Finset ι`. -/
@[expose] noncomputable def fractionalDirectDecodeSectionOn {ι : Type*} [DecidableEq B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (S : Finset ι) (w : ι → F) :
    riemannRochSpace (Divisor.conorm F K_l G) :=
  let pVal : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
  let πS : Fin m → ↥S → B := fun t j ↦ directDownloadArray hm ζ pVal w t j.1
  fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP Subtype.val πS

/-- Complete 3-step direct fractional decoder recovering the full codeword `ev(f) : ι → F` using
only the `m * |S|` downloaded `B`-entries at columns `S : Finset ι`. -/
@[expose] noncomputable def fractionalDirectDecodeOn {ι : Type*} [DecidableEq B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (S : Finset ι) (w : ι → F) : ι → F :=
  let pVal : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
  let πS : Fin m → ↥S → B := fun t j ↦ directDownloadArray hm ζ pVal w t j.1
  fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP Subtype.val πS

theorem fractionalDirectDecodeSectionFromColArray_def {ι κ : Type*} [DecidableEq B] [Fintype κ]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (col : κ → ι) (π : Fin m → κ → B) :
    fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP col π =
      solveFromVirtualProj hexK hcc hK G hm ζ p (fun t ↦
        (decodeVirtualProjRow hK (fun j ↦ hP (col j)) (fun j ↦ hG (col j)) l p
          (fun s j ↦ hpP s (col j)) t (π t) : K)) :=
  rfl

theorem fractionalDirectDecodeFromColArray_def {ι κ : Type*} [DecidableEq B] [Fintype κ]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (col : κ → ι) (π : Fin m → κ → B) :
    fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP col π =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))
        (fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP col π) :=
  rfl

theorem fractionalDirectDecodeSectionFromArray_def {ι : Type*} [DecidableEq B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (π : Fin m → ι → B) :
    fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG hm ζ p hpP π =
      fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP id π :=
  rfl

theorem fractionalDirectDecodeFromArray_def {ι : Type*} [DecidableEq B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (π : Fin m → ι → B) :
    fractionalDirectDecodeFromArray hexK hcc hK hP hG hm ζ p hpP π =
      fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP id π :=
  rfl

theorem fractionalDirectDecodeSection_def {ι : Type*} [DecidableEq B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (w : ι → F) :
    fractionalDirectDecodeSection hexK hcc hK hP hG hm ζ p hpP w =
      fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG hm ζ p hpP
        (directDownloadArray hm ζ
          (fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) w) :=
  rfl

theorem fractionalDirectDecode_def {ι : Type*} [DecidableEq B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (w : ι → F) :
    fractionalDirectDecode hexK hcc hK hP hG hm ζ p hpP w =
      fractionalDirectDecodeFromArray hexK hcc hK hP hG hm ζ p hpP
        (directDownloadArray hm ζ
          (fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) w) :=
  rfl

theorem fractionalDirectDecodeSectionOn_def {ι : Type*} [DecidableEq B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (S : Finset ι) (w : ι → F) :
    fractionalDirectDecodeSectionOn hexK hcc hK hP hG hm ζ p hpP S w =
      fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP
        (Subtype.val : ↥S → ι)
        (fun t j ↦ directDownloadArray hm ζ
          (fun s i ↦ (P i).evalAtRational (hP i) ⟨p s, hpP s i⟩) w t j.1) :=
  rfl

theorem fractionalDirectDecodeOn_def {ι : Type*} [DecidableEq B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {l m : ℕ} (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (S : Finset ι) (w : ι → F) :
    fractionalDirectDecodeOn hexK hcc hK hP hG hm ζ p hpP S w =
      fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP
        (Subtype.val : ↥S → ι)
        (fun t j ↦ directDownloadArray hm ζ
          (fun s i ↦ (P i).evalAtRational (hP i) ⟨p s, hpP s i⟩) w t j.1) :=
  rfl

/-- Master recovery theorem from downloaded columns `col : κ → ι`: if each downloaded row `π t`
is within distance `r` of `(virtualProjEvalLinearMap ... f) ∘ col` and
`(r : ℤ) ≤ fractionalDirectDecodeRadius l m |κ| (deg G) (maxPoleDegree hK hm0 p)`, then
`fractionalDirectDecodeSectionFromColArray` recovers `f` exactly. -/
theorem fractionalDirectDecodeSectionFromColArray_eq {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq B] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (col : κ → ι) (hcol : Function.Injective col)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (π : Fin m → κ → B) (r : ℕ)
    (hdist : ∀ t : Fin m, hammingDist
      (virtualProjEvalLinearMap hexK hcc hK (fun j ↦ hP (col j)) (fun j ↦ hG (col j))
        hm ζ p t (fun j ↦ hpP t (col j)) f) (π t) ≤ r)
    (hr : (r : ℤ) ≤ fractionalDirectDecodeRadius l m (Fintype.card κ) (Divisor.degree G)
      (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP col π = f := by
  let _ := Fintype.ofFinite ι
  obtain ⟨hrow, hdegG_lt⟩ := two_mul_lt_sub_degree_virtualProjDivisor_of_le_radius hK G hm0 p hr
  have hcard : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective col hcol
  have hdegG : Divisor.degree G < Fintype.card ι := by omega
  have hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG) :=
    Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP hG hdegG
  have hT : ∀ t : Fin m,
      (decodeVirtualProjRow hK (fun j ↦ hP (col j)) (fun j ↦ hG (col j)) l p
        (fun s j ↦ hpP s (col j)) t (π t) : K) =
        virtualProjFun hexK hcc hK hm ζ p t f := by
    intro t
    have hsec := decodeVirtualProjRow_eq_virtualProjLinearMap hexK hcc hK
      (hPinj.comp hcol) (fun j ↦ hP (col j)) (fun j ↦ hG (col j)) hm ζ p
      (fun s j ↦ hpP s (col j)) t f (π t) r (hdist t) (hrow t)
    simpa [coe_virtualProjLinearMap] using congrArg Subtype.val hsec
  rw [fractionalDirectDecodeSectionFromColArray_def]
  exact solveFromVirtualProj_eq hexK hcc hK hP hG hinjEval hm0 hm hDual p hpt0 hpP A hAnn
    hIsub hI f _ hT

theorem fractionalDirectDecodeFromColArray_eq_goppaEval {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq B] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (col : κ → ι) (hcol : Function.Injective col)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (π : Fin m → κ → B) (r : ℕ)
    (hdist : ∀ t : Fin m, hammingDist
      (virtualProjEvalLinearMap hexK hcc hK (fun j ↦ hP (col j)) (fun j ↦ hG (col j))
        hm ζ p t (fun j ↦ hpP t (col j)) f) (π t) ≤ r)
    (hr : (r : ℤ) ≤ fractionalDirectDecodeRadius l m (Fintype.card κ) (Divisor.degree G)
      (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeFromColArray hexK hcc hK hP hG hm ζ p hpP col π =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
  rw [fractionalDirectDecodeFromColArray_def,
    fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual p hpt0
      hpP A hAnn hIsub hI col hcol f π r hdist hr]

/-- Array-level repaired Theorem `\label{T:main_decoding}` with an arbitrary `pVal` table
agreeing with `p_t(P_j)`. -/
theorem fractionalDirectDecodeFromArray_directDownloadArray_eq_goppaEval {ι : Type*} [Fintype ι]
    [DecidableEq B] [DecidableEq F] (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {P : ι → Place B K} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeFromArray hexK hcc hK hP hG hm ζ p hpP
        (directDownloadArray hm ζ pVal w) =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
  refine fractionalDirectDecodeFromColArray_eq_goppaEval hexK hcc hK hPinj hP hG hm0 hm hDual
    p hpt0 hpP A hAnn hIsub hI id Function.injective_id f (directDownloadArray hm ζ pVal w)
    (hammingNorm e) (fun t ↦ ?_) herr
  rw [hammingDist_comm]
  exact hammingDist_directDownloadArray_le hexK hcc hK hP hG hm hDual p hpP pVal hpVal f e w hw t

/-- Repaired Theorem `\label{T:main_decoding}` (section recovery on full `ι` from `m * |ι|`
base-field entries). -/
theorem fractionalDirectDecodeSection_eq {ι : Type*} [Fintype ι] [DecidableEq B] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeSection hexK hcc hK hP hG hm ζ p hpP w = f := by
  refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
    p hpt0 hpP A hAnn hIsub hI id Function.injective_id f _ (hammingNorm e) (fun t ↦ ?_) herr
  rw [hammingDist_comm]
  exact hammingDist_directDownloadArray_le hexK hcc hK hP hG hm hDual p hpP _
    (fun _ _ ↦ rfl) f e w hw t

/-- Repaired Theorem `\label{T:main_decoding}` (codeword recovery on full `ι` from `m * |ι|`
downloaded `B`-entries). -/
theorem fractionalDirectDecode_eq_goppaEval {ι : Type*} [Fintype ι] [DecidableEq B]
    [DecidableEq F] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecode hexK hcc hK hP hG hm ζ p hpP w =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f :=
  fractionalDirectDecodeFromArray_directDownloadArray_eq_goppaEval hexK hcc hK hPinj hP hG hm0 hm
    hDual p hpt0 hpP _ (fun _ _ ↦ rfl) A hAnn hIsub hI f e w hw herr

/-- Repaired Theorem `\label{T:main_decoding}` on a subset `S : Finset ι` (section recovery from
`m * S.card` downloaded `B`-entries using radius `fractionalDirectDecodeRadius` with `S.card`). -/
theorem fractionalDirectDecodeSectionOn_eq {ι : Type*} [Fintype ι] [DecidableEq B] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (S : Finset ι) (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m S.card (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeSectionOn hexK hcc hK hP hG hm ζ p hpP S w = f := by
  refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
    p hpt0 hpP A hAnn hIsub hI Subtype.val Subtype.coe_injective f _ (hammingNorm e)
    (fun t ↦ ?_) (by simpa [Fintype.card_coe] using herr)
  rw [hammingDist_comm]
  exact hammingDist_directDownloadArray_subtype_le hexK hcc hK hP hG hm hDual p hpP _
    (fun _ _ ↦ rfl) S f e w hw t

/-- Repaired Theorem `\label{T:main_decoding}` on a subset `S : Finset ι` (full codeword recovery
in `ι → F` from only `m * S.card` downloaded `B`-entries). -/
theorem fractionalDirectDecodeOn_eq_goppaEval {ι : Type*} [Fintype ι] [DecidableEq B]
    [DecidableEq F] (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (S : Finset ι) (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m S.card (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeOn hexK hcc hK hP hG hm ζ p hpP S w =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
  exact congrArg (Divisor.goppaEvalLinearMap _ _)
    (fractionalDirectDecodeSectionOn_eq hexK hcc hK hPinj hP hG hm0 hm hDual p hpt0 hpP A hAnn
      hIsub hI S f e w hw herr)

/-- Uniqueness of `f` (and `ev(f)`) from the downloaded array `π(w)` (`\label{T:main_decoding}`):
if `w = ev(f) + e` and `w' = ev(f') + e'` both satisfy the radius bound and have identical
downloaded arrays `π(w) = π(w')`, then `f = f'` and `ev(f) = ev(f')`. -/
theorem directDownloadArray_eq_unique {ι : Type*} [Fintype ι] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)} {e e' w w' : ι → F}
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (hw' : w' = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' + e')
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p))
    (herr' : (hammingNorm e' : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p))
    (harr : directDownloadArray hm ζ pVal w = directDownloadArray hm ζ pVal w') :
    f = f' ∧
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' := by
  classical
  have hf1 : fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG hm ζ p hpP
      (directDownloadArray hm ζ pVal w) = f := by
    refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
      p hpt0 hpP A hAnn hIsub hI id Function.injective_id f _ (hammingNorm e)
      (fun t ↦ ?_) herr
    rw [hammingDist_comm]
    exact hammingDist_directDownloadArray_le hexK hcc hK hP hG hm hDual p hpP pVal hpVal
      f e w hw t
  have hf2 : fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG hm ζ p hpP
      (directDownloadArray hm ζ pVal w') = f' := by
    refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
      p hpt0 hpP A hAnn hIsub hI id Function.injective_id f' _ (hammingNorm e')
      (fun t ↦ ?_) herr'
    rw [hammingDist_comm]
    exact hammingDist_directDownloadArray_le hexK hcc hK hP hG hm hDual p hpP pVal hpVal
      f' e' w' hw' t
  have hfeq : f = f' := by rw [← hf1, harr, hf2]
  exact ⟨hfeq, congrArg (Divisor.goppaEvalLinearMap _ _) hfeq⟩

/-- Subset version of `directDownloadArray_eq_unique`: agreement of the `m * S.card` downloaded
entries at columns `S : Finset ι` uniquely determines `f` and `ev(f)` within the length-`S.card`
fractional decoding radius. -/
theorem directDownloadArray_eq_unique_on {ι : Type*} [Fintype ι] [DecidableEq F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (pVal : Fin m → ι → B)
    (hpVal : ∀ t j, pVal t j = (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (S : Finset ι) {f f' : riemannRochSpace (Divisor.conorm F K_l G)} {e e' w w' : ι → F}
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (hw' : w' = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' + e')
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m S.card (Divisor.degree G)
        (maxPoleDegree hK hm0 p))
    (herr' : (hammingNorm e' : ℤ) ≤
      fractionalDirectDecodeRadius l m S.card (Divisor.degree G)
        (maxPoleDegree hK hm0 p))
    (harr : ∀ t : Fin m, ∀ j ∈ S,
      directDownloadArray hm ζ pVal w t j = directDownloadArray hm ζ pVal w' t j) :
    f = f' ∧
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' := by
  classical
  have harrS : (fun t (j : ↥S) ↦ directDownloadArray hm ζ pVal w t j.1) =
      (fun t (j : ↥S) ↦ directDownloadArray hm ζ pVal w' t j.1) := by
    ext t j
    exact harr t j.1 j.2
  have hf1 : fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP Subtype.val
      (fun t (j : ↥S) ↦ directDownloadArray hm ζ pVal w t j.1) = f := by
    refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
      p hpt0 hpP A hAnn hIsub hI Subtype.val Subtype.coe_injective f _ (hammingNorm e)
      (fun t ↦ ?_) (by simpa [Fintype.card_coe] using herr)
    rw [hammingDist_comm]
    exact hammingDist_directDownloadArray_subtype_le hexK hcc hK hP hG hm hDual p hpP pVal hpVal
      S f e w hw t
  have hf2 : fractionalDirectDecodeSectionFromColArray hexK hcc hK hP hG hm ζ p hpP Subtype.val
      (fun t (j : ↥S) ↦ directDownloadArray hm ζ pVal w' t j.1) = f' := by
    refine fractionalDirectDecodeSectionFromColArray_eq hexK hcc hK hPinj hP hG hm0 hm hDual
      p hpt0 hpP A hAnn hIsub hI Subtype.val Subtype.coe_injective f' _ (hammingNorm e')
      (fun t ↦ ?_) (by simpa [Fintype.card_coe] using herr')
    rw [hammingDist_comm]
    exact hammingDist_directDownloadArray_subtype_le hexK hcc hK hP hG hm hDual p hpP pVal hpVal
      S f' e' w' hw' t
  have hfeq : f = f' := by rw [← hf1, harrS, hf2]
  exact ⟨hfeq, congrArg (Divisor.goppaEvalLinearMap _ _) hfeq⟩

/-- Repaired Corollary (lines 466–473 of `FDONTC.tex`): replacing the information-set hypothesis
with `S ⊆ ⋃ t, A_t`, `deg G ≤ |S|`, and `(∑_{j ∈ S} P_j) - G` not principal,
`fractionalDirectDecode` recovers `ev(f)` from `m * |ι|` downloaded `B`-entries. -/
theorem fractionalDirectDecode_eq_goppaEval_of_not_principal {ι : Type*} [Fintype ι]
    [DecidableEq B] [DecidableEq F] (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {P : ι → Place B K} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    (S : Finset ι) (hSsub : (S : Set ι) ⊆ ⋃ t : Fin m, A t)
    (hdegS : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m (Fintype.card ι) (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecode hexK hcc hK hP hG hm ζ p hpP w =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
  obtain ⟨I, hIS, hIinfo⟩ :=
    exists_isInformationSet_extension_subset_of_not_principal hK hexK hcc hPinj hP hG S hdegS hnp
  exact fractionalDirectDecode_eq_goppaEval hexK hcc hK hPinj hP hG hm0 hm hDual p hpt0 hpP A
    hAnn (fun j hj ↦ hSsub (hIS hj)) hIinfo f e w hw herr

/-- Subset version of the repaired Corollary: using only `m * S.card` downloaded `B`-entries at
columns `S` with `S ⊆ ⋃ t, A_t`, `deg G ≤ |S|`, and `(∑_{j ∈ S} P_j) - G` not principal,
`fractionalDirectDecodeOn` recovers the full codeword `ev(f)` within the length-`S.card`
decoding radius. -/
theorem fractionalDirectDecodeOn_eq_goppaEval_of_not_principal {ι : Type*} [Fintype ι]
    [DecidableEq B] [DecidableEq F] (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {P : ι → Place B K} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    (S : Finset ι) (hSsub : (S : Set ι) ⊆ ⋃ t : Fin m, A t)
    (hdegS : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (e w : ι → F)
    (hw : w = Divisor.goppaEvalLinearMap
      (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e)
    (herr : (hammingNorm e : ℤ) ≤
      fractionalDirectDecodeRadius l m S.card (Divisor.degree G)
        (maxPoleDegree hK hm0 p)) :
    fractionalDirectDecodeOn hexK hcc hK hP hG hm ζ p hpP S w =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f := by
  obtain ⟨I, hIS, hIinfo⟩ :=
    exists_isInformationSet_extension_subset_of_not_principal hK hexK hcc hPinj hP hG S hdegS hnp
  exact fractionalDirectDecodeOn_eq_goppaEval hexK hcc hK hPinj hP hG hm0 hm hDual p hpt0 hpP A
    hAnn (fun j hj ↦ hSsub (hIS hj)) hIinfo S f e w hw herr

end SolverAndProcedures

end FractionalDirectDecoding

end Papers.arxiv_2404_07201
