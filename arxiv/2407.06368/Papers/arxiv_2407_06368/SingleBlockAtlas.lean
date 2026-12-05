/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06368.SingleBlockModel

import Mathlib.Tactic.FinCases

/-!
# Eventual Identities on a Single Jordan Block

Complete PDE characterization of weak-eventual (pseudoeventual), eventual, and Manin eventual
identities on `singleBlockFManifold n U` under standard Lean axioms.

## Main declarations

* `singleBlockAtlasRHS`, `IsSingleBlockAtlas`, `IsSingleBlockAtlas.restrict`: triangular PDE system.
* `IsSingleBlockAlmostAtlas`, `singleBlock_isPseudoeventualIdentity_iff_almostAtlas`: coordinate
  Hertling–Manin Lie equation on `∂_j, ∂_k`.
* `singleBlock_isPseudoeventualIdentity_iff_atlas`, `singleBlock_isEventualIdentity_iff_atlas`,
  `singleBlock_isEventualIdentity_iff_atlas_of_inv`,
  `singleBlock_isManinEventualIdentity_iff_atlas`: PDE characterizations of eventual identities.
* `singleBlock_dim3_isEventualIdentity_iff`, `singleBlockDim3Explicit`,
  `singleBlockDim3Explicit_isEventualIdentity`: `3`D PDE system and explicit solution family.
* `singleBlock_eventualIdentity_triangular_and_atlas`, `singleBlock_atlas_compat`,
  `singleBlockAtlasRHS_comm`, `singleBlockEuler_isEventualIdentity`,
  `singleBlockDim3RegularInvDomain_nonvacuous`: triangularity, compatibility, Euler & `3`D witness.

## Source correspondence

`main.tex` (`arXiv:2407.06368v1`), Section 2.1 (lines 201–360,
418–438) and Section 2.3 (line 501): Example 2.1 (`\label{Lie_ex3}`–`\label{Ex3_V}`),
Proposition 2.2 (`\label{formofE}`, `\label{Atlas}`–`\label{diffshift}`), Theorem 2.3,
compatibility, and Example 2.5.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Manifold TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

local notation "EuclFin" n => EuclideanSpace ℝ (Fin n)
local notation "IEuclFin" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

private theorem fin_mk_eq {n : ℕ} (a : ℕ) {ha : a < n} (v : Fin n) (h : a = v.1) :
    (⟨a, ha⟩ : Fin n) = v := Fin.ext h

/-! ### 1. Single-Block Triangular Atlas PDE System -/

section AtlasSystem

variable {n : ℕ} {U : Opens (EuclFin n)}
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

/-- Right-hand side of the single-block triangular eventual-identity PDE system (`0`-indexed). -/
def singleBlockAtlasRHS (E_sec : VF) (m l : Fin n) : C^∞⟮IEuclFin n, U; ℝ⟯ :=
  if l.1 ≤ m.1 then (if h : 1 < n ∧ m.1 - l.1 + 1 < n then
      (l.1 : ℝ) • coordDeriv ⟨1, h.1⟩ (compFun E_sec ⟨m.1 - l.1 + 1, h.2⟩) else 0) -
    ((l.1 : ℝ) - 1) • coordDeriv ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩
      (compFun E_sec ⟨m.1 - l.1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩) else 0

/-- Definitional unfolding of `singleBlockAtlasRHS`. -/
theorem singleBlockAtlasRHS_def (E_sec : VF) (m l : Fin n) :
    singleBlockAtlasRHS E_sec m l = if l.1 ≤ m.1 then (if h : 1 < n ∧ m.1 - l.1 + 1 < n then
        (l.1 : ℝ) • coordDeriv ⟨1, h.1⟩ (compFun E_sec ⟨m.1 - l.1 + 1, h.2⟩) else 0) -
      ((l.1 : ℝ) - 1) • coordDeriv ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩
        (compFun E_sec ⟨m.1 - l.1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩) else 0 := (rfl)

/-- Above the diagonal (`m < l`), `singleBlockAtlasRHS E_sec m l` vanishes. -/
theorem singleBlockAtlasRHS_of_gt (E_sec : VF) {m l : Fin n} (h : m.1 < l.1) :
    singleBlockAtlasRHS E_sec m l = 0 := by
  rw [singleBlockAtlasRHS_def, ite_eq_right (Nat.not_le.mpr h)]

/-- For `1 ≤ l ≤ m`, both index bounds hold automatically in `singleBlockAtlasRHS`. -/
theorem singleBlockAtlasRHS_of_le_of_pos (E_sec : VF) {m l : Fin n} (hl : 1 ≤ l.1)
    (hlm : l.1 ≤ m.1) : singleBlockAtlasRHS E_sec m l =
      (l.1 : ℝ) • coordDeriv ⟨1, lt_of_le_of_lt hl (lt_of_le_of_lt hlm m.2)⟩
          (compFun E_sec ⟨m.1 - l.1 + 1, by omega⟩) -
        ((l.1 : ℝ) - 1) • coordDeriv ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩
          (compFun E_sec ⟨m.1 - l.1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩) := by
  rw [singleBlockAtlasRHS_def, ite_eq_left hlm, dite_eq_left ⟨by omega, by omega⟩]

/-- For `l = 0`, `singleBlockAtlasRHS E_sec m l` simplifies to `coordDeriv l (compFun E_sec m)`. -/
theorem singleBlockAtlasRHS_of_eq_zero (E_sec : VF) {m l : Fin n} (hl : l.1 = 0) :
    singleBlockAtlasRHS E_sec m l = coordDeriv l (compFun E_sec m) := by
  rw [singleBlockAtlasRHS_def, ite_eq_left (hl ▸ Nat.zero_le m.1), fin_mk_eq 0 l hl.symm,
    fin_mk_eq (m.1 - l.1) m (by simp [hl])]; split_ifs <;> simp [hl]

/-- For `l = 1 ≤ m`, `singleBlockAtlasRHS E_sec m l` equals `coordDeriv l (compFun E_sec m)`. -/
theorem singleBlockAtlasRHS_of_eq_one (E_sec : VF) {m l : Fin n} (hl : l.1 = 1) (hm : 1 ≤ m.1) :
    singleBlockAtlasRHS E_sec m l = coordDeriv l (compFun E_sec m) := by
  rw [singleBlockAtlasRHS_of_le_of_pos E_sec (by omega) (by omega), fin_mk_eq 1 l hl.symm,
    fin_mk_eq (m.1 - l.1 + 1) m (by omega)]; simp [hl]

/-- Single-block triangular eventual-identity PDE system on `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
def IsSingleBlockAtlas (E_sec : VF) : Prop :=
  ∀ m l : Fin n, coordDeriv l (compFun E_sec m) = singleBlockAtlasRHS E_sec m l

/-- Definitional unfolding of `IsSingleBlockAtlas`. -/
theorem isSingleBlockAtlas_def (E_sec : VF) : IsSingleBlockAtlas E_sec =
    ∀ m l : Fin n, coordDeriv l (compFun E_sec m) = singleBlockAtlasRHS E_sec m l := (rfl)

/-- Equivalence unfolding `IsSingleBlockAtlas`. -/
@[simp, grind =] theorem isSingleBlockAtlas_iff (E_sec : VF) : IsSingleBlockAtlas E_sec ↔
    ∀ m l : Fin n, coordDeriv l (compFun E_sec m) = singleBlockAtlasRHS E_sec m l := Iff.rfl

/-- Strict lower-triangular coordinate dependence: `m < l → ∂_l E^m = 0`. -/
theorem IsSingleBlockAtlas.coordDeriv_eq_zero_of_lt {E_sec : VF} (h : IsSingleBlockAtlas E_sec)
    {m l : Fin n} (hml : m.1 < l.1) : coordDeriv l (compFun E_sec m) = 0 :=
  (h m l).trans (singleBlockAtlasRHS_of_gt E_sec hml)

/-- Lower-triangular recurrence for `1 ≤ l ≤ m` under `IsSingleBlockAtlas`. -/
theorem IsSingleBlockAtlas.coordDeriv_eq_of_le {E_sec : VF} (h : IsSingleBlockAtlas E_sec)
    {m l : Fin n} (hl : 1 ≤ l.1) (hlm : l.1 ≤ m.1) : coordDeriv l (compFun E_sec m) =
      (l.1 : ℝ) • coordDeriv ⟨1, lt_of_le_of_lt hl (lt_of_le_of_lt hlm m.2)⟩
          (compFun E_sec ⟨m.1 - l.1 + 1, by omega⟩) -
        ((l.1 : ℝ) - 1) • coordDeriv ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩
          (compFun E_sec ⟨m.1 - l.1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩) := by
  rw [h m l, singleBlockAtlasRHS_of_le_of_pos E_sec hl hlm]

/-- Restriction along an open inclusion `V ≤ U` preserves `IsSingleBlockAtlas`. -/
theorem IsSingleBlockAtlas.restrict {V : Opens (EuclFin n)} (hVU : V ≤ U) {E_sec : VF}
    (h : IsSingleBlockAtlas E_sec) : IsSingleBlockAtlas (restrictVectorField hVU E_sec) := by
  intro m l; rw [compFun_restrictVectorField, ← restrictSmoothFun_coordDeriv, h m l,
    singleBlockAtlasRHS_def, singleBlockAtlasRHS_def]; split_ifs <;> simp [Algebra.smul_def]

end AtlasSystem

/-! ### 2. Frame Reduction and Coordinate Lie Equation (`AlmostAtlas`) -/

section AbstractBasisPseudoeventual

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem fAlgebroid_isPseudoeventualIdentity_iff_frame {κ : Type*} [Fintype κ]
    (A : FAlgebroid I F V) (e E_sec : Cₛ^∞⟮I; F, V⟯) (B : κ → Cₛ^∞⟮I; F, V⟯)
    (c : Cₛ^∞⟮I; F, V⟯ → κ → C^∞⟮I, M; ℝ⟯) (hspan : ∀ X, ∑ j : κ, c X j • B j = X) :
    A.IsPseudoeventualIdentity e E_sec ↔ ∀ j k : κ,
      A.hertlingManinTensor E_sec (B j) (B k) = A.mul (A.mul (A.bracket e E_sec) (B j)) (B k) := by
  have hadd (Y₁ Y₂ Z : Cₛ^∞⟮I; F, V⟯) : A.hertlingManinTensor E_sec (Y₁ + Y₂) Z =
      A.hertlingManinTensor E_sec Y₁ Z + A.hertlingManinTensor E_sec Y₂ Z := by
    simp only [FAlgebroid.hertlingManinTensor_def, map_add, LinearMap.add_apply]; abel
  have hsmul (f : C^∞⟮I, M; ℝ⟯) (Y Z : Cₛ^∞⟮I; F, V⟯) :
      A.hertlingManinTensor E_sec (f • Y) Z = f • A.hertlingManinTensor E_sec Y Z := by
    rw [FAlgebroid.hertlingManinTensor_def, FAlgebroid.hertlingManinTensor_def, A.mul_smul_left,
      A.bracket_smul_right, A.bracket_smul_right, map_add, LinearMap.add_apply]
    simp only [A.mul_smul_left, smul_sub]; abel
  rw [FAlgebroid.isPseudoeventualIdentity_iff]
  refine ⟨fun h j k ↦ h (B j) (B k), fun hbasis X Y ↦ ?_⟩; classical
  have hy (j : κ) (t : Finset κ) : A.hertlingManinTensor E_sec (B j) (∑ k ∈ t, c Y k • B k) =
      A.mul (A.mul (A.bracket e E_sec) (B j)) (∑ k ∈ t, c Y k • B k) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert k t hk iht =>
      rw [Finset.sum_insert hk, A.hertlingManinTensor_comm, hadd, hsmul,
        A.hertlingManinTensor_comm E_sec (B k), A.hertlingManinTensor_comm E_sec _ (B j),
        iht, hbasis, map_add, A.mul_smul_right]
  have hx (s : Finset κ) :
      A.hertlingManinTensor E_sec (∑ j ∈ s, c X j • B j) (∑ k : κ, c Y k • B k) =
        A.mul (A.mul (A.bracket e E_sec) (∑ j ∈ s, c X j • B j)) (∑ k : κ, c Y k • B k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ihs =>
      rw [Finset.sum_insert hj, hadd, hsmul, hy, ihs, map_add, map_add, LinearMap.add_apply,
        A.mul_smul_right, A.mul_smul_left]
  simpa only [hspan] using hx Finset.univ

end AbstractBasisPseudoeventual

section AlmostAtlasImplicit

variable {n : ℕ} {U : Opens (EuclFin n)}
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

private theorem compFun_bracket_coordField_right (X : VF) (k i : Fin n) :
    compFun ((LieAlgebroid.tangent (IEuclFin n) U).bracket X (coordField U k)) i =
      -coordDeriv k (compFun X i) := by
  have hc (s : Fin n) : coordDeriv s (compFun (coordField U k) i) = 0 := by
    rw [compFun_coordField]; split_ifs <;> simp
  rw [compFun_bracket, Finset.sum_eq_single k (fun s _ hs ↦ by
    rw [hc, mul_zero, compFun_coordField_of_ne U hs, zero_mul, sub_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), hc, mul_zero, compFun_coordField_self, one_mul,
    zero_sub]

private theorem compFun_bracket_coordField_left (k : Fin n) (X : VF) (i : Fin n) :
    compFun ((LieAlgebroid.tangent (IEuclFin n) U).bracket (coordField U k) X) i =
      coordDeriv k (compFun X i) := by
  rw [LieAlgebroid.bracket_swap, compFun_neg, compFun_bracket_coordField_right, neg_neg]

private theorem compFun_singleBlock_mul_coordField_right (X : VF) (k i : Fin n) :
    compFun ((singleBlockFManifold n U).mul X (coordField U k)) i =
      if k.1 ≤ i.1 then compFun X ⟨i.1 - k.1, by omega⟩ else 0 := by
  have hinner (j : Fin n) : (∑ b : Fin n,
      if j.1 + b.1 = i.1 then compFun X j * compFun (coordField U k) b else 0) =
      if j.1 + k.1 = i.1 then compFun X j else 0 := by
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by
      rw [compFun_coordField_of_ne U hb, mul_zero]; split_ifs <;> rfl)
      (fun hk ↦ absurd (Finset.mem_univ k) hk), compFun_coordField_self, mul_one]
  simp_rw [compFun_singleBlock_mul, hinner]; split_ifs with hki
  · exact (Finset.sum_eq_single ⟨i.1 - k.1, by omega⟩
      (fun j _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext (by dsimp; omega)))
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left (by dsimp; omega))
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Coordinate Lie PDE condition on `singleBlockFManifold n U` on coordinate fields `∂_j, ∂_k`. -/
def IsSingleBlockAlmostAtlas (E_sec : VF) : Prop := ∀ i j k : Fin n,
  -(if h : j.1 + k.1 < n then coordDeriv ⟨j.1 + k.1, h⟩ (compFun E_sec i) else 0) +
    (if k.1 ≤ i.1 then coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) else 0) +
    (if j.1 ≤ i.1 then coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) else 0) =
  if h0 : 0 < n ∧ j.1 + k.1 ≤ i.1 then
    coordDeriv ⟨0, h0.1⟩ (compFun E_sec ⟨i.1 - j.1 - k.1, by omega⟩) else 0

/-- Equivalence unfolding `IsSingleBlockAlmostAtlas`. -/
@[simp, grind =] theorem isSingleBlockAlmostAtlas_iff (E_sec : VF) :
    IsSingleBlockAlmostAtlas E_sec ↔ ∀ i j k : Fin n,
      -(if h : j.1 + k.1 < n then coordDeriv ⟨j.1 + k.1, h⟩ (compFun E_sec i) else 0) +
        (if k.1 ≤ i.1 then coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) else 0) +
        (if j.1 ≤ i.1 then coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) else 0) =
      if h0 : 0 < n ∧ j.1 + k.1 ≤ i.1 then
        coordDeriv ⟨0, h0.1⟩ (compFun E_sec ⟨i.1 - j.1 - k.1, by omega⟩) else 0 := Iff.rfl

end AlmostAtlasImplicit

section AlmostAtlasExplicit

variable {n : ℕ} (U : Opens (EuclFin n))
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

/-- Coordinate component of `hertlingManinTensor` on coordinate vector fields `∂_j, ∂_k`. -/
theorem compFun_singleBlock_hertlingManinTensor_coordField (E_sec : VF) (i j k : Fin n) :
    compFun ((singleBlockFManifold n U).tangentFAlgebroid.hertlingManinTensor E_sec
        (coordField U j) (coordField U k)) i =
      -(if h : j.1 + k.1 < n then coordDeriv ⟨j.1 + k.1, h⟩ (compFun E_sec i) else 0) +
        (if k.1 ≤ i.1 then coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) else 0) +
        (if j.1 ≤ i.1 then coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) else 0) := by
  let FM := singleBlockFManifold n U; let L := LieAlgebroid.tangent (IEuclFin n) U
  rw [FAlgebroid.hertlingManinTensor_def,
    congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid,
    congrArg CommAssocAlgebroid.mul FM.tangentFAlgebroid_toCommAssocAlgebroid,
    compFun_sub, compFun_sub]
  have h1 : compFun (L.bracket E_sec (FM.mul (coordField U j) (coordField U k))) i =
      -(if h : j.1 + k.1 < n then coordDeriv ⟨j.1 + k.1, h⟩ (compFun E_sec i) else 0) := by
    rw [singleBlockFManifold_mul_coordField]
    split_ifs with h <;> [exact compFun_bracket_coordField_right E_sec ⟨j.1 + k.1, h⟩ i; simp]
  have h2 : compFun (FM.mul (L.bracket E_sec (coordField U j)) (coordField U k)) i =
      -(if k.1 ≤ i.1 then coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) else 0) := by
    rw [compFun_singleBlock_mul_coordField_right]
    split_ifs with hk <;> [exact compFun_bracket_coordField_right E_sec j _; simp]
  have h3 : compFun (FM.mul (coordField U j) (L.bracket E_sec (coordField U k))) i =
      -(if j.1 ≤ i.1 then coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) else 0) := by
    rw [FM.mul_comm (coordField U j), compFun_singleBlock_mul_coordField_right]
    split_ifs with hj <;> [exact compFun_bracket_coordField_right E_sec k _; simp]
  rw [h1, h2, h3]; abel

/-- Coordinate component of `[e, E_sec] ∘ ∂_j ∘ ∂_k` on `singleBlockFManifold n U`. -/
theorem compFun_singleBlock_unitBracket_mul_coordField (E_sec : VF) (i j k : Fin n) :
    compFun ((singleBlockFManifold n U).mul ((singleBlockFManifold n U).mul
        ((LieAlgebroid.tangent (IEuclFin n) U).bracket (singleBlockUnit n U) E_sec)
        (coordField U j)) (coordField U k)) i =
      if h0 : 0 < n ∧ j.1 + k.1 ≤ i.1 then
        coordDeriv ⟨0, h0.1⟩ (compFun E_sec ⟨i.1 - j.1 - k.1, by omega⟩) else 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  rw [(singleBlockFManifold n U).mul_assoc, singleBlockFManifold_mul_coordField,
    singleBlockUnit_eq_coordField hn]; by_cases hle : j.1 + k.1 ≤ i.1
  · have hlt : j.1 + k.1 < n := lt_of_le_of_lt hle i.2
    rw [dite_eq_left hlt, dite_eq_left ⟨hn, hle⟩, compFun_singleBlock_mul_coordField_right,
      ite_eq_left hle, compFun_bracket_coordField_left,
      fin_mk_eq (i.1 - (j.1 + k.1)) ⟨i.1 - j.1 - k.1, by omega⟩ (by dsimp; omega)]
  · rw [dite_eq_right (fun h : 0 < n ∧ j.1 + k.1 ≤ i.1 ↦ hle h.2)]
    split_ifs with hlt <;> [rw [compFun_singleBlock_mul_coordField_right, ite_eq_right hle]; simp]

/-- `E_sec` is a pseudoeventual identity on `singleBlockFManifold n U` iff the Hertling–Manin Lie
identity holds on all pairs of coordinate vector fields `∂_j, ∂_k`. -/
theorem singleBlock_isPseudoeventualIdentity_iff_coordField (E_sec : VF) :
    (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec ↔
      ∀ j k : Fin n, (singleBlockFManifold n U).tangentFAlgebroid.hertlingManinTensor E_sec
          (coordField U j) (coordField U k) =
        (singleBlockFManifold n U).mul ((singleBlockFManifold n U).mul
          ((LieAlgebroid.tangent (IEuclFin n) U).bracket (singleBlockUnit n U) E_sec)
          (coordField U j)) (coordField U k) := by
  let FM := singleBlockFManifold n U
  rw [isPseudoeventualIdentity_iff, fAlgebroid_isPseudoeventualIdentity_iff_frame
    FM.tangentFAlgebroid (singleBlockUnit n U) E_sec (coordField U) compFun
    sum_compFun_smul_coordField]
  refine forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  rw [congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid,
    congrArg CommAssocAlgebroid.mul FM.tangentFAlgebroid_toCommAssocAlgebroid]

/-- `E_sec` is a pseudoeventual identity on `singleBlockFManifold n U` iff
`IsSingleBlockAlmostAtlas E_sec` holds. -/
theorem singleBlock_isPseudoeventualIdentity_iff_almostAtlas (E_sec : VF) :
    (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAlmostAtlas E_sec := by
  rw [singleBlock_isPseudoeventualIdentity_iff_coordField, isSingleBlockAlmostAtlas_iff]
  refine ⟨fun h i j k ↦ ?_, fun h j k ↦ ?_⟩
  · simpa only [compFun_singleBlock_hertlingManinTensor_coordField,
      compFun_singleBlock_unitBracket_mul_coordField] using congrArg (compFun · i) (h j k)
  · rw [coordSection_ext_iff]; intro i
    rw [compFun_singleBlock_hertlingManinTensor_coordField,
      compFun_singleBlock_unitBracket_mul_coordField]; exact h i j k

end AlmostAtlasExplicit

/-! ### 3. Inductive Proof of the Single-Block Atlas Characterization -/

section AtlasEquivalence

variable {n : ℕ} {U : Opens (EuclFin n)}
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

/-- Every solution of `IsSingleBlockAtlas` satisfies `IsSingleBlockAlmostAtlas`. -/
theorem IsSingleBlockAtlas.isSingleBlockAlmostAtlas {E_sec : VF}
    (hAtlas : IsSingleBlockAtlas E_sec) : IsSingleBlockAlmostAtlas E_sec := by
  intro i j k; have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  by_cases hle : j.1 + k.1 ≤ i.1
  · have hlt : j.1 + k.1 < n := lt_of_le_of_lt hle i.2
    have h0 : 0 < n ∧ j.1 + k.1 ≤ i.1 := ⟨hn, hle⟩
    rw [dite_eq_left hlt, ite_eq_left (by omega), ite_eq_left (by omega), dite_eq_left h0]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hmid : coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) =
          coordDeriv ⟨0, h0.1⟩ (compFun E_sec ⟨i.1 - j.1 - k.1, by omega⟩) :=
        (congrArg (coordDeriv · _) (Fin.ext hj0)).trans (congrArg
          (coordDeriv ⟨0, h0.1⟩ <| compFun E_sec ·) (Fin.ext (by simp [hj0])))
      rw [fin_mk_eq (j.1 + k.1) k (by simp [hj0]), fin_mk_eq (i.1 - j.1) i (by simp [hj0]),
        hmid]; abel
    · rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hmid : coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) =
            coordDeriv ⟨0, h0.1⟩ (compFun E_sec ⟨i.1 - j.1 - k.1, by omega⟩) :=
          (congrArg (coordDeriv · _) (Fin.ext hk0)).trans (congrArg
            (coordDeriv ⟨0, h0.1⟩ <| compFun E_sec ·) (Fin.ext (by simp [hk0])))
        rw [fin_mk_eq (j.1 + k.1) j (by simp [hk0]), fin_mk_eq (i.1 - k.1) i (by simp [hk0]),
          hmid]; abel
      · let r1 : Fin n := ⟨i.1 - j.1 - k.1 + 1, by omega⟩
        let r0 : Fin n := ⟨i.1 - j.1 - k.1, by omega⟩
        rw [hAtlas.coordDeriv_eq_of_le (m := i) (l := ⟨j.1 + k.1, hlt⟩) (by dsimp; omega) hle,
          hAtlas.coordDeriv_eq_of_le (m := ⟨i.1 - k.1, by omega⟩) (l := j) hjpos (by dsimp; omega),
          hAtlas.coordDeriv_eq_of_le (m := ⟨i.1 - j.1, by omega⟩) (l := k) hkpos (by dsimp; omega),
          fin_mk_eq (i.1 - (j.1 + k.1) + 1) r1 (by dsimp [r1]; omega),
          fin_mk_eq (i.1 - (j.1 + k.1)) r0 (by dsimp [r0]; omega),
          fin_mk_eq (i.1 - k.1 - j.1 + 1) r1 (by dsimp [r1]; omega),
          fin_mk_eq (i.1 - k.1 - j.1) r0 (by dsimp [r0]; omega)]
        simp only [Nat.cast_add, Algebra.smul_def, map_add, map_sub, map_one]; ring
  · have h1 : (if h : j.1 + k.1 < n then coordDeriv ⟨j.1 + k.1, h⟩ (compFun E_sec i) else 0) = 0 :=
      by split_ifs <;> [exact hAtlas.coordDeriv_eq_zero_of_lt (by dsimp; omega); rfl]
    have h2 : (if k.1 ≤ i.1 then coordDeriv j (compFun E_sec ⟨i.1 - k.1, by omega⟩) else 0) = 0 :=
      by split_ifs <;> [exact hAtlas.coordDeriv_eq_zero_of_lt (by dsimp; omega); rfl]
    have h3 : (if j.1 ≤ i.1 then coordDeriv k (compFun E_sec ⟨i.1 - j.1, by omega⟩) else 0) = 0 :=
      by split_ifs <;> [exact hAtlas.coordDeriv_eq_zero_of_lt (by dsimp; omega); rfl]
    rw [h1, h2, h3, dite_eq_right (fun h0 : 0 < n ∧ j.1 + k.1 ≤ i.1 ↦ hle h0.2)]; simp

private theorem IsSingleBlockAlmostAtlas.coordDeriv_eq_zero_of_add_two_le {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) :
    ∀ (m_val : ℕ) (m l : Fin n), m.1 = m_val → m.1 + 2 ≤ l.1 → coordDeriv l (compFun E_sec m) = 0
  | 0, m, l, hm0, hml => by
    have h := hAA m ⟨l.1 - 1, by omega⟩ ⟨1, by omega⟩
    rwa [dite_eq_left (by dsimp; omega), fin_mk_eq (l.1 - 1 + 1) l (by omega),
      ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
      dite_eq_right (by dsimp; omega), add_zero, add_zero, neg_eq_zero] at h
  | p + 1, m, l, hmp, hml => by
    have h := hAA m ⟨l.1 - 1, by omega⟩ ⟨1, by omega⟩
    rwa [dite_eq_left (by dsimp; omega), fin_mk_eq (l.1 - 1 + 1) l (by omega),
      ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega),
      dite_eq_right (by dsimp; omega), add_zero,
      hAA.coordDeriv_eq_zero_of_add_two_le p ⟨m.1 - 1, by omega⟩ ⟨l.1 - 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega), add_zero, neg_eq_zero] at h

private theorem IsSingleBlockAlmostAtlas.coordDeriv_succ_eq_smul {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) (h1n : 1 < n) : ∀ (m : ℕ) (hm : m + 1 < n),
      coordDeriv ⟨m + 1, hm⟩ (compFun E_sec ⟨m, Nat.lt_of_succ_lt hm⟩) =
        ((m + 1 : ℕ) : ℝ) • coordDeriv ⟨1, h1n⟩ (compFun E_sec ⟨0, Nat.zero_lt_of_lt h1n⟩)
  | 0, _ => by simp
  | p + 1, hm => by
    let i₀ : Fin n := ⟨p + 1, Nat.lt_of_succ_lt hm⟩; have h := hAA i₀ ⟨1, h1n⟩ i₀
    rw [dite_eq_left (by dsimp [i₀]; omega), ite_eq_left (by dsimp [i₀]; omega),
      ite_eq_left (by dsimp [i₀]; omega), dite_eq_right (by dsimp [i₀]; omega),
      fin_mk_eq (1 + (p + 1)) ⟨p + 2, hm⟩ (by dsimp; omega),
      fin_mk_eq (i₀.1 - i₀.1) ⟨0, Nat.zero_lt_of_lt h1n⟩ (Nat.sub_self _),
      fin_mk_eq (i₀.1 - 1) ⟨p, by omega⟩ rfl,
      hAA.coordDeriv_succ_eq_smul h1n p (Nat.lt_of_succ_lt hm)] at h
    ext x; have hx := congrArg (· x) h
    simp only [Nat.cast_add, Nat.cast_one, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hx ⊢; linarith

private theorem IsSingleBlockAlmostAtlas.coordDeriv_one_zero {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) (h1n : 1 < n) :
    coordDeriv ⟨1, h1n⟩ (compFun E_sec ⟨0, Nat.zero_lt_of_lt h1n⟩) = 0 := by
  let i_top : Fin n := ⟨n - 1, by omega⟩; have h := hAA i_top ⟨1, h1n⟩ i_top
  have hrec := hAA.coordDeriv_succ_eq_smul h1n (n - 2) (by omega)
  rw [fin_mk_eq (n - 2 + 1) i_top (by dsimp [i_top]; omega)] at hrec
  rw [dite_eq_right (by dsimp [i_top]; omega), ite_eq_left (by dsimp [i_top]; omega),
    ite_eq_left (by dsimp [i_top]; omega), dite_eq_right (by dsimp [i_top]; omega), neg_zero,
    zero_add, fin_mk_eq (i_top.1 - i_top.1) ⟨0, Nat.zero_lt_of_lt h1n⟩ (Nat.sub_self _),
    fin_mk_eq (i_top.1 - 1) ⟨n - 2, by omega⟩ (by dsimp [i_top]; omega), hrec] at h
  have hn_smul : (n : ℝ) • coordDeriv ⟨1, h1n⟩ (compFun E_sec ⟨0, Nat.zero_lt_of_lt h1n⟩) = 0 := by
    ext x; have hx := congrArg (· x) h
    have hn_cast : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hn_cast, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢; linarith
  exact (smul_eq_zero.1 hn_smul).resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- `IsSingleBlockAlmostAtlas` implies strict lower-triangularity `∂_l E^m = 0` for all `m < l`. -/
theorem IsSingleBlockAlmostAtlas.coordDeriv_eq_zero_of_lt {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) {m l : Fin n} (hml : m.1 < l.1) :
    coordDeriv l (compFun E_sec m) = 0 := by
  by_cases h2 : m.1 + 2 ≤ l.1
  · exact hAA.coordDeriv_eq_zero_of_add_two_le m.1 m l rfl h2
  · have hl_eq : l.1 = m.1 + 1 := (by omega); have h1n : 1 < n := by omega
    have hrec := hAA.coordDeriv_succ_eq_smul h1n m.1 (hl_eq ▸ l.2)
    rwa [fin_mk_eq (m.1 + 1) l hl_eq.symm, hAA.coordDeriv_one_zero h1n, smul_zero] at hrec

/-- Shift recurrence `∂_{t+1} E^{s+1} - ∂_t E^s = ∂_1 E^{s-t+1} - ∂_0 E^{s-t}` for `1 ≤ t ≤ s`. -/
theorem IsSingleBlockAlmostAtlas.coordDeriv_shift_sub {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) (hs : s + 1 < n) :
    coordDeriv ⟨t + 1, by omega⟩ (compFun E_sec ⟨s + 1, hs⟩) -
        coordDeriv ⟨t, by omega⟩ (compFun E_sec ⟨s, Nat.lt_of_succ_lt hs⟩) =
      coordDeriv ⟨1, by omega⟩ (compFun E_sec ⟨s - t + 1, by omega⟩) -
        coordDeriv ⟨0, by omega⟩ (compFun E_sec ⟨s - t, by omega⟩) := by
  have h := hAA ⟨s + 1, hs⟩ ⟨t, by omega⟩ ⟨1, by omega⟩
  rw [dite_eq_left (by dsimp; omega), ite_eq_left (by dsimp; omega), ite_eq_left (by dsimp; omega),
    dite_eq_left (by dsimp; omega), fin_mk_eq (s + 1 - 1) ⟨s, Nat.lt_of_succ_lt hs⟩ rfl,
    fin_mk_eq (s + 1 - t) ⟨s - t + 1, by omega⟩ (by dsimp; omega),
    fin_mk_eq (s + 1 - t - 1) ⟨s - t, by omega⟩ (by dsimp; omega)] at h
  ext x; have hx := congrArg (· x) h
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hx ⊢; linarith

/-- Diagonal identity `∂_m E^m = m • ∂_1 E^1 - (m - 1) • ∂_0 E^0` for `1 ≤ m`. -/
theorem IsSingleBlockAlmostAtlas.coordDeriv_diag {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) (m : Fin n) (hm : 1 ≤ m.1) :
    coordDeriv m (compFun E_sec m) =
      (m.1 : ℝ) • coordDeriv ⟨1, lt_of_le_of_lt hm m.2⟩ (compFun E_sec ⟨1, lt_of_le_of_lt hm m.2⟩) -
        ((m.1 : ℝ) - 1) • coordDeriv ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩
          (compFun E_sec ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.2⟩) := by
  have hdiag : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      coordDeriv ⟨k, hkn⟩ (compFun E_sec ⟨k, hkn⟩) =
        (k : ℝ) • coordDeriv ⟨1, lt_of_le_of_lt hk1 hkn⟩
            (compFun E_sec ⟨1, lt_of_le_of_lt hk1 hkn⟩) -
          ((k : ℝ) - 1) • coordDeriv ⟨0, Nat.zero_lt_of_lt hkn⟩
            (compFun E_sec ⟨0, Nat.zero_lt_of_lt hkn⟩) := by
    intro k; induction k with
    | zero => intro hk1; omega
    | succ p ih =>
      intro hk1 hkn; rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have hsh := hAA.coordDeriv_shift_sub hp le_rfl hkn
        have hih := ih hp (Nat.lt_of_succ_lt hkn); simp only [Nat.sub_self, zero_add] at hsh
        ext x; have hx1 := congrArg (· x) hsh; have hx2 := congrArg (· x) hih
        simp only [Nat.cast_add, Nat.cast_one, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢; linarith
  exact hdiag m.1 hm m.2

/-- Every solution of `IsSingleBlockAlmostAtlas` satisfies `IsSingleBlockAtlas`. -/
theorem IsSingleBlockAlmostAtlas.isSingleBlockAtlas {E_sec : VF}
    (hAA : IsSingleBlockAlmostAtlas E_sec) : IsSingleBlockAtlas E_sec := by
  have hlow : ∀ (l_val : ℕ) (m l : Fin n), l.1 = l_val → 1 ≤ l.1 → l.1 ≤ m.1 →
      coordDeriv l (compFun E_sec m) = singleBlockAtlasRHS E_sec m l := by
    intro l_val; induction l_val with
    | zero => intro _ _ hl0 hl1; omega
    | succ t ih =>
      intro m l hlt _ hlm; rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact (singleBlockAtlasRHS_of_eq_one E_sec hlt (by omega)).symm
      · let s : ℕ := m.1 - 1; have hts : t ≤ s := (by omega); have hs : s + 1 < n := by omega
        have hsh := hAA.coordDeriv_shift_sub ht hts hs
        have hih := ih ⟨s, Nat.lt_of_succ_lt hs⟩ ⟨t, by omega⟩ rfl ht hts
        let q1 : Fin n := ⟨m.1 - l.1 + 1, by omega⟩
        let q0 : Fin n := ⟨m.1 - l.1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
        rw [singleBlockAtlasRHS_of_le_of_pos E_sec (m := ⟨s, Nat.lt_of_succ_lt hs⟩)
          (l := ⟨t, by omega⟩) ht hts, fin_mk_eq (s - t + 1) q1 (by dsimp [s, q1]; omega),
          fin_mk_eq (s - t) q0 (by dsimp [s, q0]; omega)] at hih
        rw [fin_mk_eq (s + 1) m (by dsimp [s]; omega), fin_mk_eq (t + 1) l hlt.symm,
          fin_mk_eq (s - t + 1) q1 (by dsimp [s, q1]; omega),
          fin_mk_eq (s - t) q0 (by dsimp [s, q0]; omega)] at hsh
        rw [singleBlockAtlasRHS_of_le_of_pos E_sec (by omega) hlm]
        ext x; have hx1 := congrArg (· x) hsh; have hx2 := congrArg (· x) hih
        have hcast : (l.1 : ℝ) = (t : ℝ) + 1 := by rw [hlt, Nat.cast_add, Nat.cast_one]
        simp only [hcast, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢; linarith
  intro m l; by_cases hlm : l.1 ≤ m.1
  · rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
    · exact (singleBlockAtlasRHS_of_eq_zero E_sec hl0).symm
    · exact hlow l.1 m l rfl hlpos hlm
  · have hgt : m.1 < l.1 := Nat.lt_of_not_le hlm
    rw [hAA.coordDeriv_eq_zero_of_lt hgt, singleBlockAtlasRHS_of_gt E_sec hgt]

/-- Equivalence between `IsSingleBlockAlmostAtlas` and `IsSingleBlockAtlas`. -/
theorem singleBlock_almostAtlas_iff_atlas (E_sec : VF) :
    IsSingleBlockAlmostAtlas E_sec ↔ IsSingleBlockAtlas E_sec :=
  ⟨IsSingleBlockAlmostAtlas.isSingleBlockAtlas, IsSingleBlockAtlas.isSingleBlockAlmostAtlas⟩

end AtlasEquivalence

section AtlasMainExplicitU

variable {n : ℕ} (U : Opens (EuclFin n))
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

/-- **Single-block weak-eventual identity characterization**: `E_sec` is a pseudoeventual identity
on `singleBlockFManifold n U` iff `IsSingleBlockAtlas E_sec`. -/
theorem singleBlock_isPseudoeventualIdentity_iff_atlas (E_sec : VF) :
    (singleBlockFManifold n U).IsPseudoeventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAtlas E_sec :=
  (singleBlock_isPseudoeventualIdentity_iff_almostAtlas U E_sec).trans
    (singleBlock_almostAtlas_iff_atlas E_sec)

/-- **Single-block eventual identity characterization for invertible vector fields**. -/
theorem singleBlock_isEventualIdentity_iff_atlas_of_inv (E_sec : VF)
    (hinv : ∃ Y, (singleBlockFManifold n U).mul Y E_sec = singleBlockUnit n U) :
    (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAtlas E_sec := by
  have hC := congrArg CommAssocAlgebroid.mul
    (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid
  rw [isEventualIdentity_iff, FAlgebroid.isEventualIdentity_iff,
    ← isPseudoeventualIdentity_iff, singleBlock_isPseudoeventualIdentity_iff_atlas]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa only [hC] using hinv⟩⟩

/-- **Single-block Manin eventual identity characterization for invertible vector fields**. -/
theorem singleBlock_isManinEventualIdentity_iff_atlas_of_inv (E_sec : VF)
    (hinv : ∃ Y, (singleBlockFManifold n U).mul Y E_sec = singleBlockUnit n U) :
    (singleBlockFManifold n U).IsManinEventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAtlas E_sec :=
  ((singleBlockFManifold n U).isManinEventualIdentity_iff_isEventualIdentity
    (singleBlockUnit_isIdentitySection n U)).trans
    (singleBlock_isEventualIdentity_iff_atlas_of_inv U E_sec hinv)

end AtlasMainExplicitU

section AtlasMainPos

/-- **Unconditional single-block eventual identity characterization** (`0 < n`). -/
theorem singleBlock_isEventualIdentity_iff_atlas {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n))
    (E_sec : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) :
    (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAtlas E_sec ∧ ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0 := by
  have hC := congrArg CommAssocAlgebroid.mul
    (singleBlockFManifold n U).tangentFAlgebroid_toCommAssocAlgebroid
  rw [isEventualIdentity_iff, FAlgebroid.isEventualIdentity_iff,
    ← isPseudoeventualIdentity_iff, singleBlock_isPseudoeventualIdentity_iff_atlas]
  simp only [hC, singleBlock_exists_inv_iff hn]

/-- **Single-block Manin eventual identity characterization** (`0 < n`). -/
theorem singleBlock_isManinEventualIdentity_iff_atlas {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n))
    (E_sec : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯) :
    (singleBlockFManifold n U).IsManinEventualIdentity (singleBlockUnit n U) E_sec ↔
      IsSingleBlockAtlas E_sec ∧ ∀ x : U, compFun E_sec ⟨0, hn⟩ x ≠ 0 :=
  ((singleBlockFManifold n U).isManinEventualIdentity_iff_isEventualIdentity
    (singleBlockUnit_isIdentitySection n U)).trans
    (singleBlock_isEventualIdentity_iff_atlas hn U E_sec)

end AtlasMainPos

/-! ### 4. Three-Dimensional Jordan Block System and Explicit Solution Family -/

section Dim3Example

variable (U : Opens (EuclFin 3))
local notation "VF3" => Cₛ^∞⟮IEuclFin 3; EuclFin 3, (TangentSpace (IEuclFin 3) : U → Type _)⟯

/-- Explicit `n = 3` reduction of `IsSingleBlockAtlas` to its four non-tautological PDEs. -/
theorem singleBlock_dim3_isSingleBlockAtlas_iff (E_sec : VF3) : IsSingleBlockAtlas E_sec ↔
    coordDeriv 2 (compFun E_sec 0) = 0 ∧ coordDeriv 1 (compFun E_sec 0) = 0 ∧
      coordDeriv 2 (compFun E_sec 1) = 0 ∧ coordDeriv 2 (compFun E_sec 2) =
        (2 : ℝ) • coordDeriv 1 (compFun E_sec 1) - coordDeriv 0 (compFun E_sec 0) := by
  refine ⟨fun h ↦ ⟨h.coordDeriv_eq_zero_of_lt (by decide), h.coordDeriv_eq_zero_of_lt (by decide),
    h.coordDeriv_eq_zero_of_lt (by decide), ?_⟩, fun ⟨h20, h10, h21, h22⟩ m l ↦ ?_⟩
  · have h2 := h.coordDeriv_eq_of_le (m := 2) (l := 2) (by decide) (by decide)
    ext x; have hx := congrArg (· x) h2
    simp only [Fin.val_two, Nat.cast_ofNat, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    change coordDeriv (2 : Fin 3) (compFun E_sec 2) x = 2 * coordDeriv (1 : Fin 3)
      (compFun E_sec 1) x - (2 - 1) * coordDeriv (0 : Fin 3) (compFun E_sec 0) x at hx; linarith
  · fin_cases m <;> fin_cases l <;> dsimp only <;>
      try first | exact (singleBlockAtlasRHS_of_eq_zero E_sec rfl).symm |
        exact (singleBlockAtlasRHS_of_eq_one E_sec rfl (by decide)).symm
    · exact (h10 : coordDeriv 1 (compFun E_sec 0) = 0).trans
        (singleBlockAtlasRHS_of_gt E_sec (by decide)).symm
    · exact (h20 : coordDeriv 2 (compFun E_sec 0) = 0).trans
        (singleBlockAtlasRHS_of_gt E_sec (by decide)).symm
    · exact (h21 : coordDeriv 2 (compFun E_sec 1) = 0).trans
        (singleBlockAtlasRHS_of_gt E_sec (by decide)).symm
    · change coordDeriv 2 (compFun E_sec 2) = singleBlockAtlasRHS E_sec 2 2
      rw [h22, singleBlockAtlasRHS_of_le_of_pos E_sec (by decide) (by decide)]
      ext x; simp only [Fin.val_two, Nat.cast_ofNat, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change 2 * coordDeriv (1 : Fin 3) (compFun E_sec 1) x - coordDeriv (0 : Fin 3)
        (compFun E_sec 0) x = 2 * coordDeriv (1 : Fin 3) (compFun E_sec 1) x -
          (2 - 1) * coordDeriv (0 : Fin 3) (compFun E_sec 0) x; ring

/-- Explicit `n = 3` PDE characterization of pseudoeventual identities. -/
theorem singleBlock_dim3_isPseudoeventualIdentity_iff (E_sec : VF3) :
    (singleBlockFManifold 3 U).IsPseudoeventualIdentity (singleBlockUnit 3 U) E_sec ↔
      coordDeriv 2 (compFun E_sec 0) = 0 ∧ coordDeriv 1 (compFun E_sec 0) = 0 ∧
        coordDeriv 2 (compFun E_sec 1) = 0 ∧ coordDeriv 2 (compFun E_sec 2) =
          (2 : ℝ) • coordDeriv 1 (compFun E_sec 1) - coordDeriv 0 (compFun E_sec 0) :=
  (singleBlock_isPseudoeventualIdentity_iff_atlas U E_sec).trans
    (singleBlock_dim3_isSingleBlockAtlas_iff U E_sec)

/-- Explicit `n = 3` PDE characterization of eventual identities. -/
theorem singleBlock_dim3_isEventualIdentity_iff (E_sec : VF3) :
    (singleBlockFManifold 3 U).IsEventualIdentity (singleBlockUnit 3 U) E_sec ↔
      (coordDeriv 2 (compFun E_sec 0) = 0 ∧ coordDeriv 1 (compFun E_sec 0) = 0 ∧
        coordDeriv 2 (compFun E_sec 1) = 0 ∧ coordDeriv 2 (compFun E_sec 2) =
          (2 : ℝ) • coordDeriv 1 (compFun E_sec 1) - coordDeriv 0 (compFun E_sec 0)) ∧
        ∀ x : U, compFun E_sec 0 x ≠ 0 := by
  rw [singleBlock_isEventualIdentity_iff_atlas (by decide : 0 < 3) U E_sec,
    singleBlock_dim3_isSingleBlockAtlas_iff]; rfl

/-- Explicit `3`D vector field `E = f₀ ∂₀ + f₁ ∂₁ + ((2 ∂₁ f₁ - ∂₀ f₀) u² + f₂) ∂₂`. -/
def singleBlockDim3Explicit (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯) : VF3 :=
  f₀ • coordField U 0 + f₁ • coordField U 1 +
    (((2 : ℝ) • coordDeriv 1 f₁ - coordDeriv 0 f₀) * coordFun U 2 + f₂) • coordField U 2

/-- Definitional unfolding of `singleBlockDim3Explicit`. -/
theorem singleBlockDim3Explicit_def (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯) :
    singleBlockDim3Explicit U f₀ f₁ f₂ = f₀ • coordField U 0 + f₁ • coordField U 1 +
      (((2 : ℝ) • coordDeriv 1 f₁ - coordDeriv 0 f₀) * coordFun U 2 + f₂) • coordField U 2 := (rfl)

/-- Zeroth coordinate component of `singleBlockDim3Explicit`. -/
@[simp] theorem compFun_singleBlockDim3Explicit_zero (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯) :
    compFun (singleBlockDim3Explicit U f₀ f₁ f₂) 0 = f₀ := by rw [singleBlockDim3Explicit_def]; simp

/-- First coordinate component of `singleBlockDim3Explicit`. -/
@[simp] theorem compFun_singleBlockDim3Explicit_one (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯) :
    compFun (singleBlockDim3Explicit U f₀ f₁ f₂) 1 = f₁ := by rw [singleBlockDim3Explicit_def]; simp

/-- Second coordinate component of `singleBlockDim3Explicit`. -/
@[simp] theorem compFun_singleBlockDim3Explicit_two (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯) :
    compFun (singleBlockDim3Explicit U f₀ f₁ f₂) 2 =
      ((2 : ℝ) • coordDeriv 1 f₁ - coordDeriv 0 f₀) * coordFun U 2 + f₂ := by
  rw [singleBlockDim3Explicit_def]; simp

/-- For `f₀ = f₀(u⁰)` and `f₁, f₂` on `(u⁰, u¹)`, `singleBlockDim3Explicit` is pseudoeventual. -/
theorem singleBlockDim3Explicit_isPseudoeventualIdentity (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯)
    (hf₀1 : coordDeriv 1 f₀ = 0) (hf₀2 : coordDeriv 2 f₀ = 0)
    (hf₁2 : coordDeriv 2 f₁ = 0) (hf₂2 : coordDeriv 2 f₂ = 0) :
    (singleBlockFManifold 3 U).IsPseudoeventualIdentity (singleBlockUnit 3 U)
      (singleBlockDim3Explicit U f₀ f₁ f₂) := by
  rw [singleBlock_dim3_isPseudoeventualIdentity_iff]
  simp only [compFun_singleBlockDim3Explicit_zero, compFun_singleBlockDim3Explicit_one,
    compFun_singleBlockDim3Explicit_two]; refine ⟨hf₀2, hf₀1, hf₁2, ?_⟩
  rw [map_add, (coordDeriv (U := U) 2).leibniz, hf₂2, add_zero, coordDeriv_coordFun_self,
    smul_eq_mul, smul_eq_mul, mul_one, map_sub, (coordDeriv (U := U) 2).map_smul,
    coordDeriv_comm 2 1 f₁, hf₁2, map_zero, smul_zero,
    coordDeriv_comm 2 0 f₀, hf₀2, map_zero, sub_zero, mul_zero, add_zero]

/-- For `f₀ = f₀(u⁰) ≠ 0` and `f₁, f₂` on `(u⁰, u¹)`, `singleBlockDim3Explicit` is eventual. -/
theorem singleBlockDim3Explicit_isEventualIdentity (f₀ f₁ f₂ : C^∞⟮IEuclFin 3, U; ℝ⟯)
    (hf₀1 : coordDeriv 1 f₀ = 0) (hf₀2 : coordDeriv 2 f₀ = 0)
    (hf₁2 : coordDeriv 2 f₁ = 0) (hf₂2 : coordDeriv 2 f₂ = 0) (hf₀_ne : ∀ x : U, f₀ x ≠ 0) :
    (singleBlockFManifold 3 U).IsEventualIdentity (singleBlockUnit 3 U)
      (singleBlockDim3Explicit U f₀ f₁ f₂) := by
  rw [singleBlock_isEventualIdentity_iff_atlas (by decide : 0 < 3) U,
    ← singleBlock_isPseudoeventualIdentity_iff_atlas]
  exact ⟨singleBlockDim3Explicit_isPseudoeventualIdentity U f₀ f₁ f₂ hf₀1 hf₀2 hf₁2 hf₂2,
    fun x ↦ by simpa using hf₀_ne x⟩

end Dim3Example

/-! ### 5. Lower-Triangular Form and Compatibility of the Single-Block PDE System -/

section TriangularAndCompatibility

variable {n : ℕ} (U : Opens (EuclFin n))
local notation "VF" => Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯

/-- **Triangular structure and PDE system for single-block eventual identities**. -/
theorem singleBlock_eventualIdentity_triangular_and_atlas (E_sec : VF)
    (hE : (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) E_sec) :
    E_sec = ∑ i : Fin n, compFun E_sec i • coordField U i ∧
      (∀ i l : Fin n, i.1 < l.1 → coordDeriv l (compFun E_sec i) = 0) ∧
      IsSingleBlockAtlas E_sec ∧ ∀ (hn : 0 < n) (x : U), compFun E_sec ⟨0, hn⟩ x ≠ 0 := by
  have hAtlas : IsSingleBlockAtlas E_sec := (singleBlock_isPseudoeventualIdentity_iff_atlas U
    E_sec).1 <| (isPseudoeventualIdentity_iff _ _ _).2
      ((FAlgebroid.isEventualIdentity_iff _ _ _).1 ((isEventualIdentity_iff _ _ _).1 hE)).1
  exact ⟨(sum_compFun_smul_coordField E_sec).symm, fun _ _ h ↦ hAtlas.coordDeriv_eq_zero_of_lt h,
    hAtlas, fun hn x ↦ ((singleBlock_isEventualIdentity_iff_atlas hn U E_sec).1 hE).2 x⟩

/-- Mixed-partial compatibility `∂_i ∂_j E^m = ∂_j ∂_i E^m` for smooth vector field components. -/
theorem singleBlock_atlas_compat (E_sec : VF) (i j m : Fin n) :
    coordDeriv i (coordDeriv j (compFun E_sec m)) = coordDeriv j (coordDeriv i (compFun E_sec m)) :=
  coordDeriv_comm i j (compFun E_sec m)

end TriangularAndCompatibility

/-- Compatibility of `singleBlockAtlasRHS` along any solution of `IsSingleBlockAtlas`. -/
theorem singleBlockAtlasRHS_comm {n : ℕ} {U : Opens (EuclFin n)}
    {E_sec : Cₛ^∞⟮IEuclFin n; EuclFin n, (TangentSpace (IEuclFin n) : U → Type _)⟯}
    (hAtlas : IsSingleBlockAtlas E_sec) (i j m : Fin n) :
    coordDeriv i (singleBlockAtlasRHS E_sec m j) = coordDeriv j (singleBlockAtlasRHS E_sec m i) :=
  by rw [← hAtlas m j, ← hAtlas m i, coordDeriv_comm]

/-! ### 6. Canonical Euler Eventual Identity and Regular Non-Vacuity -/

section EulerAndNonVacuity

/-- Direct check that `singleBlockEuler n U = ∑ i, u^i ∂_i` satisfies `IsSingleBlockAtlas`. -/
theorem singleBlockEuler_isSingleBlockAtlas (n : ℕ) (U : Opens (EuclFin n)) :
    IsSingleBlockAtlas (singleBlockEuler n U) := by
  intro m l; by_cases hlm : l.1 ≤ m.1
  · rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
    · exact (singleBlockAtlasRHS_of_eq_zero (singleBlockEuler n U) hl0).symm
    · rw [singleBlockAtlasRHS_of_le_of_pos (singleBlockEuler n U) hlpos hlm]
      simp only [compFun_singleBlockEuler, coordDeriv_coordFun]; by_cases hml : l.1 = m.1
      · rw [ite_eq_left (Fin.ext hml.symm), ite_eq_left (Fin.ext (by dsimp; omega)),
          ite_eq_left (Fin.ext (by dsimp; omega))]
        simp only [Algebra.smul_def, map_sub, map_one]; ring
      · rw [ite_eq_right (fun h ↦ hml (congrArg Fin.val h).symm),
          ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega),
          ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega),
          smul_zero, smul_zero, sub_zero]
  · rw [singleBlockAtlasRHS_of_gt (singleBlockEuler n U) (Nat.lt_of_not_le hlm),
      compFun_singleBlockEuler, coordDeriv_coordFun_of_ne U (fun h ↦ by subst h; omega)]

/-- On any open `U` (`0 < n`) with `u^0 ≠ 0`, `singleBlockEuler n U` is an eventual identity. -/
theorem singleBlockEuler_isEventualIdentity {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n))
    (hU : ∀ x : U, (x : EuclFin n) ⟨0, hn⟩ ≠ 0) :
    (singleBlockFManifold n U).IsEventualIdentity (singleBlockUnit n U) (singleBlockEuler n U) :=
  (singleBlock_isEventualIdentity_iff_atlas hn U _).2
    ⟨singleBlockEuler_isSingleBlockAtlas n U, fun x ↦ by simpa using hU x⟩

/-- On open `U` (`0 < n`) with `u^0 ≠ 0`, `singleBlockEuler n U` is a Manin eventual identity. -/
theorem singleBlockEuler_isManinEventualIdentity {n : ℕ} (hn : 0 < n) (U : Opens (EuclFin n))
    (hU : ∀ x : U, (x : EuclFin n) ⟨0, hn⟩ ≠ 0) : (singleBlockFManifold n U).IsManinEventualIdentity
      (singleBlockUnit n U) (singleBlockEuler n U) :=
  ((singleBlockFManifold n U).isManinEventualIdentity_iff_isEventualIdentity
    (singleBlockUnit_isIdentitySection n U)).2 (singleBlockEuler_isEventualIdentity hn U hU)

/-- Nonempty open `3`D domain `{x ∈ ℝ³ | x₀ ≠ 0 ∧ x₁ ≠ 0}` of regular invertible points. -/
def singleBlockDim3RegularInvDomain : Opens (EuclFin 3) where
  carrier := {x : EuclFin 3 | x 0 ≠ 0 ∧ x 1 ≠ 0}
  is_open' := (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
    (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)

/-- Non-vacuity witness on `singleBlockDim3RegularInvDomain`: nonemptiness, everywhere regularity,
Euler Manin eventual identity, and a distinct quadratic Manin eventual identity. -/
theorem singleBlockDim3RegularInvDomain_nonvacuous :
    Nonempty singleBlockDim3RegularInvDomain ∧
      (singleBlockFManifold 3 singleBlockDim3RegularInvDomain).IsRegular
        (singleBlockEuler 3 singleBlockDim3RegularInvDomain) ∧
      (singleBlockFManifold 3 singleBlockDim3RegularInvDomain).IsManinEventualIdentity
        (singleBlockUnit 3 singleBlockDim3RegularInvDomain)
        (singleBlockEuler 3 singleBlockDim3RegularInvDomain) ∧
      ∃ E_nonEuler : Cₛ^∞⟮IEuclFin 3; EuclFin 3,
          (TangentSpace (IEuclFin 3) : singleBlockDim3RegularInvDomain → Type _)⟯,
        E_nonEuler ≠ singleBlockEuler 3 singleBlockDim3RegularInvDomain ∧
          (singleBlockFManifold 3 singleBlockDim3RegularInvDomain).IsManinEventualIdentity
            (singleBlockUnit 3 singleBlockDim3RegularInvDomain) E_nonEuler := by
  let U := singleBlockDim3RegularInvDomain
  let p_vec : EuclFin 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun _ ↦ (1 : ℝ)
  let p : U := ⟨p_vec, one_ne_zero, one_ne_zero⟩
  let E_alt := singleBlockDim3Explicit U (coordFun U 0) (coordFun U 0 * coordFun U 1) (coordFun U 1)
  have hE_ev : (singleBlockFManifold 3 U).IsEventualIdentity (singleBlockUnit 3 U) E_alt := by
    refine singleBlockDim3Explicit_isEventualIdentity U (coordFun U 0) (coordFun U 0 * coordFun U 1)
      (coordFun U 1) (coordDeriv_coordFun_of_ne U (by decide))
      (coordDeriv_coordFun_of_ne U (by decide)) ?_ (coordDeriv_coordFun_of_ne U (by decide))
      fun x ↦ by rw [coordFun_apply]; exact x.2.1
    rw [(coordDeriv (U := U) 2).leibniz, coordDeriv_coordFun_of_ne U (by decide),
      coordDeriv_coordFun_of_ne U (by decide), smul_zero, smul_zero, add_zero]
  have hE_ne : E_alt ≠ singleBlockEuler 3 U := fun heq ↦ by
    have hval := congrArg (fun Z ↦ compFun Z 2 p) heq
    simp only [E_alt, compFun_singleBlockDim3Explicit_two, compFun_singleBlockEuler] at hval
    rw [(coordDeriv (U := U) 1).leibniz, coordDeriv_coordFun_self, coordDeriv_coordFun_of_ne U
      (by decide), coordDeriv_coordFun_self, smul_eq_mul, smul_zero, add_zero, mul_one] at hval
    change ((2 * coordFun U 0 p - 1) * coordFun U 2 p + coordFun U 1 p) = coordFun U 2 p at hval
    simp only [coordFun_apply, p, p_vec, WithLp.equiv_symm_apply] at hval; norm_num at hval
  exact ⟨⟨p⟩, singleBlock_isRegular_of_ne_zero U fun x _ ↦ x.2.2,
    singleBlockEuler_isManinEventualIdentity (by decide : 0 < 3) U fun x ↦ x.2.1, E_alt, hE_ne,
    ((singleBlockFManifold 3 U).isManinEventualIdentity_iff_isEventualIdentity
      (singleBlockUnit_isIdentitySection 3 U)).2 hE_ev⟩

end EulerAndNonVacuity
end Papers.arxiv_2407_06368
