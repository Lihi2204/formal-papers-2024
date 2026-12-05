module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2403_12860.FieldEquiv

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Affine Orthogoval Space Constructions and Dimension Addition

Section 2 (Part A) constructions of $p$-orthogoval and orthogoval affine spaces and additive
dimension-lifting for mutually orthogoval affine spaces in Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».exists_linear_perturbation_no_roots`,
  `Papers.«arxiv-2403.12860».exists_linear_perturbation_eval_ne_zero`
- `Papers.«arxiv-2403.12860».geomSum`,
  `Papers.«arxiv-2403.12860».charPOrthogovalMap`,
  `Papers.«arxiv-2403.12860».charPOrthogovalPerm`,
  `Papers.«arxiv-2403.12860».isKOrthogoval_charPOrthogovalPerm_smul_std`
- `Papers.«arxiv-2403.12860».AffineSpaceOn.lines_eq_pairs_of_natCard_eq_two`,
  `Papers.«arxiv-2403.12860».not_exists_pair_isKOrthogoval_ag_two_f2`,
  `Papers.«arxiv-2403.12860».not_exists_pair_isOrthogoval_ag_two_galoisField_two_one`,
  `Papers.«arxiv-2403.12860».exists_pair_isKOrthogoval_ag_char_p_of_card`,
  `Papers.«arxiv-2403.12860».exists_pair_isKOrthogoval_ag_char_p`,
  `Papers.«arxiv-2403.12860».exists_pair_isKOrthogoval_ag_char_p_lines_ne`
- `Papers.«arxiv-2403.12860».exists_pair_isOrthogoval_ag_char_two_of_card`,
  `Papers.«arxiv-2403.12860».exists_pair_isOrthogoval_ag_char_two`,
  `Papers.«arxiv-2403.12860».exists_pair_isOrthogoval_ag_char_two_lines_ne`
- `Papers.«arxiv-2403.12860».permProdEquiv`,
  `Papers.«arxiv-2403.12860».isKOrthogoval_permProdEquiv_smul_std`,
  `Papers.«arxiv-2403.12860».isOrthogoval_permProdEquiv_smul_std`,
  `Papers.«arxiv-2403.12860».permProdEquiv_smul_std_eq_imp_left`,
  `Papers.«arxiv-2403.12860».exists_isMutuallyKOrthogoval_ag_add`,
  `Papers.«arxiv-2403.12860».exists_isMutuallyOrthogoval_ag_add`

## Source correspondence

- `higher-dimensions.tex`:
  - `\label{lemma:a-b-no-roots}` (lines 106–116): `exists_linear_perturbation_no_roots`.
  - `\label{thm:p-orth-char-p}` (lines 126–196): `charPOrthogovalMap`, `charPOrthogovalPerm`,
    `isKOrthogoval_charPOrthogovalPerm_smul_std`, `exists_pair_isKOrthogoval_ag_char_p`.
  - `\label{thm:ag_k_2n}` (lines 199–201): `exists_pair_isOrthogoval_ag_char_two`.
  - `\label{thm:lo-add-dim}` (lines 205–238): `permProdEquiv`,
    `isOrthogoval_permProdEquiv_smul_std`, `exists_isMutuallyOrthogoval_ag_add`.

-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine

/-! ### 1. Linear Perturbations Without Roots (`\label{lemma:a-b-no-roots}`) -/

/-- For every finite field `F` and polynomial `P : Polynomial F`, there exist `a b : F` such that
`P.eval x + a * x + b ≠ 0` for all `x : F`, proved via the $q \times q$ cell-counting argument. -/
theorem exists_linear_perturbation_eval_ne_zero {F : Type*} [Field F] [Finite F]
    (P : Polynomial F) : ∃ a b : F, ∀ x : F, P.eval x + a * x + b ≠ 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let C : F × F → Finset F := fun p ↦
    Finset.univ.filter (fun x : F ↦ P.eval x + p.1 * x + p.2 = 0)
  have hsum : ∑ p : F × F, (C p).card = Fintype.card (F × F) := by
    simp only [C, Finset.card_filter]; rw [Finset.sum_comm]
    have hrow : ∀ x : F,
        (∑ p : F × F, if P.eval x + p.1 * x + p.2 = 0 then 1 else 0) = Fintype.card F := fun x ↦ by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : F, (∑ b : F, if P.eval x + a * x + b = 0 then 1 else 0) = 1 := fun a ↦ by
        have heq : ∀ b : F, P.eval x + a * x + b = 0 ↔ b = -(P.eval x + a * x) :=
          fun b ↦ ⟨eq_neg_of_add_eq_zero_right, fun hb ↦ by subst hb; ring⟩
        simp [heq]
      simp [hinner]
    simp [hrow, Fintype.card_prod]
  let a₀ : F := -(P.eval 0 - P.eval 1) / ((0 : F) - 1)
  let b₀ : F := P.eval 0 + a₀ * 0
  have hx₀ : (0 : F) ∈ C (a₀, -b₀) := by simp [C, b₀]
  have hy₀ : (1 : F) ∈ C (a₀, -b₀) := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlin : a₀ * ((0 : F) - 1) = -(P.eval 0 - P.eval 1) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr zero_ne_one)
    linear_combination -hlin
  have htwo : 1 < (C (a₀, -b₀)).card := Finset.one_lt_card.mpr ⟨0, hx₀, 1, hy₀, zero_ne_one⟩
  by_contra hall; push Not at hall
  have hpos : ∀ p : F × F, 1 ≤ (C p).card := fun p ↦
    let ⟨x, hx⟩ := hall p.1 p.2; Finset.card_pos.mpr ⟨x, by simp [C, hx]⟩
  have hlt := Finset.sum_lt_sum (fun p _ ↦ hpos p) ⟨(a₀, -b₀), Finset.mem_univ _, htwo⟩
  simp [hsum] at hlt

/-- For every finite field `F` and polynomial `P : Polynomial F`, there exist `a b : F` such that
`P + C a * X + C b` has no roots in `F`. -/
theorem exists_linear_perturbation_no_roots {F : Type*} [Field F] [Finite F]
    (P : Polynomial F) :
    ∃ a b : F, ∀ x : F, (P + Polynomial.C a * Polynomial.X + Polynomial.C b).eval x ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_linear_perturbation_eval_ne_zero P
  exact ⟨a, b, fun x ↦ by simpa [Polynomial.eval_add, Polynomial.eval_mul] using hab x⟩

/-! ### 2. Characteristic-$p$ Map and $p$-Orthogovality (`\label{thm:p-orth-char-p}`) -/

/-- Geometric sum $\sum_{j=0}^{k-1} p^j$, avoiding natural-number division in
$(p^k - 1)/(p - 1)$. -/
def geomSum (p k : ℕ) : ℕ := ∑ j ∈ Finset.range k, p ^ j

lemma geomSum_def (p k : ℕ) : geomSum p k = ∑ j ∈ Finset.range k, p ^ j := by rfl

@[simp] lemma geomSum_zero (p : ℕ) : geomSum p 0 = 0 := by simp [geomSum]

lemma geomSum_succ (p k : ℕ) : geomSum p (k + 1) = geomSum p k + p ^ k :=
  Finset.sum_range_succ _ k

lemma geomSum_succ' (p k : ℕ) : geomSum p (k + 1) = p * geomSum p k + 1 := by
  rw [geomSum, Finset.sum_range_succ', pow_zero]
  congr 1; rw [geomSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ pow_succ' p j

lemma mul_geomSum_eq {p : ℕ} (hp : 1 ≤ p) (k : ℕ) : (p - 1) * geomSum p k = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geomSum_succ, mul_add, ih]
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hmul : (p - 1) * p ^ k = p ^ (k + 1) - p ^ k := by rw [Nat.sub_mul, one_mul, pow_succ']
    have hle : p ^ k ≤ p ^ (k + 1) := pow_succ' p k ▸ Nat.le_mul_of_pos_left _ hp
    omega

/-- The characteristic-$p$ map $f : F^k \to F^k$ sending
$(x_0, \dots, x_{k-1})$ to $(x_0^p - x_1, \dots, x_{k-2}^p - x_{k-1}, x_{k-1}^p + A x_1 + B x_0)$
for `2 ≤ k`. -/
def charPOrthogovalMap {F : Type*} [Field F] (p : ℕ) {k : ℕ} (hk : 2 ≤ k) (A B : F)
    (x : Fin k → F) (i : Fin k) : F :=
  if h : i.1 + 1 < k then x i ^ p - x ⟨i.1 + 1, h⟩
  else x i ^ p + A * x ⟨1, by omega⟩ + B * x ⟨0, by omega⟩

lemma charPOrthogovalMap_def {F : Type*} [Field F] (p : ℕ) {k : ℕ} (hk : 2 ≤ k) (A B : F)
    (x : Fin k → F) (i : Fin k) :
    charPOrthogovalMap p hk A B x i =
      if h : i.1 + 1 < k then x i ^ p - x ⟨i.1 + 1, h⟩
      else x i ^ p + A * x ⟨1, by omega⟩ + B * x ⟨0, by omega⟩ := by rfl

@[simp] lemma charPOrthogovalMap_apply_of_lt {F : Type*} [Field F] (p : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (A B : F) (x : Fin k → F) {i : Fin k} (hi : i.1 + 1 < k) :
    charPOrthogovalMap p hk A B x i = x i ^ p - x ⟨i.1 + 1, hi⟩ := by
  simp [charPOrthogovalMap, hi]

@[simp] lemma charPOrthogovalMap_apply_last {F : Type*} [Field F] (p : ℕ) {k : ℕ} (hk : 2 ≤ k)
    (A B : F) (x : Fin k → F) :
    charPOrthogovalMap p hk A B x ⟨k - 1, by omega⟩ =
      x ⟨k - 1, by omega⟩ ^ p + A * x ⟨1, by omega⟩ + B * x ⟨0, by omega⟩ := by
  have hnot : ¬ ((k - 1) + 1 < k) := by omega
  simp [charPOrthogovalMap, hnot]

private lemma charPOrthogovalMap_add {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {k : ℕ} (hk : 2 ≤ k) (A B : F) (x y : Fin k → F) :
    charPOrthogovalMap p hk A B (x + y) =
      charPOrthogovalMap p hk A B x + charPOrthogovalMap p hk A B y := by
  ext i
  by_cases hi : i.1 + 1 < k
  · simp only [Pi.add_apply, charPOrthogovalMap_apply_of_lt _ hk _ _ _ hi, add_pow_char]; ring
  · have hieq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq]; simp only [Pi.add_apply, charPOrthogovalMap_apply_last, add_pow_char]; ring

private lemma charPOrthogovalMap_eq_zero_imp {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 2 ≤ k) {A B : F} (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0)
    {x : Fin k → F} (hx : charPOrthogovalMap p hk A B x = 0) : x = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  let i₀ : Fin k := ⟨0, by omega⟩
  have hcoord : ∀ m : ℕ, (hm : m < k) → x ⟨m, hm⟩ = x i₀ ^ (p ^ m) := by
    intro m; induction m with
    | zero => intro _; simp [i₀]
    | succ m ih =>
      intro hm
      have h0 : charPOrthogovalMap p hk A B x ⟨m, by omega⟩ = 0 := congrFun hx ⟨m, by omega⟩
      rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hm, sub_eq_zero] at h0
      rw [← h0, ih (by omega), ← pow_mul, pow_succ]
  have hlast : charPOrthogovalMap p hk A B x ⟨k - 1, by omega⟩ = 0 :=
    congrFun hx ⟨k - 1, by omega⟩
  rw [charPOrthogovalMap_apply_last, hcoord (k - 1) (by omega), hcoord 1 (by omega), pow_one,
    ← pow_mul, (show p ^ (k - 1) * p = p ^ k by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ])] at hlast
  have hx₀ : x i₀ = 0 := by
    by_contra hx0
    let y : F := x i₀ ^ (p - 1)
    have hprod : (y ^ geomSum p k + A * y + B) * x i₀ =
        x i₀ ^ (p ^ k) + A * x i₀ ^ p + B * x i₀ := by
      have h1 : y ^ geomSum p k * x i₀ = x i₀ ^ (p ^ k) := by
        dsimp [y]
        rw [← pow_mul, ← pow_succ, mul_geomSum_eq hp1 k,
          Nat.sub_add_cancel (Nat.one_le_pow k p hp1)]
      have h2 : A * y * x i₀ = A * x i₀ ^ p := by
        dsimp [y]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp1]
      linear_combination h1 + h2
    exact hAB y (mul_right_cancel₀ hx0 (by rw [hprod, hlast, zero_mul]))
  ext ⟨m, hm⟩; rw [Pi.zero_apply, hcoord m hm, hx₀, zero_pow (pow_ne_zero m (by omega))]

/-- When $y^{\sum_{j=0}^{k-1} p^j} + A y + B$ has no root in a finite field `F` of characteristic
`p`, `charPOrthogovalMap p hk A B` is bijective on `Fin k → F`. -/
theorem charPOrthogovalMap_bijective {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) :
    Function.Bijective (charPOrthogovalMap p hk A B) := by
  have hinj : Function.Injective (charPOrthogovalMap p hk A B) := fun x y hxy ↦ by
    have hadd := charPOrthogovalMap_add (p := p) hk A B (x - y) y
    rw [sub_add_cancel, hxy] at hadd
    have h0 : charPOrthogovalMap p hk A B (x - y) = 0 := by
      calc charPOrthogovalMap p hk A B (x - y)
          = (charPOrthogovalMap p hk A B (x - y) + charPOrthogovalMap p hk A B y) -
              charPOrthogovalMap p hk A B y := by abel
        _ = 0 := by rw [← hadd, sub_self]
    exact sub_eq_zero.mp (charPOrthogovalMap_eq_zero_imp hk hAB h0)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The permutation of `Fin k → F` induced by `charPOrthogovalMap p hk A B`. -/
noncomputable def charPOrthogovalPerm {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) : Equiv.Perm (Fin k → F) :=
  Equiv.ofBijective (charPOrthogovalMap p hk A B) (charPOrthogovalMap_bijective hk hAB)

lemma charPOrthogovalPerm_def {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) :
    charPOrthogovalPerm (p := p) hk hAB =
      Equiv.ofBijective (charPOrthogovalMap p hk A B) (charPOrthogovalMap_bijective hk hAB) := by
  rfl

@[simp] lemma charPOrthogovalPerm_apply {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) (x : Fin k → F) :
    charPOrthogovalPerm (p := p) hk hAB x = charPOrthogovalMap p hk A B x := by rfl

private lemma finite_and_ncard_roots_xp_add_x_le {F : Type*} [Field F] {p : ℕ} (hp : 2 ≤ p)
    {c d : F} (hcd : c ≠ 0 ∨ d ≠ 0) :
    { w : F | c * w ^ p + d * w = 0 }.Finite ∧ { w : F | c * w ^ p + d * w = 0 }.ncard ≤ p := by
  classical
  let Q : Polynomial F := Polynomial.C c * Polynomial.X ^ p + Polynomial.C d * Polynomial.X
  have hQ0 : Q ≠ 0 := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
      simp only [Q, hc, map_zero, zero_mul, zero_add]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hd) Polynomial.X_ne_zero
    · have h1 : (Polynomial.C c * Polynomial.X ^ p).natDegree = p :=
        Polynomial.natDegree_C_mul_X_pow p c hc
      have h2 : (Polynomial.C d * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le d Polynomial.X).trans (by simp)
      have hdeg : Q.natDegree = p :=
        (Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [h1]; exact lt_of_le_of_lt h2 hp)).trans h1
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
  have hdeg : Q.natDegree ≤ p := (Polynomial.natDegree_add_le _ _).trans <| max_le
    (Polynomial.natDegree_C_mul_X_pow_le c p)
    ((Polynomial.natDegree_C_mul_le d Polynomial.X).trans (by simp; omega))
  have hset : { w : F | c * w ^ p + d * w = 0 } = (Q.roots.toFinset : Set F) := by
    ext w; simp [Q, Polynomial.mem_roots hQ0, Polynomial.IsRoot]
  rw [hset]; refine ⟨Q.roots.toFinset.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hdeg)

private lemma ncard_origin_line_inter_le {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 2 ≤ k) {A B : F} (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0)
    {a b : Fin k → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • a }.Finite ∧
      { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • a }.ncard ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub_bound : ∀ {u : Fin k → F} {c d : F}, (c ≠ 0 ∨ d ≠ 0) →
      ({ w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • u } ⊆
        { w : F | c * w ^ p + d * w = 0 }) →
      { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • u }.Finite ∧
        { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • u }.ncard ≤ p := by
    intro u c d hcd hsub
    obtain ⟨hfin, hle⟩ := finite_and_ncard_roots_xp_add_x_le hp2 hcd
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  by_cases ha0 : a i₀ ≠ 0
  · let a' : Fin k → F := (a i₀)⁻¹ • a
    have ha'0 : a' i₀ = 1 := inv_mul_cancel₀ ha0
    have hset_eq : { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • a } =
        { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • a' } := by
      ext w; refine ⟨fun ⟨v, hv⟩ ↦ ⟨v * a i₀, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v * (a i₀)⁻¹, ?_⟩⟩
      · simp [a', smul_smul, mul_assoc, mul_inv_cancel₀ ha0, hv]
      · simp [a', smul_smul, hv]
    rw [hset_eq]
    have hexpr : ∀ {w v : F}, charPOrthogovalMap p hk A B (w • b) = v • a' →
        v = b i₀ ^ p * w ^ p - b i₁ * w := fun hv ↦ by
      have h0 := congrFun hv i₀
      rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ (by dsimp [i₀]; omega)] at h0
      simp only [Pi.smul_apply, smul_eq_mul, ha'0, mul_one, mul_pow] at h0
      linear_combination -h0
    by_cases hmid : ∃ m : ℕ, ∃ hm : m + 1 < k, 1 ≤ m ∧
        (a' ⟨m, by omega⟩ * b i₀ ^ p - b ⟨m, by omega⟩ ^ p ≠ 0 ∨
         b ⟨m + 1, hm⟩ - a' ⟨m, by omega⟩ * b i₁ ≠ 0)
    · obtain ⟨m, hm, -, hcoeff⟩ := hmid
      refine hsub_bound hcoeff fun w ⟨v, hv⟩ ↦ ?_
      have hm_eq := congrFun hv ⟨m, by omega⟩
      rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hm] at hm_eq
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hexpr hv] at hm_eq
      change (a' ⟨m, by omega⟩ * b i₀ ^ p - b ⟨m, by omega⟩ ^ p) * w ^ p +
        (b ⟨m + 1, hm⟩ - a' ⟨m, by omega⟩ * b i₁) * w = 0
      linear_combination -hm_eq
    · by_cases hlastc : a' ilast * b i₀ ^ p - b ilast ^ p ≠ 0 ∨
          -(a' ilast * b i₁ + A * b i₁ + B * b i₀) ≠ 0
      · refine hsub_bound hlastc fun w ⟨v, hv⟩ ↦ ?_
        have hl_eq := congrFun hv ilast
        rw [charPOrthogovalMap_apply_last] at hl_eq
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hexpr hv] at hl_eq
        change (a' ilast * b i₀ ^ p - b ilast ^ p) * w ^ p +
          -(a' ilast * b i₁ + A * b i₁ + B * b i₀) * w = 0
        linear_combination -hl_eq
      · exfalso; push Not at hmid hlastc
        have hab_pow : ∀ i : Fin k, a' i * b i₀ ^ p = b i ^ p := fun ⟨m, hm⟩ ↦ by
          by_cases hm0 : m = 0
          · subst hm0; simp [i₀, ha'0]
          · by_cases hmlt : m + 1 < k
            · exact sub_eq_zero.mp (hmid m hmlt (by omega)).1
            · rw [(Fin.ext (by dsimp [ilast]; omega) : (⟨m, hm⟩ : Fin k) = ilast)]
              exact sub_eq_zero.mp hlastc.1
        have hb0 : b i₀ ≠ 0 := fun hb0z ↦ hb <| funext fun i ↦ by
          have hbi := hab_pow i
          rw [hb0z, zero_pow (by omega : p ≠ 0), mul_zero] at hbi
          exact eq_zero_of_pow_eq_zero hbi.symm
        let u : F := (b i₀)⁻¹
        let b' : Fin k → F := u • b
        have hb'0 : b' i₀ = 1 := inv_mul_cancel₀ hb0
        have ha'_eq : ∀ i : Fin k, a' i = b' i ^ p := fun i ↦ by
          dsimp only [b', Pi.smul_apply, smul_eq_mul, u]
          rw [mul_pow, ← hab_pow i, mul_comm _ (a' i * _), mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hb0, one_pow, mul_one]
        have hb'_rec : ∀ m : ℕ, (hm : m < k) → 1 ≤ m → b' ⟨m, hm⟩ = b' i₁ ^ geomSum p m := by
          intro m; induction m with
          | zero => intro _ h1; omega
          | succ m ih =>
            intro hm _
            by_cases hm0 : m = 0
            · subst hm0; simp [i₁, geomSum_succ]
            · have hstep := sub_eq_zero.mp (hmid m hm (by omega)).2
              have hstep' : b' ⟨m + 1, hm⟩ = a' ⟨m, by omega⟩ * b' i₁ := by
                dsimp only [b', Pi.smul_apply, smul_eq_mul]; rw [hstep]; ring
              rw [hstep', ha'_eq, ih (by omega) (by omega), ← pow_mul, mul_comm _ p,
                ← pow_succ, ← geomSum_succ']
        have hfinal : a' ilast * b' i₁ + A * b' i₁ + B * b' i₀ = 0 := by
          dsimp only [b', Pi.smul_apply, smul_eq_mul]
          linear_combination u * neg_eq_zero.mp hlastc.2
        rw [ha'_eq ilast, hb'_rec (k - 1) (by omega) (by omega), hb'0, mul_one,
          ← pow_mul, mul_comm _ p, ← pow_succ, ← geomSum_succ',
          Nat.sub_add_cancel (by omega : 1 ≤ k)] at hfinal
        exact hAB (b' i₁) hfinal
  · push Not at ha0
    have hex_j : ∃ j : ℕ, ∃ hj : j < k, a ⟨j, hj⟩ ≠ 0 := by
      by_contra hno; push Not at hno; exact ha (funext fun ⟨j, hj⟩ ↦ hno j hj)
    classical
    let j : ℕ := Nat.find hex_j
    have hj_lt : j < k := (Nat.find_spec hex_j).1
    have haj_ne : a ⟨j, hj_lt⟩ ≠ 0 := (Nat.find_spec hex_j).2
    have hj_min : ∀ i : ℕ, (hi : i < j) → a ⟨i, by omega⟩ = 0 := fun i hi ↦ by
      by_contra hne; exact Nat.find_min hex_j hi ⟨by omega, hne⟩
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      have h0 : a ⟨j, hj_lt⟩ = a i₀ := congrArg a (Fin.ext hjz)
      exact haj_ne (h0.trans ha0)
    by_cases hpre : ∃ i : ℕ, ∃ _ : i < j,
        b ⟨i, by omega⟩ ^ p ≠ 0 ∨ -b ⟨i + 1, by omega⟩ ≠ 0
    · obtain ⟨i, hi, hcoeff⟩ := hpre
      refine hsub_bound hcoeff fun w ⟨v, hv⟩ ↦ ?_
      have hi_eq := congrFun hv ⟨i, by omega⟩
      have hilt : i + 1 < k := by omega
      rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hilt] at hi_eq
      simp only [Pi.smul_apply, smul_eq_mul, hj_min i hi, mul_zero, mul_pow] at hi_eq
      change b ⟨i, by omega⟩ ^ p * w ^ p + (-b ⟨i + 1, by omega⟩) * w = 0
      linear_combination hi_eq
    · push Not at hpre
      have hb_zero_le : ∀ r : ℕ, (hr : r ≤ j) → b ⟨r, by omega⟩ = 0 := fun r hr ↦ by
        rcases eq_or_lt_of_le hr with rfl | hlt
        · have hz := neg_eq_zero.mp (hpre (j - 1) (by omega)).2
          have hfin : (⟨j - 1 + 1, by omega⟩ : Fin k) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at hz
        · exact eq_zero_of_pow_eq_zero (hpre r hlt).1
      have hex_m : ∃ m : ℕ, ∃ hm : m < k, j < m ∧ b ⟨m, hm⟩ ≠ 0 := by
        by_contra hno; push Not at hno; refine hb (funext fun ⟨m, hm⟩ ↦ ?_)
        by_cases hmj : m ≤ j
        · exact hb_zero_le m hmj
        · exact hno m hm (by omega)
      obtain ⟨m, hm, hjm, hbm⟩ := hex_m
      have hj_lt_pred : j + 1 < k := by omega
      have hc_ne : a ⟨j, hj_lt⟩ * b ⟨m, hm⟩ ^ p ≠ 0 := mul_ne_zero haj_ne (pow_ne_zero p hbm)
      by_cases hmlt : m + 1 < k
      · refine hsub_bound (Or.inl hc_ne)
          (d := a ⟨m, hm⟩ * b ⟨j + 1, hj_lt_pred⟩ - a ⟨j, hj_lt⟩ * b ⟨m + 1, hmlt⟩)
          fun w ⟨v, hv⟩ ↦ ?_
        have hj_eq := congrFun hv ⟨j, hj_lt⟩
        have hm_eq := congrFun hv ⟨m, hm⟩
        rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hj_lt_pred] at hj_eq
        rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hmlt] at hm_eq
        simp only [Pi.smul_apply, smul_eq_mul, hb_zero_le j le_rfl,
          zero_pow (by omega : p ≠ 0), mul_zero] at hj_eq
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at hm_eq
        change (a ⟨j, hj_lt⟩ * b ⟨m, hm⟩ ^ p) * w ^ p +
          (a ⟨m, hm⟩ * b ⟨j + 1, hj_lt_pred⟩ - a ⟨j, hj_lt⟩ * b ⟨m + 1, hmlt⟩) * w = 0
        linear_combination a ⟨j, hj_lt⟩ * hm_eq - a ⟨m, hm⟩ * hj_eq
      · have hmeq : (⟨m, hm⟩ : Fin k) = ilast := Fin.ext (by dsimp [ilast]; omega)
        have hc_last : a ⟨j, hj_lt⟩ * b ilast ^ p ≠ 0 := hmeq ▸ hc_ne
        refine hsub_bound (Or.inl hc_last)
          (d := a ⟨j, hj_lt⟩ * (A * b i₁ + B * b i₀) + a ilast * b ⟨j + 1, hj_lt_pred⟩)
          fun w ⟨v, hv⟩ ↦ ?_
        have hj_eq := congrFun hv ⟨j, hj_lt⟩
        have hl_eq := congrFun hv ilast
        rw [charPOrthogovalMap_apply_of_lt _ hk _ _ _ hj_lt_pred] at hj_eq
        rw [charPOrthogovalMap_apply_last] at hl_eq
        simp only [Pi.smul_apply, smul_eq_mul, hb_zero_le j le_rfl,
          zero_pow (by omega : p ≠ 0), mul_zero] at hj_eq
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at hl_eq
        change (a ⟨j, hj_lt⟩ * b ilast ^ p) * w ^ p +
          (a ⟨j, hj_lt⟩ * (A * b i₁ + B * b i₀) + a ilast * b ⟨j + 1, hj_lt_pred⟩) * w = 0
        linear_combination a ⟨j, hj_lt⟩ * hl_eq - a ilast * hj_eq

private lemma exists_point_dir_of_mem_lines_std {K : Type*} [DivisionRing K] {d : ℕ}
    {l : Set (Fin d → K)} (hl : l ∈ (AffineSpaceOn.std K d).lines) :
    ∃ p₀ v : Fin d → K, v ≠ 0 ∧ l = { x : Fin d → K | ∃ t : K, x = p₀ + t • v } := by
  rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff] at hl
  rcases hl with ⟨W, ⟨p₀, hp₀⟩, hdim, rfl⟩
  obtain ⟨⟨v, hvW⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  refine ⟨p₀, v, Subtype.coe_injective.ne hv0, ?_⟩
  ext x; simp only [SetLike.mem_coe, Set.mem_ofPred]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := hspan ⟨x - p₀, AffineSubspace.vsub_mem_direction hx hp₀⟩
    have htv : t • v = x - p₀ := congrArg Subtype.val ht
    exact ⟨t, by rw [htv, add_sub_cancel]⟩
  · rintro ⟨t, rfl⟩
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvW) hp₀

/-- The space pushed forward from `AffineSpaceOn.std F k` by `charPOrthogovalPerm` is
$p$-orthogoval to `AffineSpaceOn.std F k`. -/
theorem isKOrthogoval_charPOrthogovalPerm_smul_std {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) :
    ((charPOrthogovalPerm (p := p) hk hAB) • AffineSpaceOn.std F k).IsKOrthogoval p
      (AffineSpaceOn.std F k) := by
  rw [← AffineSpaceOn.isKOrthomorphism_iff_smul_isKOrthogoval, AffineSpaceOn.isKOrthomorphism_iff]
  intro l₂ hl₂ l₁ hl₁
  by_cases hne : ((charPOrthogovalPerm (p := p) hk hAB) '' l₂ ∩ l₁).Nonempty
  · obtain ⟨z₀, ⟨u₀, hu₀, hfu₀⟩, hz₀⟩ := hne
    rw [charPOrthogovalPerm_apply] at hfu₀
    obtain ⟨p₁, a, ha, hl₁_eq⟩ := exists_point_dir_of_mem_lines_std hl₁
    obtain ⟨p₂, b, hb, hl₂_eq⟩ := exists_point_dir_of_mem_lines_std hl₂
    rw [hl₁_eq] at hz₀; obtain ⟨t₁, rfl⟩ := hz₀
    rw [hl₂_eq] at hu₀; obtain ⟨t₂, rfl⟩ := hu₀
    let S : Set F := { w : F | ∃ v : F, charPOrthogovalMap p hk A B (w • b) = v • a }
    obtain ⟨hSfin, hScard⟩ := ncard_origin_line_inter_le hk hAB ha hb
    let φ : F → (Fin k → F) := fun w ↦ (p₁ + t₁ • a) + charPOrthogovalMap p hk A B (w • b)
    have hsub : (charPOrthogovalPerm (p := p) hk hAB) '' l₂ ∩ l₁ ⊆ φ '' S := by
      rintro y ⟨⟨x, hx, rfl⟩, hy₁⟩
      rw [charPOrthogovalPerm_apply] at hy₁ ⊢
      rw [hl₂_eq] at hx; obtain ⟨w, rfl⟩ := hx
      rw [hl₁_eq] at hy₁; obtain ⟨v, hy₁⟩ := hy₁
      have hdecomp : p₂ + w • b = (p₂ + t₂ • b) + (w - t₂) • b := by
        rw [sub_smul]; abel
      rw [hdecomp, charPOrthogovalMap_add, hfu₀] at hy₁ ⊢
      refine ⟨w - t₂, ⟨v - t₁, ?_⟩, rfl⟩
      rw [sub_smul v t₁ a]; linear_combination hy₁
    exact ⟨(hSfin.image φ).subset hsub,
      (Set.ncard_le_ncard hsub (hSfin.image φ)).trans ((Set.ncard_image_le hSfin).trans hScard)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact ⟨Set.finite_empty, by simp⟩

/-- When `p < Nat.card F`, `(charPOrthogovalPerm hk hAB • std F k).lines ≠ (std F k).lines`. -/
theorem lines_charPOrthogovalPerm_smul_std_ne {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) (hcard : p < Nat.card F) :
    ((charPOrthogovalPerm (p := p) hk hAB) • AffineSpaceOn.std F k).lines ≠
      (AffineSpaceOn.std F k).lines := fun heq ↦ by
  have horth := isKOrthogoval_charPOrthogovalPerm_smul_std (p := p) hk hAB
  rw [AffineSpaceOn.isKOrthogoval_iff, heq] at horth
  exact (AffineSpaceOn.std F k).not_isKOrthogoval_self (by omega) hcard horth

/-- When `p < Nat.card F`, `charPOrthogovalPerm hk hAB • std F k ≠ std F k`. -/
theorem charPOrthogovalPerm_smul_std_ne {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ} (hk : 2 ≤ k) {A B : F}
    (hAB : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0) (hcard : p < Nat.card F) :
    (charPOrthogovalPerm (p := p) hk hAB) • AffineSpaceOn.std F k ≠ AffineSpaceOn.std F k :=
  fun h ↦ lines_charPOrthogovalPerm_smul_std_ne hk hAB hcard (congrArg AffineSpaceOn.lines h)

/-! ### 3. Boundary Analysis at `(p, n, k) = (2, 1, 2)` and Repaired `\label{thm:p-orth-char-p}` &
`\label{thm:ag_k_2n}` -/

/-- Over any division ring `K` with `Nat.card K = 2`, the lines of every `S : AffineSpaceOn K d X`
coincide with the family of all $2$-element subsets of `X`. -/
theorem AffineSpaceOn.lines_eq_pairs_of_natCard_eq_two {K : Type*} [DivisionRing K]
    {d : ℕ} {X : Type*} (hK : Nat.card K = 2) (S : AffineSpaceOn K d X) :
    S.lines = { u : Set X | u.ncard = 2 } := by
  ext u; refine ⟨fun hu ↦ by simpa [hK] using S.ncard_of_mem_lines hu, fun hu ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hu
  obtain ⟨l, ⟨hl, hxl, hyl⟩, -⟩ := S.existsUnique_line_of_ne hxy
  have hlcard : l.ncard = 2 := by simpa [hK] using S.ncard_of_mem_lines hl
  have heq : ({x, y} : Set X) = l :=
    Set.eq_of_subset_of_ncard_le (Set.insert_subset hxl (Set.singleton_subset_iff.mpr hyl))
      (by rw [hlcard, Set.ncard_pair hxy]) (Set.finite_of_ncard_pos (by omega))
  rwa [heq]

/-- Counterexample to `\label{thm:p-orth-char-p}` at `(p, n, k) = (2, 1, 2)`: over any division
ring `F` with `Nat.card F = 2`, no `Finset` of cardinality `2` of `AffineSpaceOn F 2 X` exists. -/
theorem not_exists_pair_isKOrthogoval_ag_two_f2 {F : Type*} [DivisionRing F] {X : Type*}
    (hF : Nat.card F = 2) :
    ¬ ∃ calS : Finset (AffineSpaceOn F 2 X), calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyKOrthogoval 2 (calS : Set (AffineSpaceOn F 2 X)) := by
  have _ : Subsingleton (AffineSpaceOn F 2 X) := AffineSpaceOn.subsingleton_of_natCard_eq_two hF
  rintro ⟨calS, hcard, -⟩
  obtain ⟨S₁, -, S₂, -, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < calS.card)
  exact hne (Subsingleton.elim S₁ S₂)

/-- Concrete counterexample to `\label{thm:p-orth-char-p}` at `(p, n, k) = (2, 1, 2)` and
`\label{thm:ag_k_2n}` at `(k, n) = (2, 1)` on `GaloisField 2 1`. -/
theorem not_exists_pair_isOrthogoval_ag_two_galoisField_two_one :
    ¬ ∃ calS : Finset (AffineSpaceOn (GaloisField 2 1) 2 (Fin 2 → GaloisField 2 1)),
      calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 1) 2 (Fin 2 → GaloisField 2 1))) := by
  rintro ⟨calS, hcard, horth⟩
  exact not_exists_pair_isKOrthogoval_ag_two_f2
    (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])
    ⟨calS, hcard, horth⟩

private lemma isKOrthogoval_of_natCard_le {K : Type*} [DivisionRing K] [Finite K]
    {d r : ℕ} {X : Type*} (hr : Nat.card K ≤ r) (S₁ S₂ : AffineSpaceOn K d X) :
    S₁.IsKOrthogoval r S₂ := fun l₁ hl₁ _ _ ↦ by
  have hfin₁ : l₁.Finite := Set.finite_of_ncard_ne_zero
    (by rw [S₁.ncard_of_mem_lines hl₁]; exact Nat.card_pos.ne')
  exact ⟨hfin₁.subset Set.inter_subset_left,
    (Set.ncard_le_ncard Set.inter_subset_left hfin₁).trans
      ((S₁.ncard_of_mem_lines hl₁).le.trans hr)⟩

private lemma exists_lines_ne_std_of_two_lt_card {K : Type*} [DivisionRing K]
    {k : ℕ} (hk : 2 ≤ k) (hcard : 2 < Nat.card K) :
    ∃ σ : Equiv.Perm (Fin k → K), (σ • AffineSpaceOn.std K k).lines ≠
      (AffineSpaceOn.std K k).lines := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard' : 2 < Fintype.card K := by simpa [Nat.card_eq_fintype_card] using hcard
  have hex_c : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, hno x]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp at hle; omega
  obtain ⟨c, hc0, hc1⟩ := hex_c
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : Fin k → K := Pi.single i₀ (1 : K)
  let e₁ : Fin k → K := Pi.single i₁ (1 : K)
  let σ : Equiv.Perm (Fin k → K) := Equiv.swap (0 : Fin k → K) e₁
  refine ⟨σ, fun heq ↦ ?_⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [e₀] using congrFun h i₀)
  let L : AffineSubspace K (Fin k → K) := AffineSubspace.mk' (0 : Fin k → K) (K ∙ e₀)
  have hL_mem : (L : Set (Fin k → K)) ∈ (AffineSpaceOn.std K k).lines := by
    rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff]
    exact ⟨L, ⟨(0 : Fin k → K), AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton he₀_ne], rfl⟩
  have himg_mem : σ '' (L : Set (Fin k → K)) ∈ (AffineSpaceOn.std K k).lines := by
    rw [← heq, AffineSpaceOn.lines_smul]; exact ⟨L, hL_mem, rfl⟩
  rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff] at himg_mem
  rcases himg_mem with ⟨W, -, -, hW⟩
  have he₁W : e₁ ∈ W := by
    change e₁ ∈ (W : Set _); rw [hW]
    exact ⟨(0 : Fin k → K), AffineSubspace.self_mem_mk' _ _, by simp [σ]⟩
  have he₀W : e₀ ∈ W := by
    change e₀ ∈ (W : Set _); rw [hW]
    have he₀L : e₀ ∈ L := by
      change e₀ ∈ AffineSubspace.mk' (0 : Fin k → K) (K ∙ e₀)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.mem_span_singleton_self _
    have hne1 : e₀ ≠ e₁ := fun h ↦ one_ne_zero (α := K)
      (by simpa [e₀, e₁, hi₀₁] using congrFun h i₀)
    exact ⟨e₀, he₀L, Equiv.swap_apply_of_ne_of_ne he₀_ne hne1⟩
  let w : Fin k → K := c • (e₀ - e₁) + e₁
  have hwW : w ∈ W := by
    have hdir : c • (e₀ - e₁) ∈ W.direction :=
      Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction he₀W he₁W)
    simpa [w, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir he₁W
  have hw_i₀ : w i₀ = c := by simp [w, e₀, e₁, hi₀₁]
  have hw_ne0 : w ≠ 0 := fun h ↦ hc0 (by simpa [hw_i₀] using congrFun h i₀)
  have hw_ne1 : w ≠ e₁ := fun h ↦ hc0 (by simpa [hw_i₀, e₁, hi₀₁] using congrFun h i₀)
  obtain ⟨u, huL, huw⟩ := (hW ▸ hwW : w ∈ σ '' (L : Set (Fin k → K)))
  have hu_eq : u = w := by
    simpa [σ, Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_ne1] using congrArg σ.symm huw
  rw [hu_eq] at huL
  change w ∈ AffineSubspace.mk' (0 : Fin k → K) (K ∙ e₀) at huL
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at huL
  obtain ⟨t, htw⟩ := huL
  have hwi₁ : w i₁ = 0 := by simpa [e₀, hi₀₁.symm] using (congrFun htw i₁).symm
  have hwi₁' : w i₁ = -c + 1 := by simp [w, e₀, e₁, hi₀₁.symm]
  rw [hwi₁] at hwi₁'
  exact hc1 (neg_inj.mp (eq_neg_of_add_eq_zero_left hwi₁'.symm))

private lemma exists_smul_std_ne_of_three_le {K : Type*} [Field K] {k : ℕ} (hk : 3 ≤ k) :
    ∃ τ : Equiv.Perm (Fin k → K), τ • AffineSpaceOn.std K k ≠ AffineSpaceOn.std K k := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have h02 : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg Fin.val h
  have h12 : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg Fin.val h
  let e₀ : Fin k → K := Pi.single i₀ (1 : K)
  let e₁ : Fin k → K := Pi.single i₁ (1 : K)
  let e₂ : Fin k → K := Pi.single i₂ (1 : K)
  let τ : Equiv.Perm (Fin k → K) := Equiv.swap (0 : Fin k → K) e₀
  refine ⟨τ, fun heq ↦ ?_⟩
  let H : AffineSubspace K (Fin k → K) := AffineSubspace.sumEq K (Fin k) (0 : K)
  have hH_mem : (H : Set (Fin k → K)) ∈ (AffineSpaceOn.std K k).subspaces (k - 1) := by
    rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff]
    exact ⟨H, AffineSubspace.sumEq_nonempty ⟨i₀⟩ (0 : K),
      by simpa [H] using AffineSubspace.finrank_direction_sumEq (K := K) (I := Fin k) ⟨i₀⟩ 0, rfl⟩
  have himg_mem : τ '' (H : Set (Fin k → K)) ∈ (AffineSpaceOn.std K k).subspaces (k - 1) := by
    rw [← congrArg (fun S ↦ S.subspaces (k - 1)) heq, AffineSpaceOn.subspaces_smul]
    exact ⟨H, hH_mem, rfl⟩
  rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff] at himg_mem
  rcases himg_mem with ⟨W, -, -, hW⟩
  have he₀W : e₀ ∈ W := by
    change e₀ ∈ (W : Set _); rw [hW]
    exact ⟨(0 : Fin k → K), by simp [H], by simp [τ]⟩
  let u₁ : Fin k → K := e₀ - e₁
  let u₂ : Fin k → K := e₀ - e₂
  have hm1_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr (one_ne_zero (α := K))
  have hu₁W : u₁ ∈ W := by
    change u₁ ∈ (W : Set _); rw [hW]
    have hne0 : u₁ ≠ 0 := fun h ↦ hm1_ne (by simpa [u₁, e₀, e₁, h01.symm] using congrFun h i₁)
    have hnee : u₁ ≠ e₀ := fun h ↦ hm1_ne (by simpa [u₁, e₀, e₁, h01.symm] using congrFun h i₁)
    exact ⟨u₁, by simp [u₁, e₀, e₁, H], Equiv.swap_apply_of_ne_of_ne hne0 hnee⟩
  have hu₂W : u₂ ∈ W := by
    change u₂ ∈ (W : Set _); rw [hW]
    have hne0 : u₂ ≠ 0 := fun h ↦ hm1_ne (by simpa [u₂, e₀, e₂, h02.symm] using congrFun h i₂)
    have hnee : u₂ ≠ e₀ := fun h ↦ hm1_ne (by simpa [u₂, e₀, e₂, h02.symm] using congrFun h i₂)
    exact ⟨u₂, by simp [u₂, e₀, e₂, H], Equiv.swap_apply_of_ne_of_ne hne0 hnee⟩
  let w : Fin k → K := (u₁ - e₀) + u₂
  have hwW : w ∈ W := by
    simpa [w, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction
      (AffineSubspace.vsub_mem_direction hu₁W he₀W) hu₂W
  have hw_i₁ : w i₁ = -1 := by simp [w, u₁, u₂, e₀, e₁, e₂, h01.symm, h12]
  have hw_ne0 : w ≠ 0 := fun h ↦ hm1_ne (by simpa [hw_i₁] using congrFun h i₁)
  have hw_nee : w ≠ e₀ := fun h ↦ hm1_ne (by simpa [hw_i₁, e₀, h01.symm] using congrFun h i₁)
  obtain ⟨v, hvH, hvw⟩ := (hW ▸ hwW : w ∈ τ '' (H : Set (Fin k → K)))
  have hv_eq : v = w := by
    simpa [τ, Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_nee] using congrArg τ.symm hvw
  rw [hv_eq] at hvH
  change w ∈ AffineSubspace.sumEq K (Fin k) (0 : K) at hvH
  rw [AffineSubspace.mem_sumEq_iff] at hvH
  have hsum_w : (∑ i : Fin k, w i) = -1 := by
    have hlin : w = e₀ - e₁ - e₂ := by ext i; simp [w, u₁, u₂]
    rw [hlin]; simp [e₀, e₁, e₂, Finset.sum_sub_distrib]
  exact hm1_ne (hsum_w ▸ hvH)

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Finite F]
    {p n : ℕ} [Fact p.Prime] (hcard : Nat.card F = p ^ n) : CharP F p := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨q, hq_char⟩ := CharP.exists F
  have hcard' : Fintype.card F = p ^ n := by simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨m, hq_prime, hqm⟩ := FiniteField.card F q
  have hdvd : q ∣ p ^ n := by rw [← hcard', hqm]; exact dvd_pow_self q m.ne_zero
  have hqp : p = q :=
    ((Fact.out : p.Prime).dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)
  rwa [hqp]

private lemma finset_pair_of_ne_of_isKOrthogoval {K : Type*} [DivisionRing K] {d r : ℕ}
    {X : Type*} {S₁ S₂ : AffineSpaceOn K d X} (hne : S₁ ≠ S₂) (horth : S₁.IsKOrthogoval r S₂) :
    ∃ calS : Finset (AffineSpaceOn K d X), calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyKOrthogoval r (calS : Set (AffineSpaceOn K d X)) := by
  classical
  refine ⟨{S₁, S₂}, Finset.card_pair hne, ?_⟩
  rw [AffineSpaceOn.isMutuallyKOrthogoval_iff, Finset.coe_insert, Finset.coe_singleton]
  exact Set.pairwise_pair.mpr fun _ ↦ ⟨horth, horth.symm⟩

/-- Whenever `2 < p ^ n` (i.e. excluding `p = 2, n = 1`), any finite field `F` of cardinality
`p ^ n` admits two `p`-orthogoval `AffineSpaceOn F k (Fin k → F)` structures with distinct line
sets (`S₁.lines ≠ S₂.lines`). -/
theorem exists_pair_isKOrthogoval_ag_char_p_lines_ne {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hgt : 2 < p ^ n) (hcard : Nat.card F = p ^ n) :
    ∃ S₁ S₂ : AffineSpaceOn F k (Fin k → F),
      S₁.lines ≠ S₂.lines ∧ S₁.IsKOrthogoval p S₂ := by
  have hp_prime : p.Prime := Fact.out
  by_cases hn2 : 2 ≤ n
  · have _ : CharP F p := charP_of_card_eq_prime_pow hcard
    obtain ⟨A, B, hAB⟩ := exists_linear_perturbation_eval_ne_zero
      (Polynomial.X ^ geomSum p k : Polynomial F)
    have hAB' : ∀ y : F, y ^ geomSum p k + A * y + B ≠ 0 := fun y ↦ by simpa using hAB y
    have hp_lt : p < Nat.card F := by
      rw [hcard]; exact (pow_one p).symm.trans_lt (Nat.pow_lt_pow_right hp_prime.one_lt hn2)
    exact ⟨(charPOrthogovalPerm (p := p) hk hAB') • AffineSpaceOn.std F k,
      AffineSpaceOn.std F k, lines_charPOrthogovalPerm_smul_std_ne hk hAB' hp_lt,
      isKOrthogoval_charPOrthogovalPerm_smul_std hk hAB'⟩
  · obtain rfl : n = 1 := by omega
    rw [pow_one] at hcard hgt
    obtain ⟨σ, hσ⟩ := exists_lines_ne_std_of_two_lt_card (K := F) hk (by omega)
    exact ⟨σ • AffineSpaceOn.std F k, AffineSpaceOn.std F k, hσ,
      isKOrthogoval_of_natCard_le (by omega) _ _⟩

/-- Sharp repaired `\label{thm:p-orth-char-p}` over any finite field `F` of cardinality `p ^ n`:
for `1 ≤ n`, `2 ≤ k`, and `(p, n, k) ≠ (2, 1, 2)`, there exists a pair of mutually $p$-orthogoval
`AffineSpaceOn F k (Fin k → F)` structures. -/
theorem exists_pair_isKOrthogoval_ag_char_p_of_card {F : Type*} [Field F] [Finite F]
    {p n k : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hne : ¬ (p = 2 ∧ n = 1 ∧ k = 2)) (hcard : Nat.card F = p ^ n) :
    ∃ calS : Finset (AffineSpaceOn F k (Fin k → F)), calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyKOrthogoval p (calS : Set (AffineSpaceOn F k (Fin k → F))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hgt : 2 < p ^ n
  · obtain ⟨S₁, S₂, hlines, horth⟩ :=
      exists_pair_isKOrthogoval_ag_char_p_lines_ne hn hk hgt hcard
    exact finset_pair_of_ne_of_isKOrthogoval
      (fun h ↦ hlines (congrArg AffineSpaceOn.lines h)) horth
  · have hp1 : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
    obtain rfl : p = 2 := by rw [pow_one] at hp1; omega
    obtain rfl : n = 1 := by
      by_contra hn1
      have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨τ, hτ⟩ := exists_smul_std_ne_of_three_le (K := F) (by omega : 3 ≤ k)
    exact finset_pair_of_ne_of_isKOrthogoval hτ
      (isKOrthogoval_of_natCard_le (by rw [hcard, pow_one]) _ _)

/-- Sharp repaired `\label{thm:p-orth-char-p}` on `GaloisField p n`: for `1 ≤ n`, `2 ≤ k`, and
`¬ (p = 2 ∧ n = 1 ∧ k = 2)`, there exists a pair of mutually $p$-orthogoval
$\mathrm{AG}(k, \mathbb{F}_{p^n})$ spaces. -/
theorem exists_pair_isKOrthogoval_ag_char_p {p n k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hne : ¬ (p = 2 ∧ n = 1 ∧ k = 2)) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField p n) k (Fin k → GaloisField p n)),
      calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyKOrthogoval p
        (calS : Set (AffineSpaceOn (GaloisField p n) k (Fin k → GaloisField p n))) :=
  exists_pair_isKOrthogoval_ag_char_p_of_card hn hk hne (GaloisField.card p n (by omega))

/-- Sharp repaired `\label{thm:ag_k_2n}` over any finite field `F` of cardinality `2 ^ n`:
for `2 ≤ k`, `1 ≤ n`, and `¬ (k = 2 ∧ n = 1)`, there exists a pair of mutually orthogoval
`AffineSpaceOn F k (Fin k → F)` structures. -/
theorem exists_pair_isOrthogoval_ag_char_two_of_card {F : Type*} [Field F] [Finite F]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hne : ¬ (k = 2 ∧ n = 1))
    (hcard : Nat.card F = 2 ^ n) :
    ∃ calS : Finset (AffineSpaceOn F k (Fin k → F)), calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS : Set (AffineSpaceOn F k (Fin k → F))) :=
  exists_pair_isKOrthogoval_ag_char_p_of_card (p := 2) hn hk
    (by rintro ⟨-, hn1, hk2⟩; exact hne ⟨hk2, hn1⟩) hcard

/-- Sharp repaired `\label{thm:ag_k_2n}` on `GaloisField 2 n`: for `2 ≤ k`, `1 ≤ n`, and
`¬ (k = 2 ∧ n = 1)`, there exists a pair of mutually orthogoval $\mathrm{AG}(k, \mathbb{F}_{2^n})$
spaces. -/
theorem exists_pair_isOrthogoval_ag_char_two {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hne : ¬ (k = 2 ∧ n = 1)) :
    ∃ calS : Finset (AffineSpaceOn (GaloisField 2 n) k (Fin k → GaloisField 2 n)),
      calS.card = 2 ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn (GaloisField 2 n) k (Fin k → GaloisField 2 n))) :=
  exists_pair_isOrthogoval_ag_char_two_of_card hk hn hne (GaloisField.card 2 n (by omega))

/-- For `2 ≤ k` and `2 ≤ n`, any finite field `F` of cardinality `2 ^ n` admits two orthogoval
`AffineSpaceOn F k (Fin k → F)` structures with distinct line sets (`S₁.lines ≠ S₂.lines`). -/
theorem exists_pair_isOrthogoval_ag_char_two_lines_ne {F : Type*} [Field F] [Finite F]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hcard : Nat.card F = 2 ^ n) :
    ∃ S₁ S₂ : AffineSpaceOn F k (Fin k → F),
      S₁.lines ≠ S₂.lines ∧ S₁.IsOrthogoval S₂ :=
  exists_pair_isKOrthogoval_ag_char_p_lines_ne (p := 2) (by omega) hk
    ((pow_one 2).symm.trans_lt (Nat.pow_lt_pow_right (by omega) hn)) hcard

/-! ### 4. Product Permutations and Additive Dimension Lifting (`\label{thm:lo-add-dim}`) -/

private def finProjLeft {K : Type*} {m n : ℕ} (z : Fin (m + n) → K) : Fin m → K :=
  fun i ↦ z (Fin.castAdd n i)

private def finProjRight {K : Type*} {m n : ℕ} (z : Fin (m + n) → K) : Fin n → K :=
  fun j ↦ z (Fin.natAdd m j)

private def finAppend {K : Type*} {m n : ℕ} (x : Fin m → K) (y : Fin n → K) : Fin (m + n) → K :=
  Fin.addCases (motive := fun _ ↦ K) x y

@[simp] private lemma finAppend_proj {K : Type*} {m n : ℕ} (z : Fin (m + n) → K) :
    finAppend (finProjLeft z) (finProjRight z) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [finAppend, finProjLeft, finProjRight]

@[simp] private lemma finProjLeft_append {K : Type*} {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) : finProjLeft (finAppend x y) = x := by
  ext i; simp [finAppend, finProjLeft]

@[simp] private lemma finProjRight_append {K : Type*} {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) : finProjRight (finAppend x y) = y := by
  ext j; simp [finAppend, finProjRight]

/-- Product of permutations `f : Equiv.Perm (Fin m → K)` and `g : Equiv.Perm (Fin n → K)` acting
coordinatewise on `Fin (m + n) → K` via `(Fin m → K) × (Fin n → K)`. -/
def permProdEquiv {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K)) :
    Equiv.Perm (Fin (m + n) → K) where
  toFun z := finAppend (f (finProjLeft z)) (g (finProjRight z))
  invFun z := finAppend (f.symm (finProjLeft z)) (g.symm (finProjRight z))
  left_inv z := by simp
  right_inv z := by simp

lemma permProdEquiv_def {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K)) (z : Fin (m + n) → K) :
    permProdEquiv f g z =
      Fin.addCases (motive := fun _ ↦ K)
        (f (fun i ↦ z (Fin.castAdd n i))) (g (fun j ↦ z (Fin.natAdd m j))) := by rfl

@[simp] lemma permProdEquiv_castAdd {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K))
    (z : Fin (m + n) → K) (i : Fin m) :
    permProdEquiv f g z (Fin.castAdd n i) = f (fun i' ↦ z (Fin.castAdd n i')) i := by
  simp [permProdEquiv, finAppend]; rfl

@[simp] lemma permProdEquiv_natAdd {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K))
    (z : Fin (m + n) → K) (j : Fin n) :
    permProdEquiv f g z (Fin.natAdd m j) = g (fun j' ↦ z (Fin.natAdd m j')) j := by
  simp [permProdEquiv, finAppend]; rfl

@[simp] lemma permProdEquiv_addCases {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K))
    (x : Fin m → K) (y : Fin n → K) :
    permProdEquiv f g (Fin.addCases (motive := fun _ ↦ K) x y) =
      Fin.addCases (motive := fun _ ↦ K) (f x) (g y) := by
  change finAppend (f (finProjLeft (finAppend x y))) (g (finProjRight (finAppend x y))) =
    finAppend (f x) (g y)
  simp

@[simp] lemma permProdEquiv_symm {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K)) :
    (permProdEquiv f g).symm = permProdEquiv f.symm g.symm := by rfl

@[simp] lemma permProdEquiv_inv {K : Type*} {m n : ℕ}
    (f : Equiv.Perm (Fin m → K)) (g : Equiv.Perm (Fin n → K)) :
    (permProdEquiv f g)⁻¹ = permProdEquiv f⁻¹ g⁻¹ := by rfl

@[simp] lemma permProdEquiv_mul {K : Type*} {m n : ℕ}
    (f₁ f₂ : Equiv.Perm (Fin m → K)) (g₁ g₂ : Equiv.Perm (Fin n → K)) :
    permProdEquiv f₁ g₁ * permProdEquiv f₂ g₂ = permProdEquiv (f₁ * f₂) (g₁ * g₂) := by
  ext z k; simp [Equiv.Perm.mul_def, permProdEquiv]

private lemma image_param_mem_lines_std {K : Type*} [DivisionRing K] {N d : ℕ}
    (π : (Fin N → K) →ₗ[K] (Fin d → K)) {p v : Fin N → K} (hπv : π v ≠ 0) :
    π '' { z : Fin N → K | ∃ c : K, z = p + c • v } ∈ (AffineSpaceOn.std K d).lines := by
  rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff]
  let W : AffineSubspace K (Fin d → K) := AffineSubspace.mk' (π p) (K ∙ π v)
  refine ⟨W, ⟨π p, AffineSubspace.self_mem_mk' _ _⟩,
    by rw [AffineSubspace.direction_mk', finrank_span_singleton hπv], ?_⟩
  ext x; simp only [W, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton, Set.mem_image, Set.mem_ofPred]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨p + c • v, ⟨c, rfl⟩, by rw [map_add, map_smul, hc, add_sub_cancel]⟩
  · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by rw [map_add, map_smul, add_sub_cancel_left]⟩

private lemma proj_inter_finite_and_ncard_le {K : Type*} [DivisionRing K] {N d r : ℕ}
    (hr : 1 ≤ r) (π : (Fin N → K) →ₗ[K] (Fin d → K))
    {P : Equiv.Perm (Fin N → K)} {f : Equiv.Perm (Fin d → K)}
    (hcomm : ∀ z, π (P z) = f (π z))
    (hf : (AffineSpaceOn.std K d).IsKOrthomorphism r f)
    {p₁ v₁ : Fin N → K} (hπv₁ : π v₁ ≠ 0)
    {l₂ : Set (Fin N → K)} (hl₂ : l₂ ∈ (AffineSpaceOn.std K N).lines) :
    let l₁ := { z : Fin N → K | ∃ c : K, z = p₁ + c • v₁ }
    (P '' l₁ ∩ l₂).Finite ∧ (P '' l₁ ∩ l₂).ncard ≤ r := by
  intro l₁
  have hπ_l₁ : π '' l₁ ∈ (AffineSpaceOn.std K d).lines := image_param_mem_lines_std π hπv₁
  have hinj_l₁ : Set.InjOn π l₁ := fun z₁ ⟨c₁, h₁⟩ z₂ ⟨c₂, h₂⟩ heq ↦ by
    subst h₁ h₂; simp only [map_add, map_smul] at heq
    have hsub : (c₁ - c₂) • π v₁ = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
    rw [sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hπv₁)]
  let S := P '' l₁ ∩ l₂
  have hinj_S : Set.InjOn π S := by
    rintro w₁ ⟨⟨z₁, hz₁, rfl⟩, -⟩ w₂ ⟨⟨z₂, hz₂, rfl⟩, -⟩ heq
    rw [hcomm, hcomm] at heq
    rw [hinj_l₁ hz₁ hz₂ (f.injective heq)]
  have hsub : π '' S ⊆ f '' (π '' l₁) ∩ (π '' l₂) := by
    rintro x ⟨w, ⟨⟨z, hz, hzw⟩, hw₂⟩, rfl⟩
    subst hzw
    exact ⟨⟨π z, ⟨z, hz, rfl⟩, (hcomm z).symm⟩, ⟨P z, hw₂, rfl⟩⟩
  have hcard_eq : (π '' S).Finite → S.Finite ∧ S.ncard = (π '' S).ncard := fun hfin ↦
    ⟨(Set.finite_image_iff hinj_S).mp hfin, by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_congr hinj_S.bijOn_image.equiv]⟩
  obtain ⟨p₂, v₂, -, hl₂_eq⟩ := exists_point_dir_of_mem_lines_std hl₂
  by_cases hπv₂ : π v₂ ≠ 0
  · have hπ_l₂ : π '' l₂ ∈ (AffineSpaceOn.std K d).lines := by
      rw [hl₂_eq]; exact image_param_mem_lines_std π hπv₂
    obtain ⟨hfin, hle⟩ := hf _ hπ_l₁ _ hπ_l₂
    obtain ⟨hSfin, hSeq⟩ := hcard_eq (hfin.subset hsub)
    exact ⟨hSfin, hSeq.trans_le ((Set.ncard_le_ncard hsub hfin).trans hle)⟩
  · push Not at hπv₂
    have hsub_sing : π '' S ⊆ {π p₂} := by
      refine hsub.trans (Set.inter_subset_right.trans ?_)
      rintro x ⟨z, hz, rfl⟩
      rw [hl₂_eq] at hz; obtain ⟨c, rfl⟩ := hz
      simp [map_add, map_smul, hπv₂]
    obtain ⟨hSfin, hSeq⟩ := hcard_eq ((Set.finite_singleton _).subset hsub_sing)
    exact ⟨hSfin, hSeq.trans_le
      ((Set.ncard_le_ncard hsub_sing (Set.finite_singleton _)).trans (by simp [hr]))⟩

/-- Product $r$-orthogovality for `permProdEquiv`: for `1 ≤ r`, if `f₁ • std` is $r$-orthogoval to
`f₂ • std` in dimension `m` and `g₁ • std` is $r$-orthogoval to `g₂ • std` in dimension `n`, then
`permProdEquiv f₁ g₁ • std` is $r$-orthogoval to `permProdEquiv f₂ g₂ • std` in dimension
`m + n`. -/
theorem isKOrthogoval_permProdEquiv_smul_std {K : Type*} [DivisionRing K] {m n r : ℕ}
    (hr : 1 ≤ r) {f₁ f₂ : Equiv.Perm (Fin m → K)} {g₁ g₂ : Equiv.Perm (Fin n → K)}
    (hf : (f₁ • AffineSpaceOn.std K m).IsKOrthogoval r (f₂ • AffineSpaceOn.std K m))
    (hg : (g₁ • AffineSpaceOn.std K n).IsKOrthogoval r (g₂ • AffineSpaceOn.std K n)) :
    (permProdEquiv f₁ g₁ • AffineSpaceOn.std K (m + n)).IsKOrthogoval r
      (permProdEquiv f₂ g₂ • AffineSpaceOn.std K (m + n)) := by
  rw [← AffineSpaceOn.isKOrthogoval_smul_iff (permProdEquiv f₂ g₂)⁻¹,
    ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul, permProdEquiv_inv, permProdEquiv_mul]
  rw [← AffineSpaceOn.isKOrthogoval_smul_iff f₂⁻¹, ← mul_smul, ← mul_smul,
    inv_mul_cancel, one_smul, ← AffineSpaceOn.isKOrthomorphism_iff_smul_isKOrthogoval] at hf
  rw [← AffineSpaceOn.isKOrthogoval_smul_iff g₂⁻¹, ← mul_smul, ← mul_smul,
    inv_mul_cancel, one_smul, ← AffineSpaceOn.isKOrthomorphism_iff_smul_isKOrthogoval] at hg
  let π₁ : (Fin (m + n) → K) →ₗ[K] (Fin m → K) :=
    { toFun := finProjLeft, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₂ : (Fin (m + n) → K) →ₗ[K] (Fin n → K) :=
    { toFun := finProjRight, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← AffineSpaceOn.isKOrthomorphism_iff_smul_isKOrthogoval, AffineSpaceOn.isKOrthomorphism_iff]
  intro l₁ hl₁ l₂ hl₂
  obtain ⟨p₁, v₁, hv₁, rfl⟩ := exists_point_dir_of_mem_lines_std hl₁
  by_cases hu : π₁ v₁ ≠ 0
  · refine proj_inter_finite_and_ncard_le hr π₁ ?_ hf hu hl₂
    intro z
    change finProjLeft (finAppend ((f₂⁻¹ * f₁) (finProjLeft z)) ((g₂⁻¹ * g₁) (finProjRight z))) =
      (f₂⁻¹ * f₁) (finProjLeft z)
    simp
  · push Not at hu
    have hw : π₂ v₁ ≠ 0 := fun hw0 ↦ hv₁ <| by
      rw [← finAppend_proj v₁]
      change finAppend (π₁ v₁) (π₂ v₁) = 0
      rw [hu, hw0]; ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [finAppend]
    refine proj_inter_finite_and_ncard_le hr π₂ ?_ hg hw hl₂
    intro z
    change finProjRight (finAppend ((f₂⁻¹ * f₁) (finProjLeft z)) ((g₂⁻¹ * g₁) (finProjRight z))) =
      (g₂⁻¹ * g₁) (finProjRight z)
    simp

/-- Product orthogovality (`r = 2`) for `permProdEquiv`. -/
theorem isOrthogoval_permProdEquiv_smul_std {K : Type*} [DivisionRing K] {m n : ℕ}
    {f₁ f₂ : Equiv.Perm (Fin m → K)} {g₁ g₂ : Equiv.Perm (Fin n → K)}
    (hf : (f₁ • AffineSpaceOn.std K m).IsOrthogoval (f₂ • AffineSpaceOn.std K m))
    (hg : (g₁ • AffineSpaceOn.std K n).IsOrthogoval (g₂ • AffineSpaceOn.std K n)) :
    (permProdEquiv f₁ g₁ • AffineSpaceOn.std K (m + n)).IsOrthogoval
      (permProdEquiv f₂ g₂ • AffineSpaceOn.std K (m + n)) :=
  isKOrthogoval_permProdEquiv_smul_std (by omega) hf hg

private lemma mem_subspaces_std_image_of_permProdEquiv_fix {K : Type*} [DivisionRing K]
    {m n j : ℕ} {f : Equiv.Perm (Fin m → K)} {g : Equiv.Perm (Fin n → K)}
    (hfix : permProdEquiv f g • AffineSpaceOn.std K (m + n) = AffineSpaceOn.std K (m + n))
    {s : Set (Fin m → K)} (hs : s ∈ (AffineSpaceOn.std K m).subspaces j) :
    f '' s ∈ (AffineSpaceOn.std K m).subspaces j := by
  rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff] at hs ⊢
  rcases hs with ⟨W, ⟨p₀, hp₀⟩, hdim, rfl⟩
  let ι₀ : (Fin m → K) →ₗ[K] (Fin (m + n) → K) :=
    { toFun := fun x ↦ finAppend x 0
      map_add' := fun x₁ x₂ ↦ by
        ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [finAppend]
      map_smul' := fun c x ↦ by
        ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [finAppend, smul_eq_mul] }
  have hι₀_inj : Function.Injective (ι₀.domRestrict W.direction) := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦
    Subtype.ext (by simpa [LinearMap.domRestrict, ι₀] using congrArg finProjLeft h)
  let c₀ : Fin (m + n) → K := finAppend 0 (g.symm 0)
  let W_lift : AffineSubspace K (Fin (m + n) → K) :=
    AffineSubspace.mk' (ι₀ p₀ + c₀) (W.direction.map ι₀)
  have hlift_mem : (W_lift : Set _) ∈ (AffineSpaceOn.std K (m + n)).subspaces j := by
    rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff]
    refine ⟨W_lift, ⟨ι₀ p₀ + c₀, AffineSubspace.self_mem_mk' _ _⟩, ?_, rfl⟩
    have hrange : W.direction.map ι₀ = LinearMap.range (ι₀.domRestrict W.direction) := by
      ext z; simp [LinearMap.domRestrict]
    rw [AffineSubspace.direction_mk', hrange, LinearMap.finrank_range_of_inj hι₀_inj, hdim]
  have himg_eq : permProdEquiv f g '' (W_lift : Set _) = ι₀ '' (f '' (W : Set _)) := by
    ext z; simp only [W_lift, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_map, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, huw⟩, rfl⟩
      have hw : w = finAppend (p₀ + u) (g.symm 0) := by
        rw [eq_add_of_sub_eq huw.symm]
        ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
          simp [ι₀, c₀, finAppend, add_comm]
      refine ⟨f (p₀ + u), ⟨p₀ + u, ?_, rfl⟩, ?_⟩
      · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu hp₀
      · rw [hw]; change ι₀ (f (p₀ + u)) =
          finAppend (f (finProjLeft (finAppend (p₀ + u) (g.symm 0))))
            (g (finProjRight (finAppend (p₀ + u) (g.symm 0))))
        simp [ι₀]
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨finAppend x (g.symm 0), ⟨x - p₀, AffineSubspace.vsub_mem_direction hx hp₀, ?_⟩, ?_⟩
      · ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [ι₀, c₀, finAppend]
      · change finAppend (f (finProjLeft (finAppend x (g.symm 0))))
          (g (finProjRight (finAppend x (g.symm 0)))) = ι₀ (f x)
        simp [ι₀]
  have himg_mem : ι₀ '' (f '' (W : Set _)) ∈ (AffineSpaceOn.std K (m + n)).subspaces j := by
    rw [← himg_eq, ← congrArg (fun S ↦ S.subspaces j) hfix, AffineSpaceOn.subspaces_smul]
    exact ⟨W_lift, hlift_mem, rfl⟩
  rw [AffineSpaceOn.subspaces_std, mem_stdAffineFlatsOfDim_iff] at himg_mem
  rcases himg_mem with ⟨U, -, hUdim, hU⟩
  let π₁ : (Fin (m + n) → K) →ₗ[K] (Fin m → K) :=
    { toFun := finProjLeft, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hu₀U : ι₀ (f p₀) ∈ U := by
    change ι₀ (f p₀) ∈ (U : Set _); rw [hU]; exact ⟨f p₀, ⟨p₀, hp₀, rfl⟩, rfl⟩
  let W₂ : AffineSubspace K (Fin m → K) := AffineSubspace.mk' (f p₀) (U.direction.map π₁)
  have hW₂_coe : (W₂ : Set _) = f '' (W : Set _) := by
    ext y; simp only [W₂, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_map, Set.mem_image]
    constructor
    · rintro ⟨v, hv, hvy⟩
      have hvU : v + ι₀ (f p₀) ∈ (U : Set _) := by
        simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hu₀U
      rw [hU] at hvU; obtain ⟨y', hy'W, hy'eq⟩ := hvU
      have hy'_eq : y' = y := by
        have hproj : finProjLeft (finAppend y' 0) = finProjLeft (v + finAppend (f p₀) 0) :=
          congrArg finProjLeft hy'eq
        have hproj' : y' = π₁ v + f p₀ := by
          rw [finProjLeft_append] at hproj
          exact hproj.trans (by ext i; simp [finProjLeft, finAppend]; rfl)
        rw [hproj', hvy, sub_add_cancel]
      rwa [← hy'_eq]
    · rintro ⟨x, hxW, rfl⟩
      have hxU : ι₀ (f x) ∈ U := by
        change ι₀ (f x) ∈ (U : Set _); rw [hU]; exact ⟨f x, ⟨x, hxW, rfl⟩, rfl⟩
      refine ⟨ι₀ (f x) - ι₀ (f p₀), AffineSubspace.vsub_mem_direction hxU hu₀U, ?_⟩
      rw [map_sub]
      change finProjLeft (finAppend (f x) 0) - finProjLeft (finAppend (f p₀) 0) = f x - f p₀
      simp
  refine ⟨W₂, ⟨f p₀, AffineSubspace.self_mem_mk' _ _⟩, ?_, hW₂_coe⟩
  have hπ_inj : Function.Injective (π₁.domRestrict U.direction) := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    apply Subtype.ext
    have hdiff : v₁ - v₂ ∈ U.direction := Submodule.sub_mem _ hv₁ hv₂
    have hmemU : (v₁ - v₂) + ι₀ (f p₀) ∈ (U : Set _) := by
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdiff hu₀U
    rw [hU] at hmemU; obtain ⟨y, -, hy⟩ := hmemU
    have hright : finProjRight (v₁ - v₂) = 0 := by
      have hr : finProjRight (finAppend y 0) = finProjRight ((v₁ - v₂) + finAppend (f p₀) 0) :=
        congrArg finProjRight hy
      ext j; simpa [finProjRight, finAppend] using (congrFun hr j).symm
    have hleft : finProjLeft (v₁ - v₂) = 0 := by
      have hl : π₁ (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      exact hl
    refine sub_eq_zero.mp ?_
    rw [← finAppend_proj (v₁ - v₂), hleft, hright]
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [finAppend]
  have hrange : U.direction.map π₁ = LinearMap.range (π₁.domRestrict U.direction) := by
    ext x; simp [LinearMap.domRestrict]
  rw [AffineSubspace.direction_mk', hrange, LinearMap.finrank_range_of_inj hπ_inj, hUdim]

/-- Left-injectivity of `permProdEquiv` on `AffineSpaceOn.std`: equality of product actions on
`std K (m + n)` implies equality of the first-factor actions on `std K m`. -/
theorem permProdEquiv_smul_std_eq_imp_left {K : Type*} [DivisionRing K] {m n : ℕ}
    {f₁ f₂ : Equiv.Perm (Fin m → K)} {g₁ g₂ : Equiv.Perm (Fin n → K)}
    (h : permProdEquiv f₁ g₁ • AffineSpaceOn.std K (m + n) =
         permProdEquiv f₂ g₂ • AffineSpaceOn.std K (m + n)) :
    f₁ • AffineSpaceOn.std K m = f₂ • AffineSpaceOn.std K m := by
  have hfix : permProdEquiv (f₂⁻¹ * f₁) (g₂⁻¹ * g₁) • AffineSpaceOn.std K (m + n) =
      AffineSpaceOn.std K (m + n) := by
    rw [← permProdEquiv_mul, ← permProdEquiv_inv, mul_smul, h, inv_smul_smul]
  have hfix_inv : permProdEquiv (f₁⁻¹ * f₂) (g₁⁻¹ * g₂) • AffineSpaceOn.std K (m + n) =
      AffineSpaceOn.std K (m + n) := by
    rw [← permProdEquiv_mul, ← permProdEquiv_inv, mul_smul, h.symm, inv_smul_smul]
  have h1 : (f₂⁻¹ * f₁) • AffineSpaceOn.std K m = AffineSpaceOn.std K m := by
    apply AffineSpaceOn.ext_subspaces; intro j; apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩; exact mem_subspaces_std_image_of_permProdEquiv_fix hfix hs
    · intro u hu
      have himg := mem_subspaces_std_image_of_permProdEquiv_fix hfix_inv hu
      refine ⟨(f₁⁻¹ * f₂) '' u, himg, ?_⟩
      rw [Set.image_image]; ext x
      have hmul : ∀ z, (f₂⁻¹ * f₁) ((f₁⁻¹ * f₂) z) = z := fun z ↦ by
        change ((f₂⁻¹ * f₁) * (f₁⁻¹ * f₂)) • z = z; simp
      simp only [Set.mem_image, hmul, exists_eq_right]
  calc f₁ • AffineSpaceOn.std K m
      = (f₂ * (f₂⁻¹ * f₁)) • AffineSpaceOn.std K m := by simp
    _ = f₂ • ((f₂⁻¹ * f₁) • AffineSpaceOn.std K m) := mul_smul _ _ _
    _ = f₂ • AffineSpaceOn.std K m := by rw [h1]

/-- General $r$-orthogoval dimension-addition theorem (`1 ≤ r`) over any division ring `F` and
arbitrary ambient point sets `X₁, X₂`. -/
theorem exists_isMutuallyKOrthogoval_ag_add {F : Type*} [DivisionRing F] {m n k r : ℕ}
    {X₁ X₂ : Type*} (hr : 1 ≤ r)
    (hm : ∃ calS₁ : Finset (AffineSpaceOn F m X₁), calS₁.card = k ∧
      AffineSpaceOn.IsMutuallyKOrthogoval r (calS₁ : Set (AffineSpaceOn F m X₁)))
    (hn : ∃ calS₂ : Finset (AffineSpaceOn F n X₂), calS₂.card = k ∧
      AffineSpaceOn.IsMutuallyKOrthogoval r (calS₂ : Set (AffineSpaceOn F n X₂))) :
    ∃ calS : Finset (AffineSpaceOn F (m + n) (Fin (m + n) → F)), calS.card = k ∧
      AffineSpaceOn.IsMutuallyKOrthogoval r
        (calS : Set (AffineSpaceOn F (m + n) (Fin (m + n) → F))) := by
  classical
  rcases eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨∅, Finset.card_empty, by simp⟩
  obtain ⟨calS₁, hcard₁, horth₁⟩ := hm
  obtain ⟨calS₂, hcard₂, horth₂⟩ := hn
  obtain ⟨T₁, _⟩ := Finset.card_pos.mp (hcard₁ ▸ hk_pos)
  obtain ⟨T₂, _⟩ := Finset.card_pos.mp (hcard₂ ▸ hk_pos)
  obtain ⟨e₁, _⟩ := T₁.exists_equiv
  obtain ⟨e₂, _⟩ := T₂.exists_equiv
  let calS₁' : Finset (AffineSpaceOn F m (Fin m → F)) :=
    calS₁.map ⟨AffineSpaceOn.map e₁.symm, AffineSpaceOn.map_injective e₁.symm⟩
  let calS₂' : Finset (AffineSpaceOn F n (Fin n → F)) :=
    calS₂.map ⟨AffineSpaceOn.map e₂.symm, AffineSpaceOn.map_injective e₂.symm⟩
  let idx₁ : Fin k ≃ calS₁' := (calS₁'.equivFinOfCardEq (by simp [calS₁', hcard₁])).symm
  let idx₂ : Fin k ≃ calS₂' := (calS₂'.equivFinOfCardEq (by simp [calS₂', hcard₂])).symm
  let f : Fin k → Equiv.Perm (Fin m → F) := fun i ↦ Classical.choose (idx₁ i).1.exists_equiv
  have hf_spec : ∀ i : Fin k, f i • AffineSpaceOn.std F m = (idx₁ i).1 := fun i ↦ by
    rw [AffineSpaceOn.smul_std]; exact (Classical.choose_spec (idx₁ i).1.exists_equiv).symm
  let g : Fin k → Equiv.Perm (Fin n → F) := fun i ↦ Classical.choose (idx₂ i).1.exists_equiv
  have hg_spec : ∀ i : Fin k, g i • AffineSpaceOn.std F n = (idx₂ i).1 := fun i ↦ by
    rw [AffineSpaceOn.smul_std]; exact (Classical.choose_spec (idx₂ i).1.exists_equiv).symm
  let C : Fin k → AffineSpaceOn F (m + n) (Fin (m + n) → F) :=
    fun i ↦ permProdEquiv (f i) (g i) • AffineSpaceOn.std F (m + n)
  have hC_inj : Function.Injective C := fun i j hij ↦ by
    have hleft := permProdEquiv_smul_std_eq_imp_left hij
    rw [hf_spec i, hf_spec j] at hleft
    exact idx₁.injective (Subtype.ext hleft)
  have horth₁' : AffineSpaceOn.IsMutuallyKOrthogoval r
      (calS₁' : Set (AffineSpaceOn F m (Fin m → F))) := by
    intro u₁ hu₁ u₂ hu₂ hne
    simp only [calS₁', Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu₁ hu₂
    obtain ⟨A₁, hA₁, rfl⟩ := hu₁; obtain ⟨A₂, hA₂, rfl⟩ := hu₂
    exact (AffineSpaceOn.isKOrthogoval_map_iff e₁.symm).mpr
      (horth₁ hA₁ hA₂ fun h ↦ hne (congrArg (AffineSpaceOn.map e₁.symm) h))
  have horth₂' : AffineSpaceOn.IsMutuallyKOrthogoval r
      (calS₂' : Set (AffineSpaceOn F n (Fin n → F))) := by
    intro u₁ hu₁ u₂ hu₂ hne
    simp only [calS₂', Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu₁ hu₂
    obtain ⟨B₁, hB₁, rfl⟩ := hu₁; obtain ⟨B₂, hB₂, rfl⟩ := hu₂
    exact (AffineSpaceOn.isKOrthogoval_map_iff e₂.symm).mpr
      (horth₂ hB₁ hB₂ fun h ↦ hne (congrArg (AffineSpaceOn.map e₂.symm) h))
  refine ⟨Finset.univ.map ⟨C, hC_inj⟩, by simp, ?_⟩
  rw [AffineSpaceOn.isMutuallyKOrthogoval_iff]
  rintro _ hci _ hcj hne
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hci hcj
  obtain ⟨i, rfl⟩ := hci; obtain ⟨j, rfl⟩ := hcj
  have hij : i ≠ j := fun h ↦ hne (congrArg C h)
  have hAi : f i • AffineSpaceOn.std F m ≠ f j • AffineSpaceOn.std F m := by
    rw [hf_spec, hf_spec]; exact Subtype.coe_injective.ne (idx₁.injective.ne hij)
  have hBi : g i • AffineSpaceOn.std F n ≠ g j • AffineSpaceOn.std F n := by
    rw [hg_spec, hg_spec]; exact Subtype.coe_injective.ne (idx₂.injective.ne hij)
  refine isKOrthogoval_permProdEquiv_smul_std hr ?_ ?_
  · rw [hf_spec, hf_spec]; exact horth₁' (idx₁ i).2 (idx₁ j).2 (by rwa [← hf_spec, ← hf_spec])
  · rw [hg_spec, hg_spec]; exact horth₂' (idx₂ i).2 (idx₂ j).2 (by rwa [← hg_spec, ← hg_spec])

/-- Additive dimension lifting (`\label{thm:lo-add-dim}`) from arbitrary ambient point sets `X₁`
and `X₂`. -/
theorem exists_isMutuallyOrthogoval_ag_add_of_pointSets {F : Type*} [DivisionRing F]
    {m n k : ℕ} {X₁ X₂ : Type*}
    (hm : ∃ calS₁ : Finset (AffineSpaceOn F m X₁), calS₁.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS₁ : Set (AffineSpaceOn F m X₁)))
    (hn : ∃ calS₂ : Finset (AffineSpaceOn F n X₂), calS₂.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS₂ : Set (AffineSpaceOn F n X₂))) :
    ∃ calS : Finset (AffineSpaceOn F (m + n) (Fin (m + n) → F)), calS.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (m + n) (Fin (m + n) → F))) :=
  exists_isMutuallyKOrthogoval_ag_add (r := 2) (by omega) hm hn

/-- Additive dimension lifting (`\label{thm:lo-add-dim}`): if there exists a set of `k` mutually
orthogoval $\mathrm{AG}(m, F)$ spaces and a set of `k` mutually orthogoval $\mathrm{AG}(n, F)$
spaces, then there exists a set of `k` mutually orthogoval $\mathrm{AG}(m + n, F)$ spaces. -/
theorem exists_isMutuallyOrthogoval_ag_add {F : Type*} [DivisionRing F] {m n k : ℕ}
    (hm : ∃ calS₁ : Finset (AffineSpaceOn F m (Fin m → F)), calS₁.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS₁ : Set (AffineSpaceOn F m (Fin m → F))))
    (hn : ∃ calS₂ : Finset (AffineSpaceOn F n (Fin n → F)), calS₂.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval (calS₂ : Set (AffineSpaceOn F n (Fin n → F)))) :
    ∃ calS : Finset (AffineSpaceOn F (m + n) (Fin (m + n) → F)), calS.card = k ∧
      AffineSpaceOn.IsMutuallyOrthogoval
        (calS : Set (AffineSpaceOn F (m + n) (Fin (m + n) → F))) :=
  exists_isMutuallyOrthogoval_ag_add_of_pointSets hm hn

end Papers.arxiv_2403_12860

end
