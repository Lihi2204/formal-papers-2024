module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.FermionWedge
public import Papers.arxiv_2403_18141.FredholmTau

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Occupation Projectors, Dressed Fermions, and the Quasi-Free KMS Wick Determinant

This module formalizes fermionic occupation projectors $\psi_x \psi_x^*$, normal-ordered products,
the dressed fermionic operators $\Psi_x(t, t')$ and $\Psi_y^*(t, t')$ together with their
canonical anticommutation relations (CAR), and the quasi-free KMS Wick determinant identity
expressing expectations of normal-ordered and occupation products as determinants of the
correlation kernel $K_{t,t',\sigma}$, specialized in particular to the charge-zero vacuum
expectation on `WedgeHilbert`, from Pierre Lazag's *The 2D Toda lattice hierarchy for
multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`, Sections 2.3 and 4.2--4.3).

## Main declarations

* `Papers.«arxiv-2403.18141».occProjCLM`, `Papers.«arxiv-2403.18141».occProjList`,
  `Papers.«arxiv-2403.18141».occProjFin`,
  `Papers.«arxiv-2403.18141».car_prod_mul_eq_prod_mul_reverse`,
  `Papers.«arxiv-2403.18141».occProjFin_eq_prod_mul_reverse`: single-site and multi-site
  occupation projectors on `WedgeHilbert`, basis action, commutativity, idempotence, pairing
  symmetry, and CAR normal-ordering rearrangement.
* `Papers.«arxiv-2403.18141».dressedPsiCLM`, `Papers.«arxiv-2403.18141».dressedPsiStarCLM`,
  `Papers.«arxiv-2403.18141».dressedPsiCLM_mul_add`,
  `Papers.«arxiv-2403.18141».dressedPsiStarCLM_mul_add`,
  `Papers.«arxiv-2403.18141».dressedPsiCLM_mul_dressedPsiStarCLM_add`,
  `Papers.«arxiv-2403.18141».dressedOccList`, `Papers.«arxiv-2403.18141».dressedOccFin`:
  operator-norm convergent dressed fermionic operators, dressed CAR via Laurent convolution of
  $J(z; t, t') J(z; -t, -t') = 1$, and normal-ordered dressed occupation products.
* `Papers.«arxiv-2403.18141».IsQuasiFreeKMS`, `Papers.«arxiv-2403.18141».wick_det_dressed_normal`,
  `Papers.«arxiv-2403.18141».wick_det_dressed_occ`, `Papers.«arxiv-2403.18141».vacuumExpectCLM`,
  `Papers.«arxiv-2403.18141».isQuasiFreeKMS_vacuumExpectCLM`,
  `Papers.«arxiv-2403.18141».vacuumExpect_dressedOccFin`: quasi-free KMS states, rectangular and
  principal-minor Wick determinant formulas, and vacuum expectation specialization with weight
  $\mathbf{1}_{\mathbb{Z}'_{>0}}$.

## Source correspondence

* Section 2.3 (`2D_Toda_mult._schur._main_1_.tex:264--295`): correlation kernel determinants in
  Theorems 2.1--2.2 via `wick_det_dressed_normal`, `wick_det_dressed_occ`, and
  `vacuumExpect_dressedOccFin`.
* Section 4.2--4.3 (`2D_Toda_mult._schur._main_1_.tex:441--458, 518--522`): occupation
  projections $\psi_k \psi_k^*$, CAR relations, normal ordering, and vacuum matrix elements.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology
open scoped ENNReal NNReal Matrix lp

/-! ### 1. Occupation projectors and CAR normal-ordering rearrangement -/

private lemma clm_ext_wedgeBasis {T₁ T₂ : WedgeHilbert →L[ℂ] WedgeHilbert}
    (h : ∀ S : LaurentSeries.MayaState, T₁ (wedgeBasis S) = T₂ (wedgeBasis S)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦ ((wedgeHilbertBasis.hasSum_repr u).mapL T₁).unique
    (((wedgeHilbertBasis.hasSum_repr u).mapL T₂).congr_fun fun S ↦ by simp [h S])

private lemma fockPairing_psiStarCLM_left (k : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiStarCLM k u) v = fockPairing u (psiCLM k v) := by
  rw [fockPairing_comm, ← fockPairing_psiCLM_left, fockPairing_comm]

/-- Fermionic site occupation projector $\psi_x \psi_x^*$ on `WedgeHilbert`. -/
noncomputable def occProjCLM (x : HalfInt) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  psiCLM x * psiStarCLM x

/-- Definitional expansion of `occProjCLM` as `psiCLM x * psiStarCLM x`. -/
theorem occProjCLM_def (x : HalfInt) : occProjCLM x = psiCLM x * psiStarCLM x := by rfl

/-- Action of `occProjCLM x` on a Maya-state basis vector `wedgeBasis S`. -/
@[simp, grind =]
theorem occProjCLM_wedgeBasis (x : HalfInt) (S : LaurentSeries.MayaState) :
    occProjCLM x (wedgeBasis S) = if mayaMem S x = true then wedgeBasis S else 0 := by
  rw [occProjCLM_def, ContinuousLinearMap.mul_def, psiCLM_comp_psiStarCLM_wedgeBasis]

/-- Occupation projectors at any two half-integer sites commute. -/
theorem occProjCLM_mul_comm (x y : HalfInt) :
    occProjCLM x * occProjCLM y = occProjCLM y * occProjCLM x := by
  refine clm_ext_wedgeBasis fun S ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, occProjCLM_wedgeBasis]
  by_cases hx : mayaMem S x = true <;> by_cases hy : mayaMem S y = true <;>
    simp [hx, hy]

/-- Every site occupation projector `occProjCLM x` is idempotent. -/
@[simp, grind =]
theorem occProjCLM_idem (x : HalfInt) : occProjCLM x * occProjCLM x = occProjCLM x := by
  refine clm_ext_wedgeBasis fun S ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, occProjCLM_wedgeBasis]
  by_cases hx : mayaMem S x = true <;> simp [hx]

/-- Operator-norm bound `‖occProjCLM x‖ ≤ 1`. -/
theorem norm_occProjCLM_le (x : HalfInt) : ‖occProjCLM x‖ ≤ 1 := by
  rw [occProjCLM_def]
  exact (norm_mul_le (psiCLM x) (psiStarCLM x)).trans
    ((mul_le_mul (norm_psiCLM_le x) (norm_psiStarCLM_le x)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Symmetry of `occProjCLM x` with respect to the $\mathbb{C}$-bilinear `fockPairing`. -/
theorem fockPairing_occProjCLM_left (x : HalfInt) (u v : WedgeHilbert) :
    fockPairing (occProjCLM x u) v = fockPairing u (occProjCLM x v) := by
  rw [occProjCLM_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, fockPairing_psiCLM_left, fockPairing_psiStarCLM_left]

/-- Ordered product $\prod_{x \in \mathrm{xs}} \psi_x \psi_x^*$ of occupation projectors along a
list of half-integers. -/
noncomputable def occProjList (xs : List HalfInt) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  (xs.map occProjCLM).prod

/-- Definitional expansion of `occProjList`. -/
theorem occProjList_def (xs : List HalfInt) : occProjList xs = (xs.map occProjCLM).prod := by rfl

/-- Empty list product of occupation projectors is `1`. -/
@[simp, grind =]
theorem occProjList_nil : occProjList [] = 1 := by
  rw [occProjList_def, List.map_nil, List.prod_nil]

/-- Cons rule for `occProjList`. -/
@[simp, grind =]
theorem occProjList_cons (x : HalfInt) (xs : List HalfInt) :
    occProjList (x :: xs) = occProjCLM x * occProjList xs := by
  rw [occProjList_def, occProjList_def, List.map_cons, List.prod_cons]

/-- Finite-tuple occupation projector $\prod_{i=0}^{m-1} \psi_{x_i} \psi_{x_i}^*$. -/
noncomputable def occProjFin (m : ℕ) (x : Fin m → HalfInt) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  occProjList (List.ofFn x)

/-- Definitional expansion of `occProjFin`. -/
theorem occProjFin_def (m : ℕ) (x : Fin m → HalfInt) :
    occProjFin m x = occProjList (List.ofFn x) := by rfl

/-- Action of `occProjList xs` on `wedgeBasis S` projects onto Maya states containing every site in
`xs`. -/
@[simp, grind =]
theorem occProjList_wedgeBasis (xs : List HalfInt) (S : LaurentSeries.MayaState) :
    occProjList xs (wedgeBasis S) =
      if (∀ x ∈ xs, mayaMem S x = true) then wedgeBasis S else 0 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [occProjList_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
    simp only [List.forall_mem_cons]
    by_cases htl : ∀ x ∈ tl, mayaMem S x = true
    · rw [ite_eq_left htl, occProjCLM_wedgeBasis]
      by_cases ha : mayaMem S a = true
      · rw [ite_eq_left ha, ite_eq_left ⟨ha, htl⟩]
      · rw [ite_eq_right ha, ite_eq_right fun h ↦ ha h.1]
    · rw [ite_eq_right htl, map_zero, ite_eq_right fun h ↦ htl h.2]

/-- Action of `occProjFin m x` on `wedgeBasis S` projects onto Maya states containing all `x i`. -/
@[simp, grind =]
theorem occProjFin_wedgeBasis (m : ℕ) (x : Fin m → HalfInt) (S : LaurentSeries.MayaState) :
    occProjFin m x (wedgeBasis S) =
      if (∀ i, mayaMem S (x i) = true) then wedgeBasis S else 0 := by
  rw [occProjFin_def, occProjList_wedgeBasis]
  simp only [List.forall_mem_ofFn_iff]

private lemma mul_list_prod_of_anticomm {R : Type*} [Ring R] (x : R) (ys : List R)
    (h : ∀ y ∈ ys, x * y + y * x = 0) :
    x * ys.prod = (-1 : R) ^ ys.length * (ys.prod * x) := by
  induction ys with
  | nil => simp
  | cons y tl ih =>
    have hy : x * y = -(y * x) := eq_neg_of_add_eq_zero_left (h y List.mem_cons_self)
    have htl : x * tl.prod = (-1 : R) ^ tl.length * (tl.prod * x) :=
      ih fun z hz ↦ h z (List.mem_cons_of_mem y hz)
    have hcomm : y * (-1 : R) ^ tl.length = (-1 : R) ^ tl.length * y :=
      ((Commute.neg_one_left y).pow_left tl.length).symm
    calc x * (y :: tl).prod
        = (x * y) * tl.prod := by rw [List.prod_cons, mul_assoc]
      _ = -(y * (x * tl.prod)) := by rw [hy, neg_mul, mul_assoc]
      _ = -(y * ((-1 : R) ^ tl.length * (tl.prod * x))) := by rw [htl]
      _ = -((y * (-1 : R) ^ tl.length) * (tl.prod * x)) := by rw [mul_assoc]
      _ = -((-1 : R) ^ tl.length * (y * (tl.prod * x))) := by rw [hcomm, mul_assoc]
      _ = (-1 : R) ^ (tl.length + 1) * ((y :: tl).prod * x) := by
          rw [pow_succ', neg_one_mul, neg_mul, List.prod_cons, mul_assoc]

/-- Normal-ordering rearrangement for anticommuting operator pairs: if `B` anticommutes with itself
and `A x` anticommutes with `B y` for `x ≠ y`, then for any duplicate-free list `xs`,
$\prod_{x \in \mathrm{xs}} A_x B_x = (\prod_{x \in \mathrm{xs}} A_x)
(\prod_{x \in \mathrm{xs}^{\mathrm{rev}}} B_x)$. -/
theorem car_prod_mul_eq_prod_mul_reverse {α R : Type*} [Ring R] (A B : α → R)
    (hBB : ∀ x y, B x * B y + B y * B x = 0)
    (hAB : ∀ x y, x ≠ y → A x * B y + B y * A x = 0)
    {xs : List α} (hxs : xs.Nodup) :
    (xs.map fun x ↦ A x * B x).prod = (xs.map A).prod * (xs.reverse.map B).prod := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hxs
    let P : R := (tl.map A).prod
    let Q : R := (tl.reverse.map B).prod
    have hBP : B a * P = (-1 : R) ^ tl.length * (P * B a) := by
      have hp := mul_list_prod_of_anticomm (B a) (tl.map A) fun u hu ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
        have hne : y ≠ a := fun hya ↦ ha (hya ▸ hy)
        rw [add_comm]
        exact hAB y a hne
      simpa [P] using hp
    have hBQ : B a * Q = (-1 : R) ^ tl.length * (Q * B a) := by
      have hq := mul_list_prod_of_anticomm (B a) (tl.reverse.map B) fun v hv ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
        exact hBB a y
      simpa [Q] using hq
    have hcomm : P * (-1 : R) ^ tl.length = (-1 : R) ^ tl.length * P :=
      ((Commute.neg_one_left P).pow_left tl.length).symm
    have hsq : (-1 : R) ^ tl.length * (-1 : R) ^ tl.length = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hrev : ((a :: tl).reverse.map B).prod = Q * B a := by
      rw [List.reverse_cons, List.map_append, List.prod_append]
      simp [Q]
    rw [List.map_cons, List.prod_cons, ih htl, List.map_cons, List.prod_cons, hrev]
    change (A a * B a) * (P * Q) = (A a * P) * (Q * B a)
    calc (A a * B a) * (P * Q)
        = A a * ((B a * P) * Q) := by simp only [mul_assoc]
      _ = A a * ((-1 : R) ^ tl.length * (P * (B a * Q))) := by
          rw [hBP]; simp only [mul_assoc]
      _ = A a * ((-1 : R) ^ tl.length * ((P * (-1 : R) ^ tl.length) * (Q * B a))) := by
          rw [hBQ]; simp only [mul_assoc]
      _ = A a * (((-1 : R) ^ tl.length * (-1 : R) ^ tl.length) * (P * (Q * B a))) := by
          rw [hcomm]; simp only [mul_assoc]
      _ = (A a * P) * (Q * B a) := by rw [hsq, one_mul, mul_assoc]

/-- Normal-ordered factorization of `occProjFin m x` when `x` is injective. -/
theorem occProjFin_eq_prod_mul_reverse {m : ℕ} {x : Fin m → HalfInt}
    (hx : Function.Injective x) :
    occProjFin m x =
      (List.ofFn fun i ↦ psiCLM (x i)).prod *
        (List.ofFn fun i ↦ psiStarCLM (x i)).reverse.prod := by
  rw [occProjFin_def, occProjList_def]
  have hcar := car_prod_mul_eq_prod_mul_reverse psiCLM psiStarCLM
    (fun a b ↦ psiStarCLM_comp_psiStarCLM_add a b)
    (fun a b hab ↦ by
      have h := psiCLM_comp_psiStarCLM_add a b
      rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hab heq)] at h
      exact h)
    (List.nodup_ofFn.mpr hx)
  simp only [List.map_ofFn, List.map_reverse] at hcar ⊢
  exact hcar

/-! ### 2. Dressed fermionic operators $\Psi_x(t, t'), \Psi_y^*(t, t')$ and dressed CAR -/

private lemma halfInt_addToInt_apply (x y : HalfInt) : x.addToInt y = x.toInt + y.toInt + 1 := by
  have h := HalfInt.addToInt_neg_left (-x) y
  rw [HalfInt.neg_neg, HalfInt.neg_toInt] at h
  linarith

private lemma summable_norm_jCoeff {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun m : ℤ ↦ ‖jCoeff m t t'‖) := by
  obtain ⟨ρ, hρ1, hρmin⟩ := exists_between
    (lt_min (hasAnalyticRadius_def t R₁ ▸ ht).1 (hasAnalyticRadius_def t' R₂ ▸ ht').1)
  obtain ⟨C, _, hbd⟩ := norm_jCoeff_le ht ht' hρ1
    (lt_of_lt_of_le hρmin (min_le_left _ _)) (lt_of_lt_of_le hρmin (min_le_right _ _))
  have hr1 : 1 < Real.sqrt ρ := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hρ1)
  set q : ℝ := (Real.sqrt ρ)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hr1
  have hgeom : Summable (fun n : ℕ ↦ C * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hterm (m : ℤ) : ‖jCoeff m t t'‖ ≤ C * q ^ m.natAbs := by
    rw [show q ^ m.natAbs = (Real.sqrt ρ) ^ (-|m|) by
      rw [← Int.natCast_natAbs m, zpow_neg, zpow_natCast, inv_pow]]
    exact hbd m
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by simpa using hterm (n : ℤ),
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by simpa using hterm (-(n : ℤ))⟩

private lemma summable_norm_jCoeff_addToInt {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x : HalfInt) :
    Summable (fun k : HalfInt ↦ ‖jCoeff (x.addToInt k) t t'‖) := by
  refine (summable_norm_jCoeff ht ht').comp_injective fun k₁ k₂ h ↦ ?_
  change x.addToInt k₁ = x.addToInt k₂ at h
  rw [halfInt_addToInt_apply, halfInt_addToInt_apply] at h
  exact HalfInt.ext (by omega)

private lemma summable_norm_jCoeff_neg_addToInt {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (y : HalfInt) :
    Summable (fun l : HalfInt ↦ ‖jCoeff (-y.addToInt l) (-t) (-t')‖) := by
  refine (summable_norm_jCoeff (hasAnalyticRadius_neg ht)
    (hasAnalyticRadius_neg ht')).comp_injective fun l₁ l₂ h ↦ ?_
  have h' : y.addToInt l₁ = y.addToInt l₂ := neg_inj.mp h
  rw [halfInt_addToInt_apply, halfInt_addToInt_apply] at h'
  exact HalfInt.ext (by omega)

/-- Summability in operator norm of the series defining `dressedPsiCLM t t' x`. -/
theorem summable_dressedPsiTerm {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x : HalfInt) :
    Summable (fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' • psiCLM (-k)) := by
  refine .of_norm ((summable_norm_jCoeff_addToInt ht ht' x).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_psiCLM_le (-k))

/-- Summability in operator norm of the series defining `dressedPsiStarCLM t t' y`. -/
theorem summable_dressedPsiStarTerm {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (y : HalfInt) :
    Summable (fun l : HalfInt ↦ jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l)) := by
  refine .of_norm ((summable_norm_jCoeff_neg_addToInt ht ht' y).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun l ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_psiStarCLM_le (-l))

/-- Dressed fermionic creation operator
$\Psi_x(t, t') = \sum_{k \in \mathbb{Z}'} J_{x+k}(t, t') \psi_{-k}$ on `WedgeHilbert`. -/
noncomputable def dressedPsiCLM (t t' : ParamSeq) (x : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' k : HalfInt, jCoeff (x.addToInt k) t t' • psiCLM (-k)

/-- Definitional expansion of `dressedPsiCLM`. -/
theorem dressedPsiCLM_def (t t' : ParamSeq) (x : HalfInt) :
    dressedPsiCLM t t' x = ∑' k : HalfInt, jCoeff (x.addToInt k) t t' • psiCLM (-k) := by rfl

/-- Dressed fermionic annihilation operator
$\Psi_y^*(t, t') = \sum_{l \in \mathbb{Z}'} J_{-y-l}(-t, -t') \psi_{-l}^*$ on `WedgeHilbert`. -/
noncomputable def dressedPsiStarCLM (t t' : ParamSeq) (y : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' l : HalfInt, jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l)

/-- Definitional expansion of `dressedPsiStarCLM`. -/
theorem dressedPsiStarCLM_def (t t' : ParamSeq) (y : HalfInt) :
    dressedPsiStarCLM t t' y =
      ∑' l : HalfInt, jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l) := by rfl

/-- Unconditional operator-norm `HasSum` expansion of `dressedPsiCLM t t' x`. -/
theorem hasSum_dressedPsiCLM {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x : HalfInt) :
    HasSum (fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' • psiCLM (-k))
      (dressedPsiCLM t t' x) := by
  rw [dressedPsiCLM_def]
  exact (summable_dressedPsiTerm ht ht' x).hasSum

/-- Unconditional operator-norm `HasSum` expansion of `dressedPsiStarCLM t t' y`. -/
theorem hasSum_dressedPsiStarCLM {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (y : HalfInt) :
    HasSum (fun l : HalfInt ↦ jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l))
      (dressedPsiStarCLM t t' y) := by
  rw [dressedPsiStarCLM_def]
  exact (summable_dressedPsiStarTerm ht ht' y).hasSum

private noncomputable def fockPairingLeftCLM (v : WedgeHilbert) : WedgeHilbert →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ fockPairing u v
      map_add' := fun u₁ u₂ ↦ by
        rw [fockPairing_def, fockPairing_def, fockPairing_def, ← Summable.tsum_add
          (summable_norm_mul_of_wedgeHilbert u₁ v).of_norm
          (summable_norm_mul_of_wedgeHilbert u₂ v).of_norm]
        exact tsum_congr fun S ↦ by simp [add_mul]
      map_smul' := fun c u ↦ by
        rw [fockPairing_def, fockPairing_def, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun S ↦ by simp [mul_assoc] }
    ‖v‖ fun u ↦ by rw [mul_comm]; exact norm_fockPairing_le u v

private lemma fockPairingLeftCLM_apply (v u : WedgeHilbert) :
    fockPairingLeftCLM v u = fockPairing u v := rfl

/-- Transpose identity for `dressedPsiCLM` with respect to `fockPairing`. -/
theorem fockPairing_dressedPsiCLM_left {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (x : HalfInt) (u v : WedgeHilbert) :
    fockPairing (dressedPsiCLM t t' x u) v =
      fockPairing u (∑' k : HalfInt, jCoeff (x.addToInt k) t t' • psiStarCLM (-k) v) := by
  have h1 : HasSum (fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' * fockPairing (psiCLM (-k) u) v)
      (fockPairing (dressedPsiCLM t t' x u) v) := by
    simpa [fockPairingLeftCLM_apply, smul_eq_mul] using
      ((hasSum_dressedPsiCLM ht ht' x).mapL (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
        (fockPairingLeftCLM v)
  have hsum_star : Summable (fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' • psiStarCLM (-k) v) := by
    refine .of_norm (((summable_norm_jCoeff_addToInt ht ht' x).mul_right ‖v‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((psiStarCLM (-k)).le_opNorm v |>.trans
        (mul_le_of_le_one_left (norm_nonneg v) (norm_psiStarCLM_le (-k))))
      (norm_nonneg _)
  have h2 : HasSum
      (fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' * fockPairing u (psiStarCLM (-k) v))
      (fockPairing u (∑' k : HalfInt, jCoeff (x.addToInt k) t t' • psiStarCLM (-k) v)) := by
    rw [fockPairing_comm u]
    simpa [fockPairingLeftCLM_apply, fockPairing_comm, smul_eq_mul] using
      hsum_star.hasSum.mapL (fockPairingLeftCLM u)
  exact h1.unique (h2.congr_fun fun k ↦ by rw [fockPairing_psiCLM_left])

private noncomputable def anticommLeftCLM (A : WedgeHilbert →L[ℂ] WedgeHilbert) :
    (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] (WedgeHilbert →L[ℂ] WedgeHilbert) :=
  ContinuousLinearMap.mul ℂ (WedgeHilbert →L[ℂ] WedgeHilbert) A +
    (ContinuousLinearMap.mul ℂ (WedgeHilbert →L[ℂ] WedgeHilbert)).flip A

private lemma anticommLeftCLM_apply (A B : WedgeHilbert →L[ℂ] WedgeHilbert) :
    anticommLeftCLM A B = A * B + B * A := by
  simp [anticommLeftCLM]

private lemma psiCLM_mul_dressedPsiCLM_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (k y : HalfInt) :
    psiCLM (-k) * dressedPsiCLM t t' y + dressedPsiCLM t t' y * psiCLM (-k) = 0 := by
  have h := (hasSum_dressedPsiCLM ht ht' y).mapL (anticommLeftCLM (psiCLM (-k)))
  rw [anticommLeftCLM_apply] at h
  have h0 : (fun l : HalfInt ↦
      anticommLeftCLM (psiCLM (-k)) (jCoeff (y.addToInt l) t t' • psiCLM (-l))) = 0 :=
    funext fun l ↦ by
      rw [Pi.zero_apply, map_smul, anticommLeftCLM_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, psiCLM_comp_psiCLM_add, smul_zero]
  rw [h0] at h
  exact (hasSum_zero.unique h).symm

private lemma psiStarCLM_mul_dressedPsiStarCLM_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (k y : HalfInt) :
    psiStarCLM (-k) * dressedPsiStarCLM t t' y +
      dressedPsiStarCLM t t' y * psiStarCLM (-k) = 0 := by
  have h := (hasSum_dressedPsiStarCLM ht ht' y).mapL (anticommLeftCLM (psiStarCLM (-k)))
  rw [anticommLeftCLM_apply] at h
  have h0 : (fun l : HalfInt ↦
      anticommLeftCLM (psiStarCLM (-k))
        (jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l))) = 0 :=
    funext fun l ↦ by
      rw [Pi.zero_apply, map_smul, anticommLeftCLM_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, psiStarCLM_comp_psiStarCLM_add, smul_zero]
  rw [h0] at h
  exact (hasSum_zero.unique h).symm

private lemma psiCLM_mul_dressedPsiStarCLM_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (k y : HalfInt) :
    psiCLM (-k) * dressedPsiStarCLM t t' y + dressedPsiStarCLM t t' y * psiCLM (-k) =
      jCoeff (-y.addToInt k) (-t) (-t') • (1 : WedgeHilbert →L[ℂ] WedgeHilbert) := by
  have h := (hasSum_dressedPsiStarCLM ht ht' y).mapL (anticommLeftCLM (psiCLM (-k)))
  rw [anticommLeftCLM_apply] at h
  have heq : (fun l : HalfInt ↦
      anticommLeftCLM (psiCLM (-k))
        (jCoeff (-y.addToInt l) (-t) (-t') • psiStarCLM (-l))) =
      fun l : HalfInt ↦ if l = k then
        jCoeff (-y.addToInt k) (-t) (-t') • (1 : WedgeHilbert →L[ℂ] WedgeHilbert) else 0 :=
    funext fun l ↦ by
      rw [map_smul, anticommLeftCLM_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        psiCLM_comp_psiStarCLM_add]
      have hneg : (-k = -l) ↔ l = k :=
        ⟨fun hkl ↦ by simpa using congrArg Neg.neg hkl.symm, fun hlk ↦ by rw [hlk]⟩
      by_cases hlk : l = k
      · subst hlk; simp
      · rw [ite_eq_right (hneg.not.mpr hlk), ite_eq_right hlk, smul_zero]
  rw [heq] at h
  exact ((hasSum_ite_eq k _).unique h).symm

/-- Dressed CAR: $\Psi_x(t, t') \Psi_y(t, t') + \Psi_y(t, t') \Psi_x(t, t') = 0$. -/
theorem dressedPsiCLM_mul_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x y : HalfInt) :
    dressedPsiCLM t t' x * dressedPsiCLM t t' y +
      dressedPsiCLM t t' y * dressedPsiCLM t t' x = 0 := by
  have h := (hasSum_dressedPsiCLM ht ht' x).mapL (anticommLeftCLM (dressedPsiCLM t t' y))
  rw [anticommLeftCLM_apply, add_comm] at h
  have h0 : (fun k : HalfInt ↦
      anticommLeftCLM (dressedPsiCLM t t' y) (jCoeff (x.addToInt k) t t' • psiCLM (-k))) = 0 :=
    funext fun k ↦ by
      rw [Pi.zero_apply, map_smul, anticommLeftCLM_apply, add_comm,
        psiCLM_mul_dressedPsiCLM_add ht ht' k y, smul_zero]
  rw [h0] at h
  exact (hasSum_zero.unique h).symm

/-- Dressed CAR: $\Psi_x^*(t, t') \Psi_y^*(t, t') + \Psi_y^*(t, t') \Psi_x^*(t, t') = 0$. -/
theorem dressedPsiStarCLM_mul_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x y : HalfInt) :
    dressedPsiStarCLM t t' x * dressedPsiStarCLM t t' y +
      dressedPsiStarCLM t t' y * dressedPsiStarCLM t t' x = 0 := by
  have h := (hasSum_dressedPsiStarCLM ht ht' x).mapL (anticommLeftCLM (dressedPsiStarCLM t t' y))
  rw [anticommLeftCLM_apply, add_comm] at h
  have h0 : (fun l : HalfInt ↦
      anticommLeftCLM (dressedPsiStarCLM t t' y)
        (jCoeff (-x.addToInt l) (-t) (-t') • psiStarCLM (-l))) = 0 :=
    funext fun l ↦ by
      rw [Pi.zero_apply, map_smul, anticommLeftCLM_apply, add_comm,
        psiStarCLM_mul_dressedPsiStarCLM_add ht ht' l y, smul_zero]
  rw [h0] at h
  exact (hasSum_zero.unique h).symm

private def intAddFiberEquiv (m : ℤ) : ℤ ≃ {p : ℤ × ℤ // p.1 + p.2 = m} where
  toFun n := ⟨(n, m - n), add_sub_cancel n m⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    have hab' : a + b = m := hab
    exact Subtype.ext (Prod.ext rfl (show m - a = b by omega))

private lemma hasSum_jCoeff_convolution {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (m : ℤ) :
    HasSum (fun n : ℤ ↦ jCoeff n t t' * jCoeff (m - n) (-t) (-t'))
      (if m = 0 then (1 : ℂ) else 0) := by
  have hR₁ : 1 < R₁ := (hasAnalyticRadius_def t R₁ ▸ ht).1
  have hR₂ : 1 < R₂ := (hasAnalyticRadius_def t' R₂ ▸ ht').1
  have hs_norm1 := summable_norm_jCoeff ht ht'
  have hs_norm2 := summable_norm_jCoeff (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')
  have hs_prod_norm :
      Summable (fun p : ℤ × ℤ ↦ ‖jCoeff p.1 t t'‖ * ‖jCoeff p.2 (-t) (-t')‖) :=
    summable_mul_of_summable_norm (f := fun n ↦ ‖jCoeff n t t'‖)
      (g := fun l ↦ ‖jCoeff l (-t) (-t')‖)
      (by simpa only [Real.norm_eq_abs, abs_norm] using hs_norm1)
      (by simpa only [Real.norm_eq_abs, abs_norm] using hs_norm2)
  let a : ℤ → ℂ := fun r ↦ ∑' n : ℤ, jCoeff n t t' * jCoeff (r - n) (-t) (-t')
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 + p.2
  have hfib_norm (r : ℤ) :
      Summable (fun n : ℤ ↦ ‖jCoeff n t t' * jCoeff (r - n) (-t) (-t')‖) := by
    have hsub : Summable (fun p : {p : ℤ × ℤ // φ p = r} ↦
        ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖) :=
      hs_prod_norm.comp_injective Subtype.val_injective
    exact ((intAddFiberEquiv r).summable_iff.mpr hsub).congr fun n ↦ by
      dsimp only [Function.comp_apply, intAddFiberEquiv]
      exact (norm_mul _ _).symm
  have ha_norm : Summable (fun r : ℤ ↦ ‖a r‖ * (1 : ℝ) ^ r) := by
    have hsigma_norm : Summable (fun q : (r : ℤ) × {p : ℤ × ℤ // φ p = r} ↦
        ‖jCoeff q.2.1.1 t t'‖ * ‖jCoeff q.2.1.2 (-t) (-t')‖) :=
      (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hs_prod_norm
    have hmaj : Summable (fun r : ℤ ↦
        ∑' p : {p : ℤ × ℤ // φ p = r}, ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖) :=
      hsigma_norm.sigma' fun r ↦ hs_prod_norm.comp_injective Subtype.val_injective
    refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    rw [one_zpow, mul_one]
    calc ‖a r‖
        ≤ ∑' n : ℤ, ‖jCoeff n t t' * jCoeff (r - n) (-t) (-t')‖ :=
          norm_tsum_le_tsum_norm (hfib_norm r)
      _ = ∑' p : {p : ℤ × ℤ // φ p = r}, ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖ := by
          rw [← (intAddFiberEquiv r).tsum_eq]
          exact tsum_congr fun n ↦ by
            dsimp only [intAddFiberEquiv]
            exact norm_mul _ _
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      HasSum (fun r : ℤ ↦ (z - 0) ^ r • a r) 1 := by
    intro z hz
    have hznorm : ‖z‖ = 1 := by simpa using hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hz1 : ‖z‖ < R₁ := by linarith
    have hz2 : R₂⁻¹ < ‖z‖ := by rw [hznorm]; exact inv_lt_one_of_one_lt₀ hR₂
    have hj1 := hasSum_jCoeff ht ht' hz1 hz2
    have hj2 := hasSum_jCoeff_neg_neg_inv ht ht' hz1 hz2
    have hj_ne : jFn z t t' ≠ 0 := by
      rw [jFn_eq_mul_neg]
      exact mul_ne_zero (gammaFn_ne_zero z t) (gammaFn_ne_zero z⁻¹ (-t'))
    have hnorm_z1 : Summable (fun n : ℤ ↦ ‖jCoeff n t t' * z ^ n‖) := by
      simpa [norm_mul, norm_zpow, hznorm] using hs_norm1
    have hnorm_z2 : Summable (fun l : ℤ ↦ ‖jCoeff l (-t) (-t') * z ^ l‖) := by
      simpa [norm_mul, norm_zpow, hznorm] using hs_norm2
    have hprod_z : HasSum (fun p : ℤ × ℤ ↦
        (jCoeff p.1 t t' * z ^ p.1) * (jCoeff p.2 (-t) (-t') * z ^ p.2)) 1 := by
      have hmul := tsum_mul_tsum_of_summable_norm hnorm_z1 hnorm_z2
      rw [hj1.tsum_eq, hj2.tsum_eq, mul_inv_cancel₀ hj_ne] at hmul
      rw [hmul]
      exact (summable_mul_of_summable_norm hnorm_z1 hnorm_z2).hasSum
    have hsigma_z : HasSum (fun q : (r : ℤ) × {p : ℤ × ℤ // φ p = r} ↦
        (jCoeff q.2.1.1 t t' * z ^ q.2.1.1) * (jCoeff q.2.1.2 (-t) (-t') * z ^ q.2.1.2)) 1 :=
      (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hprod_z
    refine hsigma_z.sigma fun r ↦ ?_
    rw [← (intAddFiberEquiv r).hasSum_iff]
    have hterm_eq :
        ((fun p : {p : ℤ × ℤ // φ p = r} ↦
          (jCoeff p.1.1 t t' * z ^ p.1.1) * (jCoeff p.1.2 (-t) (-t') * z ^ p.1.2)) ∘
          intAddFiberEquiv r) =
        fun n : ℤ ↦ (z - 0) ^ r • (jCoeff n t t' * jCoeff (r - n) (-t) (-t')) := by
      ext n
      change (jCoeff n t t' * z ^ n) * (jCoeff (r - n) (-t) (-t') * z ^ (r - n)) =
        (z - 0) ^ r • (jCoeff n t t' * jCoeff (r - n) (-t) (-t'))
      rw [sub_zero, smul_eq_mul, mul_mul_mul_comm, ← zpow_add₀ hzne, add_sub_cancel, mul_comm]
    rw [hterm_eq]
    exact (hfib_norm r).of_norm.hasSum.const_smul ((z - 0) ^ r)
  have hcoeff := TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere (f := fun _ : ℂ ↦ (1 : ℂ))
    zero_lt_one hsphere ha_norm m
  have hconst : TauCeti.circleLaurentCoeff (fun _ : ℂ ↦ (1 : ℂ)) 0 1 m =
      if m = 0 then (1 : ℂ) else 0 := by
    simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) (0 : ℂ) zero_lt_one 0 m
  have ha_eq : a m = if m = 0 then (1 : ℂ) else 0 := hcoeff.symm.trans hconst
  rw [← ha_eq]
  exact (hfib_norm m).of_norm.hasSum

private def addToIntEquiv (x : HalfInt) : HalfInt ≃ ℤ where
  toFun k := x.addToInt k
  invFun n := (-x).addInt n
  left_inv k := by
    ext
    dsimp only
    rw [HalfInt.addInt_toInt, HalfInt.neg_toInt, halfInt_addToInt_apply]
    omega
  right_inv n := by
    dsimp only
    rw [halfInt_addToInt_apply, HalfInt.addInt_toInt, HalfInt.neg_toInt]
    omega

/-- Dressed CAR:
$\Psi_x(t, t') \Psi_y^*(t, t') + \Psi_y^*(t, t') \Psi_x(t, t') = \delta_{x, y} \cdot 1$. -/
theorem dressedPsiCLM_mul_dressedPsiStarCLM_add {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x y : HalfInt) :
    dressedPsiCLM t t' x * dressedPsiStarCLM t t' y +
      dressedPsiStarCLM t t' y * dressedPsiCLM t t' x = if x = y then 1 else 0 := by
  have h := (hasSum_dressedPsiCLM ht ht' x).mapL (anticommLeftCLM (dressedPsiStarCLM t t' y))
  rw [anticommLeftCLM_apply, add_comm] at h
  have hterm : (fun k : HalfInt ↦
      anticommLeftCLM (dressedPsiStarCLM t t' y) (jCoeff (x.addToInt k) t t' • psiCLM (-k))) =
      fun k : HalfInt ↦
        (jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t')) •
          (1 : WedgeHilbert →L[ℂ] WedgeHilbert) :=
    funext fun k ↦ by
      rw [map_smul, anticommLeftCLM_apply, add_comm, psiCLM_mul_dressedPsiStarCLM_add ht ht' k y,
        smul_smul]
  rw [hterm] at h
  let m : ℤ := x.toInt - y.toInt
  have hscalar : HasSum (fun k : HalfInt ↦
      jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t'))
      (if x = y then (1 : ℂ) else 0) := by
    rw [← (addToIntEquiv x).symm.hasSum_iff]
    have hcomp :
        ((fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t')) ∘
          (addToIntEquiv x).symm) =
        fun n : ℤ ↦ jCoeff n t t' * jCoeff (m - n) (-t) (-t') := by
      ext n
      dsimp only [Function.comp_apply]
      have h1 : x.addToInt ((addToIntEquiv x).symm n) = n := (addToIntEquiv x).apply_symm_apply n
      have h2 : -y.addToInt ((addToIntEquiv x).symm n) = m - n := by
        change -(y.addToInt ((-x).addInt n)) = x.toInt - y.toInt - n
        rw [halfInt_addToInt_apply, HalfInt.addInt_toInt, HalfInt.neg_toInt]
        omega
      rw [h1, h2]
    have hm0 : (m = 0) ↔ (x = y) := by
      dsimp only [m]
      exact ⟨fun h0 ↦ HalfInt.ext (by omega), fun hxy ↦ by rw [hxy, sub_self]⟩
    rw [hcomp, ← ite_congr (propext hm0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact hasSum_jCoeff_convolution ht ht' m
  have h1 := hscalar.smul_const (1 : WedgeHilbert →L[ℂ] WedgeHilbert)
  have hite : (if x = y then (1 : ℂ) else 0) • (1 : WedgeHilbert →L[ℂ] WedgeHilbert) =
      if x = y then 1 else 0 := by
    split_ifs <;> simp
  rw [hite] at h1
  exact (h1.unique h).symm

/-- Ordered product $\prod_{x \in \mathrm{xs}} \Psi_x(t, t') \Psi_x^*(t, t')$ of dressed
occupation operators along a list of half-integers. -/
noncomputable def dressedOccList (t t' : ParamSeq) (xs : List HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  (xs.map fun x ↦ dressedPsiCLM t t' x * dressedPsiStarCLM t t' x).prod

/-- Definitional expansion of `dressedOccList`. -/
theorem dressedOccList_def (t t' : ParamSeq) (xs : List HalfInt) :
    dressedOccList t t' xs =
      (xs.map fun x ↦ dressedPsiCLM t t' x * dressedPsiStarCLM t t' x).prod := by rfl

/-- Finite-tuple dressed occupation product
$\prod_{i=0}^{m-1} \Psi_{x_i}(t, t') \Psi_{x_i}^*(t, t')$. -/
noncomputable def dressedOccFin (t t' : ParamSeq) (m : ℕ) (x : Fin m → HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  dressedOccList t t' (List.ofFn x)

/-- Definitional expansion of `dressedOccFin`. -/
theorem dressedOccFin_def (t t' : ParamSeq) (m : ℕ) (x : Fin m → HalfInt) :
    dressedOccFin t t' m x = dressedOccList t t' (List.ofFn x) := by rfl

/-- Normal-ordered factorization of `dressedOccFin t t' m x` when `x` is injective. -/
theorem dressedOccFin_eq_prod_mul_reverse {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    dressedOccFin t t' m x =
      (List.ofFn fun i ↦ dressedPsiCLM t t' (x i)).prod *
        (List.ofFn fun i ↦ dressedPsiStarCLM t t' (x i)).reverse.prod := by
  rw [dressedOccFin_def, dressedOccList_def]
  have hcar := car_prod_mul_eq_prod_mul_reverse (dressedPsiCLM t t') (dressedPsiStarCLM t t')
    (dressedPsiStarCLM_mul_add ht ht')
    (fun a b hab ↦ by
      have h := dressedPsiCLM_mul_dressedPsiStarCLM_add ht ht' a b
      rwa [ite_eq_right hab] at h)
    (List.nodup_ofFn.mpr hx)
  simpa only [List.map_ofFn, List.map_reverse, Function.comp_def] using hcar

/-! ### 3. Quasi-free KMS Wick determinant theorem and vacuum expectation -/

/-- A continuous linear functional $\omega$ on bounded operators of `WedgeHilbert` is a quasi-free
KMS state with bounded one-body occupation weight $\sigma : \mathbb{Z}' \to \mathbb{C}$ if
$\omega(1) = 1$, $\sigma$ is uniformly bounded, and
$\omega(\psi_{-k} Y) = \sigma(k) \omega(\psi_{-k} Y + Y \psi_{-k})$ for all $k, Y$. -/
def IsQuasiFreeKMS (ω : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ) (σ : HalfInt → ℂ) : Prop :=
  ω 1 = 1 ∧ (∃ C : ℝ, ∀ k : HalfInt, ‖σ k‖ ≤ C) ∧
    ∀ (k : HalfInt) (Y : WedgeHilbert →L[ℂ] WedgeHilbert),
      ω (psiCLM (-k) * Y) = σ k * ω (psiCLM (-k) * Y + Y * psiCLM (-k))

/-- Definitional equality for `IsQuasiFreeKMS`. -/
theorem isQuasiFreeKMS_def (ω : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ)
    (σ : HalfInt → ℂ) :
    IsQuasiFreeKMS ω σ =
      (ω 1 = 1 ∧ (∃ C : ℝ, ∀ k : HalfInt, ‖σ k‖ ≤ C) ∧
        ∀ (k : HalfInt) (Y : WedgeHilbert →L[ℂ] WedgeHilbert),
          ω (psiCLM (-k) * Y) = σ k * ω (psiCLM (-k) * Y + Y * psiCLM (-k))) := by rfl

/-- Characterization of `IsQuasiFreeKMS` by normalization, boundedness of `σ`, and the KMS
anticommutator identity. -/
@[grind =]
theorem isQuasiFreeKMS_iff (ω : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ)
    (σ : HalfInt → ℂ) :
    IsQuasiFreeKMS ω σ ↔
      ω 1 = 1 ∧ (∃ C : ℝ, ∀ k : HalfInt, ‖σ k‖ ≤ C) ∧
        ∀ (k : HalfInt) (Y : WedgeHilbert →L[ℂ] WedgeHilbert),
          ω (psiCLM (-k) * Y) = σ k * ω (psiCLM (-k) * Y + Y * psiCLM (-k)) := by
  rw [isQuasiFreeKMS_def]

private lemma neg_one_pow_succ_smul {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) (v : E) :
    ((-1 : ℂ) ^ (n + 1)) • v = -(((-1 : ℂ) ^ n) • v) := by
  rw [pow_succ', neg_one_mul, neg_smul]

private lemma reverse_prod_mul_of_anticomm (ψ : WedgeHilbert →L[ℂ] WedgeHilbert)
    (B : HalfInt → WedgeHilbert →L[ℂ] WedgeHilbert) (c : HalfInt → ℂ)
    (hc : ∀ z : HalfInt, ψ * B z + B z * ψ = c z • 1) (ys : List HalfInt) :
    (ys.reverse.map B).prod * ψ =
      (∑ j : Fin ys.length,
        ((-1 : ℂ) ^ (j : ℕ) * c (ys[j])) • ((ys.eraseIdx (j : ℕ)).reverse.map B).prod) +
      ((-1 : ℂ) ^ ys.length) • (ψ * (ys.reverse.map B).prod) := by
  induction ys with
  | nil => simp
  | cons b tl ih =>
    let Q : WedgeHilbert →L[ℂ] WedgeHilbert := (tl.reverse.map B).prod
    have hprod : ((b :: tl).reverse.map B).prod = Q * B b := by
      rw [List.reverse_cons, List.map_append, List.prod_append]
      simp [Q]
    have hb : B b * ψ = c b • 1 - ψ * B b := eq_sub_of_add_eq' (hc b)
    have hsum_succ :
        (∑ j : Fin (b :: tl).length,
          ((-1 : ℂ) ^ (j : ℕ) * c ((b :: tl)[j])) •
            (((b :: tl).eraseIdx (j : ℕ)).reverse.map B).prod) =
        c b • Q - (∑ r : Fin tl.length,
          ((-1 : ℂ) ^ (r : ℕ) * c (tl[r])) • ((tl.eraseIdx (r : ℕ)).reverse.map B).prod) * B b := by
      change (∑ j : Fin (tl.length + 1),
          ((-1 : ℂ) ^ (j : ℕ) * c ((b :: tl)[(j : ℕ)])) •
            (((b :: tl).eraseIdx (j : ℕ)).reverse.map B).prod) = _
      rw [Fin.sum_univ_succ]
      have h0 : ((-1 : ℂ) ^ ((0 : Fin (tl.length + 1)) : ℕ) *
          c ((b :: tl)[((0 : Fin (tl.length + 1)) : ℕ)])) •
          (((b :: tl).eraseIdx ((0 : Fin (tl.length + 1)) : ℕ)).reverse.map B).prod =
          c b • Q := by simp [Q]
      rw [h0, sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have her : (((b :: tl).eraseIdx (r.succ : ℕ)).reverse.map B).prod =
          ((tl.eraseIdx (r : ℕ)).reverse.map B).prod * B b := by
        change ((b :: tl.eraseIdx (r : ℕ)).reverse.map B).prod = _
        rw [List.reverse_cons, List.map_append, List.prod_append]
        simp
      have hget : (b :: tl)[(r.succ : ℕ)] = tl[r] := rfl
      rw [hget, her, Fin.val_succ, pow_succ', neg_one_mul, neg_mul, neg_smul, smul_mul_assoc]
    rw [hprod, hsum_succ]
    calc (Q * B b) * ψ
        = Q * (c b • 1 - ψ * B b) := by rw [mul_assoc, hb]
      _ = c b • Q - (Q * ψ) * B b := by rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
      _ = c b • Q -
          ((∑ r : Fin tl.length,
              ((-1 : ℂ) ^ (r : ℕ) * c (tl[r])) • ((tl.eraseIdx (r : ℕ)).reverse.map B).prod) +
            ((-1 : ℂ) ^ tl.length) • (ψ * Q)) * B b := by rw [ih]
      _ = (c b • Q -
          (∑ r : Fin tl.length,
              ((-1 : ℂ) ^ (r : ℕ) * c (tl[r])) • ((tl.eraseIdx (r : ℕ)).reverse.map B).prod) *
            B b) +
          ((-1 : ℂ) ^ (b :: tl).length) • (ψ * (Q * B b)) := by
          rw [add_mul, List.length_cons, neg_one_pow_succ_smul, smul_mul_assoc, mul_assoc]
          abel

private lemma eraseIdx_ofFn_succAbove {α : Type*} :
    ∀ {n : ℕ} (y : Fin (n + 1) → α) (j : Fin (n + 1)),
      (List.ofFn y).eraseIdx (j : ℕ) = List.ofFn (y ∘ j.succAbove)
  | 0, y, j => by
    fin_cases j
    simp
  | d + 1, y, j => by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · rw [List.ofFn_succ, Fin.val_succ, List.eraseIdx_cons_succ]
      change y 0 :: (List.ofFn (y ∘ Fin.succ)).eraseIdx (k : ℕ) = _
      rw [eraseIdx_ofFn_succAbove (y ∘ Fin.succ) k, List.ofFn_succ]
      refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i ↦ ?_))
      · simp
      · simp [Function.comp_apply, Fin.succ_succAbove_succ]

private lemma summable_kernelCoeff_term {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℂ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : ∃ C : ℝ, ∀ k : HalfInt, ‖σ k‖ ≤ C) (x y : HalfInt) :
    Summable (fun k : HalfInt ↦
      σ k * jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t')) := by
  obtain ⟨Cσ, hCσ⟩ := hσ
  obtain ⟨ρ, hρ1, hρmin⟩ := exists_between
    (lt_min (hasAnalyticRadius_def t R₁ ▸ ht).1 (hasAnalyticRadius_def t' R₂ ▸ ht').1)
  obtain ⟨Cj, hCj0, hbdj⟩ := norm_jCoeff_le (hasAnalyticRadius_neg ht)
    (hasAnalyticRadius_neg ht') hρ1
    (lt_of_lt_of_le hρmin (min_le_left _ _)) (lt_of_lt_of_le hρmin (min_le_right _ _))
  have hr1 : 1 ≤ Real.sqrt ρ := ((Real.lt_sqrt (by norm_num)).mpr (by simpa using hρ1)).le
  have hj_le (k : HalfInt) : ‖jCoeff (-y.addToInt k) (-t) (-t')‖ ≤ Cj := by
    have hpow : (Real.sqrt ρ) ^ (-|-y.addToInt k|) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hr1 (neg_nonpos.mpr (abs_nonneg _))
    exact (hbdj _).trans ((mul_le_mul_of_nonneg_left hpow hCj0).trans_eq (mul_one Cj))
  have hCσ0 : 0 ≤ max Cσ 0 := le_max_right Cσ 0
  refine .of_norm (((summable_norm_jCoeff_addToInt ht ht' x).mul_left
    (max Cσ 0 * Cj)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [norm_mul, norm_mul]
  have hσk : ‖σ k‖ ≤ max Cσ 0 := (hCσ k).trans (le_max_left Cσ 0)
  calc ‖σ k‖ * ‖jCoeff (x.addToInt k) t t'‖ * ‖jCoeff (-y.addToInt k) (-t) (-t')‖
      = (‖σ k‖ * ‖jCoeff (-y.addToInt k) (-t) (-t')‖) * ‖jCoeff (x.addToInt k) t t'‖ := by ring
    _ ≤ (max Cσ 0 * Cj) * ‖jCoeff (x.addToInt k) t t'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hσk (hj_le k) (norm_nonneg _) hCσ0) (norm_nonneg _)

/-- **Quasi-free KMS Wick determinant theorem (normal-ordered form).** Under analytic radii for
`t, t'` and `IsQuasiFreeKMS ω σ`, the expectation of
$(\prod_{i=0}^{m-1} \Psi_{x_i}(t, t')) (\prod_{j=m-1}^0 \Psi_{y_j}^*(t, t'))$ equals
$\det(K_{t,t',\sigma}(x_i, y_j))_{i,j=0}^{m-1}$. -/
theorem wick_det_dressed_normal {t t' : ParamSeq} {R₁ R₂ : ℝ}
    {ω : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ} {σ : HalfInt → ℂ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hω : IsQuasiFreeKMS ω σ) (m : ℕ) (x y : Fin m → HalfInt) :
    ω ((List.ofFn fun i ↦ dressedPsiCLM t t' (x i)).prod *
        (List.ofFn fun j ↦ dressedPsiStarCLM t t' (y j)).reverse.prod) =
      (Matrix.of fun i j : Fin m ↦ kernelCoeff t t' σ (x i) (y j)).det := by
  obtain ⟨hω1, hσ_bdd, hkms⟩ := isQuasiFreeKMS_iff ω σ |>.mp hω
  induction m with
  | zero =>
    simpa using hω1
  | succ m ih =>
    let P : WedgeHilbert →L[ℂ] WedgeHilbert :=
      (List.ofFn fun i : Fin m ↦ dressedPsiCLM t t' (x i.succ)).prod
    let ys : List HalfInt := List.ofFn y
    let Q : WedgeHilbert →L[ℂ] WedgeHilbert :=
      (ys.reverse.map (dressedPsiStarCLM t t')).prod
    let Qrem : Fin (m + 1) → WedgeHilbert →L[ℂ] WedgeHilbert := fun j ↦
      (List.ofFn fun r : Fin m ↦ dressedPsiStarCLM t t' (y (j.succAbove r))).reverse.prod
    have hLHS_split :
        (List.ofFn fun i : Fin (m + 1) ↦ dressedPsiCLM t t' (x i)).prod *
          (List.ofFn fun j : Fin (m + 1) ↦ dressedPsiStarCLM t t' (y j)).reverse.prod =
        dressedPsiCLM t t' (x 0) * (P * Q) := by
      rw [List.ofFn_succ, List.prod_cons, mul_assoc]
      congr 2
      have hq : ys.reverse.map (dressedPsiStarCLM t t') =
          (List.ofFn fun j : Fin (m + 1) ↦ dressedPsiStarCLM t t' (y j)).reverse := by
        simp only [ys, List.map_reverse, List.map_ofFn]
        rfl
      rw [← hq]
    rw [hLHS_split]
    have hexp : HasSum
        (fun k : HalfInt ↦ jCoeff ((x 0).addToInt k) t t' * ω (psiCLM (-k) * (P * Q)))
        (ω (dressedPsiCLM t t' (x 0) * (P * Q))) := by
      simpa [smul_mul_assoc, smul_eq_mul] using
        ((hasSum_dressedPsiCLM ht ht' (x 0)).mapL
          ((ContinuousLinearMap.mul ℂ (WedgeHilbert →L[ℂ] WedgeHilbert)).flip (P * Q))).mapL ω
    have hanticomm (k : HalfInt) :
        psiCLM (-k) * (P * Q) + (P * Q) * psiCLM (-k) =
          ∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * jCoeff (-(y j).addToInt k) (-t) (-t')) • (P * Qrem j) := by
      have hψP : psiCLM (-k) * P = ((-1 : ℂ) ^ m) • (P * psiCLM (-k)) := by
        have hp := mul_list_prod_of_anticomm (psiCLM (-k))
          (List.ofFn fun i : Fin m ↦ dressedPsiCLM t t' (x i.succ)) fun u hu ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
            exact psiCLM_mul_dressedPsiCLM_add ht ht' k (x i.succ)
        rw [List.length_ofFn] at hp
        have hsmul : (-1 : WedgeHilbert →L[ℂ] WedgeHilbert) ^ m * (P * psiCLM (-k)) =
            ((-1 : ℂ) ^ m) • (P * psiCLM (-k)) := by
          have hneg1 : (-1 : WedgeHilbert →L[ℂ] WedgeHilbert) = (-1 : ℂ) • 1 := by
            rw [neg_one_smul]
          rw [hneg1, smul_pow, one_pow, smul_mul_assoc, one_mul]
        exact hp.trans hsmul
      have hQψ := reverse_prod_mul_of_anticomm (psiCLM (-k)) (dressedPsiStarCLM t t')
        (fun z ↦ jCoeff (-z.addToInt k) (-t) (-t'))
        (fun z ↦ psiCLM_mul_dressedPsiStarCLM_add ht ht' k z) ys
      have hlen : ys.length = m + 1 := List.length_ofFn
      have hsum_reidx :
          (∑ j : Fin ys.length,
            ((-1 : ℂ) ^ (j : ℕ) * jCoeff (-(ys[j]).addToInt k) (-t) (-t')) •
              ((ys.eraseIdx (j : ℕ)).reverse.map (dressedPsiStarCLM t t')).prod) =
          ∑ j : Fin (m + 1),
            ((-1 : ℂ) ^ (j : ℕ) * jCoeff (-(y j).addToInt k) (-t) (-t')) • Qrem j := by
        rw [← (finCongr hlen).symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_val : (((finCongr hlen).symm j : Fin ys.length) : ℕ) = (j : ℕ) := rfl
        have hget : ys[(finCongr hlen).symm j] = y j := by
          change (List.ofFn y)[(j : ℕ)] = y j
          exact List.getElem_ofFn (by rw [List.length_ofFn]; exact j.isLt)
        have her : ((ys.eraseIdx (j : ℕ)).reverse.map (dressedPsiStarCLM t t')).prod = Qrem j := by
          dsimp only [ys, Qrem]
          rw [eraseIdx_ofFn_succAbove y j, List.map_reverse, List.map_ofFn]
          rfl
        rw [hget, hj_val, her]
      change Q * psiCLM (-k) = _ + ((-1 : ℂ) ^ ys.length) • (psiCLM (-k) * Q) at hQψ
      rw [hsum_reidx, hlen] at hQψ
      calc psiCLM (-k) * (P * Q) + (P * Q) * psiCLM (-k)
          = (psiCLM (-k) * P) * Q + P * (Q * psiCLM (-k)) := by simp only [mul_assoc]
        _ = P * (((-1 : ℂ) ^ m) • (psiCLM (-k) * Q) + Q * psiCLM (-k)) := by
            rw [hψP, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc]
        _ = P * (∑ j : Fin (m + 1),
              ((-1 : ℂ) ^ (j : ℕ) * jCoeff (-(y j).addToInt k) (-t) (-t')) • Qrem j) := by
            rw [hQψ, neg_one_pow_succ_smul]
            congr 1
            abel
        _ = ∑ j : Fin (m + 1),
              ((-1 : ℂ) ^ (j : ℕ) * jCoeff (-(y j).addToInt k) (-t) (-t')) • (P * Qrem j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm _ P (Qrem j)
    have hterm_eq (k : HalfInt) :
        jCoeff ((x 0).addToInt k) t t' * ω (psiCLM (-k) * (P * Q)) =
          ∑ j : Fin (m + 1),
            (-1 : ℂ) ^ (j : ℕ) *
              (σ k * jCoeff ((x 0).addToInt k) t t' * jCoeff (-(y j).addToInt k) (-t) (-t')) *
              ω (P * Qrem j) := by
      rw [hkms k (P * Q), hanticomm k, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hrow_hasSum : HasSum
        (fun k : HalfInt ↦ jCoeff ((x 0).addToInt k) t t' * ω (psiCLM (-k) * (P * Q)))
        (∑ j : Fin (m + 1),
          (-1 : ℂ) ^ (j : ℕ) * kernelCoeff t t' σ (x 0) (y j) * ω (P * Qrem j)) := by
      rw [funext hterm_eq]
      refine hasSum_sum fun j _ ↦ ?_
      rw [kernelCoeff_def]
      simpa only [mul_assoc] using
        (((summable_kernelCoeff_term ht ht' hσ_bdd (x 0) (y j)).hasSum.mul_left
          ((-1 : ℂ) ^ (j : ℕ))).mul_right (ω (P * Qrem j)))
    rw [hexp.unique hrow_hasSum, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hih := ih (fun i ↦ x i.succ) (fun r ↦ y (j.succAbove r))
    dsimp only [P, Qrem]
    rw [hih]
    rfl

/-- **Quasi-free KMS Wick determinant theorem (dressed occupation form).** For distinct sites
`x : Fin m → HalfInt`, $\omega(\prod_{i=0}^{m-1} \Psi_{x_i}(t, t') \Psi_{x_i}^*(t, t')) =
\det(K_{t,t',\sigma}(x_i, x_j))_{i,j=0}^{m-1}$. -/
theorem wick_det_dressed_occ {t t' : ParamSeq} {R₁ R₂ : ℝ}
    {ω : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ} {σ : HalfInt → ℂ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hω : IsQuasiFreeKMS ω σ) {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    ω (dressedOccFin t t' m x) =
      (Matrix.of fun i j : Fin m ↦ kernelCoeff t t' σ (x i) (x j)).det := by
  rw [dressedOccFin_eq_prod_mul_reverse ht ht' hx, wick_det_dressed_normal ht ht' hω]

/-- Charge-zero vacuum expectation state
$T \mapsto \langle T v_0, v_0 \rangle = (T v_0)(v_0)$ as a continuous linear functional of norm at
most `1` on `WedgeHilbert →L[ℂ] WedgeHilbert`. -/
noncomputable def vacuumExpectCLM : (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ :=
  (fockPairingLeftCLM (vacuumVec 0)).comp
    (ContinuousLinearMap.apply ℂ WedgeHilbert (vacuumVec 0))

/-- Vacuum expectation expressed via `fockPairing` against `vacuumVec 0`. -/
@[grind =]
theorem vacuumExpectCLM_apply (T : WedgeHilbert →L[ℂ] WedgeHilbert) :
    vacuumExpectCLM T = fockPairing (T (vacuumVec 0)) (vacuumVec 0) := by rfl

/-- Vacuum expectation expressed by coordinate evaluation at `chargeVacuum 0`. -/
theorem vacuumExpectCLM_eq_eval (T : WedgeHilbert →L[ℂ] WedgeHilbert) :
    vacuumExpectCLM T = (T (vacuumVec 0)) (chargeVacuum 0) := by
  rw [vacuumExpectCLM_apply, vacuumVec_def, fockPairing_wedgeBasis_right, ← vacuumVec_def]

/-- Pointwise norm bound `‖vacuumExpectCLM T‖ ≤ ‖T‖`. -/
theorem norm_vacuumExpectCLM_apply_le (T : WedgeHilbert →L[ℂ] WedgeHilbert) :
    ‖vacuumExpectCLM T‖ ≤ ‖T‖ := by
  have hv_norm : ‖vacuumVec 0‖ = 1 := by
    rw [vacuumVec_def, ← wedgeHilbertBasis_apply]
    exact wedgeHilbertBasis.orthonormal.1 (chargeVacuum 0)
  rw [vacuumExpectCLM_apply]
  calc ‖fockPairing (T (vacuumVec 0)) (vacuumVec 0)‖
      ≤ ‖T (vacuumVec 0)‖ * ‖vacuumVec 0‖ := norm_fockPairing_le _ _
    _ ≤ (‖T‖ * ‖vacuumVec 0‖) * ‖vacuumVec 0‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ := by rw [hv_norm, mul_one, mul_one]

/-- Operator-norm bound `‖vacuumExpectCLM‖ ≤ 1`. -/
theorem norm_vacuumExpectCLM_le : ‖vacuumExpectCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    rw [one_mul]
    exact norm_vacuumExpectCLM_apply_le T

/-- The charge-zero vacuum expectation `vacuumExpectCLM` is a quasi-free KMS state with Fermi-sea
indicator weight `k ↦ (HalfInt.posIndicator k : ℂ)`. -/
theorem isQuasiFreeKMS_vacuumExpectCLM :
    IsQuasiFreeKMS vacuumExpectCLM (fun k ↦ (HalfInt.posIndicator k : ℂ)) := by
  rw [isQuasiFreeKMS_iff]
  refine ⟨?_, ⟨1, fun k ↦ ?_⟩, fun k Y ↦ ?_⟩
  · simp [vacuumExpectCLM_apply, one_apply_eq_self, vacuumVec_def]
  · have hmem := HalfInt.posIndicator_mem_Icc k
    rw [Complex.norm_real, Real.norm_of_nonneg hmem.1]
    exact hmem.2
  · by_cases hk : k.isPos
    · have hk0 : 0 ≤ k.toInt := HalfInt.isPos_iff k |>.mp hk
      have hpos : (HalfInt.posIndicator k : ℂ) = 1 := by
        rw [HalfInt.posIndicator_apply, ite_eq_left hk0, Complex.ofReal_one]
      have hmem : mayaMem (chargeVacuum 0) (-k) = true := by
        rw [mayaMem_chargeVacuum, decide_eq_true_iff, HalfInt.neg_toInt]
        omega
      have hpsi0 : psiCLM (-k) (vacuumVec 0) = 0 := by
        rw [vacuumVec_def, psiCLM_wedgeBasis, hmem]
        rfl
      have hy0 : vacuumExpectCLM (Y * psiCLM (-k)) = 0 := by
        rw [vacuumExpectCLM_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hpsi0, map_zero, fockPairing_def]
        simp
      rw [hpos, one_mul, map_add, hy0, add_zero]
    · have hk0 : ¬ 0 ≤ k.toInt := fun h0 ↦ hk ((HalfInt.isPos_iff k).mpr h0)
      have hpos : (HalfInt.posIndicator k : ℂ) = 0 := by
        rw [HalfInt.posIndicator_apply, ite_eq_right hk0, Complex.ofReal_zero]
      have hmem : mayaMem (chargeVacuum 0) (-k) = false := by
        rw [mayaMem_chargeVacuum, decide_eq_false_iff_not, HalfInt.neg_toInt]
        omega
      have hstar0 : psiStarCLM (-k) (vacuumVec 0) = 0 := by
        rw [vacuumVec_def, psiStarCLM_wedgeBasis, hmem]
        rfl
      rw [hpos, zero_mul, vacuumExpectCLM_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, fockPairing_psiCLM_left, hstar0, fockPairing_def]
      simp

/-- **Vacuum Wick determinant formula.** For distinct sites `x : Fin m → HalfInt`,
$\langle \prod_{i=0}^{m-1} \Psi_{x_i}(t, t') \Psi_{x_i}^*(t, t') v_0, v_0 \rangle =
\det(K_{t,t',\mathbf{1}_{\mathbb{Z}'_{>0}}}(x_i, x_j))_{i,j=0}^{m-1}$. -/
theorem vacuumExpect_dressedOccFin {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    vacuumExpectCLM (dressedOccFin t t' m x) =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) (x i) (x j)).det :=
  wick_det_dressed_occ ht ht' isQuasiFreeKMS_vacuumExpectCLM hx

end Papers.arxiv_2403_18141
