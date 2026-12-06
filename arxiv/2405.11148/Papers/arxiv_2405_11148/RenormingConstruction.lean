module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Analysis.Normed.Operator.Basic
public import Papers.arxiv_2405_11148.CombinatorialMap

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 4 (Part 1): Renorming Construction, Invariance, and Dual Atoms

This module formalizes the first part of Section 4 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`:

- **Tuple seminorms (`rhoTupleFun`, `rhoTuple`)**: the tuple-indexed lattice seminorm $\rho_t$ on
  $C_0(X, \mathbb{R})$, its uniform $C \|\cdot\|$ bound via infinite branches `IsInfBranch`, and
  `G'`-equivariance `rhoTupleFun_tupleAct`.
- **Equivalent $G$-invariant lattice norm (`tripleNorm`)**: the supremum norm
  `tripleNorm` ($\vert\!\vert\!\vert \cdot \vert\!\vert\!\vert$) over `IsNTuple`, lattice
  equivalence `isLatticeEquivNorm_tripleNorm` with constants `1` and `C`, orbit-closure pointwise
  bounds `lam_mul_abs_le_tripleNorm`, and full `G`-invariance `tripleNorm_map_of_mem`.
- **Dual atomic evaluations (`evalRenormed`)**: point-evaluation functionals in
  `StrongDual ℝ (RenormedLattice N hN)`, invariance of dual norms of finite linear combinations
  along equal tuple orbit closures (`norm_linearComb_evalRenormed_eq_of_orbitClosure`), and exact
  dual norms of single point evaluations inside and outside $\bigcup_i [t_i^0]$
  (`norm_smul_evalRenormed_of_mem_ptOrbitClosure`, `norm_evalRenormed_of_notMem_ptOrbitClosure`,
  `norm_evalRenormed_mem_ptOrbitClosure`).

## Main declarations

- `rhoTupleFun`, `rhoTuple`, `rhoTupleFun_le_mul_norm`, `rhoTupleFun_lt_mul_norm`
- `tripleNormSet`, `tripleNorm`, `tripleNorm_apply`, `rhoTupleFun_le_tripleNorm`,
  `tripleNorm_le_iff`
- `rhoTupleFun_tupleAct`, `norm_le_tripleNorm`, `tripleNorm_le_mul_norm`,
  `isLatticeEquivNorm_tripleNorm`, `lam_mul_abs_le_tripleNorm`, `tripleNorm_map_of_mem`
- `evalRenormed`, `evalRenormed_apply`, `norm_evalRenormed_le_one`,
  `norm_linearComb_evalRenormed_le_of_mem_orbitClosure`,
  `norm_linearComb_evalRenormed_eq_of_orbitClosure`,
  `norm_linearComb_evalRenormed_eq_of_mem_orbitClosure`
- `norm_smul_evalRenormed_of_mem_ptOrbitClosure`, `norm_evalRenormed_of_notMem_ptOrbitClosure`,
  `norm_evalRenormed_mem_ptOrbitClosure`

## Source correspondence

- `\label{eq:invariance}` (`arXiv:2405.11148v1`, Sec. 4, L801): `rhoTupleFun`, `rhoTuple`.
- `\label{eq:define_new_norm}` (`arXiv:2405.11148v1`, Sec. 4, L795): `tripleNormSet`, `tripleNorm`.
- `\label{l:rho-invariance}` (`arXiv:2405.11148v1`, Sec. 4, L806–821): `rhoTupleFun_tupleAct`.
- `\label{l:simple_properties}` (`arXiv:2405.11148v1`, Sec. 4, L828–841): `norm_le_tripleNorm`,
  `tripleNorm_le_mul_norm`, `isLatticeEquivNorm_tripleNorm`, `lam_mul_abs_le_tripleNorm`.
- `\label{l:G_invariance}` (`arXiv:2405.11148v1`, Sec. 4, L845–857): `tripleNorm_map_of_mem`.
- `\label{l:limits of atoms}` (`arXiv:2405.11148v1`, Sec. 4, L862–884):
  `norm_linearComb_evalRenormed_eq_of_orbitClosure`,
  `norm_linearComb_evalRenormed_eq_of_mem_orbitClosure`.
- `\label{l:unit}` (`arXiv:2405.11148v1`, Sec. 4, L893–958):
  `norm_smul_evalRenormed_of_mem_ptOrbitClosure`, `norm_evalRenormed_of_notMem_ptOrbitClosure`,
  `norm_evalRenormed_mem_ptOrbitClosure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty

/-! ### 1. Tuple seminorm `rhoTuple` and uniform bound via `IsInfBranch` -/

section RhoTuple

variable {X : Type*} [TopologicalSpace X]

/-- Raw tuple seminorm expression
`lam i * |f (t 0)| + ∑ k : Fin n, |f (t k.succ)| / b i (t|_0^{k+1})` on `C₀(X, ℝ)`. -/
noncomputable def rhoTupleFun (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (f : C₀(X, ℝ)) : ℝ :=
  lam i * |f (t 0)| +
    ∑ k : Fin n, |f (t k.succ)| / b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))

theorem rhoTupleFun_def (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t f = lam i * |f (t 0)| + ∑ k : Fin n,
      |f (t k.succ)| / b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) := rfl

@[simp, grind =]
theorem rhoTupleFun_zero (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) : rhoTupleFun lam b i t 0 = 0 := by
  simp [rhoTupleFun_def]

@[simp, grind =]
theorem rhoTupleFun_neg (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t (-f) = rhoTupleFun lam b i t f := by
  simp [rhoTupleFun_def]

@[simp, grind =]
theorem rhoTupleFun_smul (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (r : ℝ) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t (r • f) = |r| * rhoTupleFun lam b i t f := by
  simp only [rhoTupleFun_def, smul_apply, smul_eq_mul, abs_mul, mul_div_assoc, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `rhoTupleFun` when `0 ≤ lam i` and all prefix `b`-weights are nonnegative. -/
theorem rhoTupleFun_nonneg {lam : ℕ → ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {n : ℕ} {i : ℕ} {t : Fin (n + 1) → X} (hlam_nn : 0 ≤ lam i)
    (hb_nn : ∀ k : Fin n, 0 ≤ b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))
    (f : C₀(X, ℝ)) : 0 ≤ rhoTupleFun lam b i t f := by
  rw [rhoTupleFun_def]
  exact add_nonneg (mul_nonneg hlam_nn (abs_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (hb_nn k))

/-- Triangle inequality for `rhoTupleFun` when `0 ≤ lam i` and prefix `b`-weights are nonnegative.
-/
theorem rhoTupleFun_add_le {lam : ℕ → ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {n : ℕ} {i : ℕ} {t : Fin (n + 1) → X} (hlam_nn : 0 ≤ lam i)
    (hb_nn : ∀ k : Fin n, 0 ≤ b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))
    (f g : C₀(X, ℝ)) :
    rhoTupleFun lam b i t (f + g) ≤ rhoTupleFun lam b i t f + rhoTupleFun lam b i t g := by
  rw [rhoTupleFun_def, rhoTupleFun_def, rhoTupleFun_def]
  have h0 : lam i * |(f + g) (t 0)| ≤ lam i * |f (t 0)| + lam i * |g (t 0)| := by
    rw [add_apply, ← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam_nn
  have hsum :
      ∑ k : Fin n,
          |(f + g) (t k.succ)| / b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) ≤
        ∑ k : Fin n,
            |f (t k.succ)| / b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) +
          ∑ k : Fin n,
            |g (t k.succ)| / b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← add_div, add_apply]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (hb_nn k)
  linarith

/-- Monotonicity of `rhoTupleFun` with respect to pointwise lattice modulus `|f| ≤ |g|`. -/
theorem rhoTupleFun_mono_abs {lam : ℕ → ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {n : ℕ} {i : ℕ} {t : Fin (n + 1) → X} (hlam_nn : 0 ≤ lam i)
    (hb_nn : ∀ k : Fin n, 0 ≤ b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))
    {f g : C₀(X, ℝ)} (hfg : |f| ≤ |g|) :
    rhoTupleFun lam b i t f ≤ rhoTupleFun lam b i t g := by
  have hpt : ∀ x : X, |f x| ≤ |g x| := fun x ↦ by
    simpa only [ZeroAtInftyContinuousMap.abs_apply] using ZeroAtInftyContinuousMap.le_def.mp hfg x
  rw [rhoTupleFun_def, rhoTupleFun_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (hpt (t 0)) hlam_nn)
    (Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hpt (t k.succ)) (hb_nn k))

/-- Tuple seminorm `ρ_t` on `C₀(X, ℝ)` bundled as a `Seminorm ℝ C₀(X, ℝ)`. -/
noncomputable def rhoTuple (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (hlam_nn : 0 ≤ lam i)
    (hb_pos : ∀ k : Fin n, 0 < b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))) :
    Seminorm ℝ C₀(X, ℝ) where
  toFun := rhoTupleFun lam b i t
  map_zero' := rhoTupleFun_zero lam b i t
  add_le' := rhoTupleFun_add_le hlam_nn fun k ↦ (hb_pos k).le
  neg' := rhoTupleFun_neg lam b i t
  smul' r f := by rw [rhoTupleFun_smul, Real.norm_eq_abs]

theorem rhoTuple_def (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (hlam_nn : 0 ≤ lam i)
    (hb_pos : ∀ k : Fin n, 0 < b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))) :
    (rhoTuple lam b i t hlam_nn hb_pos : C₀(X, ℝ) → ℝ) = rhoTupleFun lam b i t := rfl

@[simp, grind =]
theorem rhoTuple_apply (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) (hlam_nn : 0 ≤ lam i)
    (hb_pos : ∀ k : Fin n, 0 < b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))
    (f : C₀(X, ℝ)) : rhoTuple lam b i t hlam_nn hb_pos f = rhoTupleFun lam b i t f := rfl

end RhoTuple

/-! ### 2. Uniform bound, `tripleNorm`, and `G'`-invariance of `rhoTupleFun` -/

section TripleNorm

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma rhoTupleCoeff_lt {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) :
    lam i + ∑ k : Fin n, (b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ <
      C := by
  let τ : ℕ → X := fun m ↦ if hm : m ≤ n then t ⟨m, by omega⟩ else t₀ (i + m)
  have hτ : IsInfBranch G' t₀ i τ := (isInfBranch_iff G' t₀ i τ).mpr fun m ↦ by
    dsimp only [τ]; split_ifs with hm
    · exact ((isNTuple_iff G' t₀ i n t).mp ht).2 ⟨m, by omega⟩
    · exact self_mem_gPrimeOrbit G' _
  have hprefix : ∀ k : Fin n,
      tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ) = prefixTuple τ (k.1 + 1) :=
    fun k ↦ by
      ext j; have hj : j.1 ≤ n := by have := j.isLt; have := k.isLt; omega
      simp only [tupleSlice_apply, prefixTuple_apply, Nat.zero_add, τ, hj, ↓reduceDIte]
  have hsum_eq :
      ∑ k : Fin n, (b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ =
        ∑ m ∈ Finset.range n, (b i (prefixTuple τ (m + 1)))⁻¹ := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hprefix k]
  have hsum_le :
      ∑ m ∈ Finset.range n, (b i (prefixTuple τ (m + 1)))⁻¹ ≤
        ∑' m : ℕ, (b i (prefixTuple τ (m + 1)))⁻¹ :=
    (hcomb.infBranch_summable hτ).sum_le_tsum (Finset.range n) fun m _ ↦
      inv_nonneg.mpr (hcomb.b_pos (hτ.isNTuple_prefixTuple (m := m + 1) (by omega))).le
  rw [hsum_eq]
  exact (add_le_add_right hsum_le (lam i)).trans_lt (hcomb.infBranch_sum_lt hτ)

private lemma rhoTupleFun_le_coeff_mul_norm {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} (hlam_nn : 0 ≤ lam i)
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t f ≤
      (lam i + ∑ k : Fin n, (b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹) *
        ‖f‖ := by
  rw [rhoTupleFun_def, add_mul, Finset.sum_mul]
  refine add_le_add
    (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (t 0))
      hlam_nn)
    (Finset.sum_le_sum fun k _ ↦ ?_)
  have hbpos : 0 < b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
    hcomb.b_pos (ht.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm f (t k.succ))
    (inv_nonneg.mpr hbpos.le)).trans_eq (mul_comm _ _)

/-- Uniform upper bound `rhoTupleFun lam b i t f ≤ C * ‖f‖` on any `IsNTuple G' t₀ i n t`. -/
theorem rhoTupleFun_le_mul_norm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} (hlam_nn : 0 ≤ lam i)
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t f ≤ C * ‖f‖ :=
  (rhoTupleFun_le_coeff_mul_norm hcomb hlam_nn ht f).trans
    (mul_le_mul_of_nonneg_right (rhoTupleCoeff_lt hcomb ht).le (norm_nonneg f))

/-- Strict upper bound `rhoTupleFun lam b i t f < C * ‖f‖` for nonzero `f : C₀(X, ℝ)`. -/
theorem rhoTupleFun_lt_mul_norm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} (hlam_nn : 0 ≤ lam i)
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {f : C₀(X, ℝ)} (hf : f ≠ 0) :
    rhoTupleFun lam b i t f < C * ‖f‖ :=
  (rhoTupleFun_le_coeff_mul_norm hcomb hlam_nn ht f).trans_lt
    (mul_lt_mul_of_pos_right (rhoTupleCoeff_lt hcomb ht) (norm_pos_iff.mpr hf))

private lemma pos_C_of_isCombinatorialMap {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam0 : 0 ≤ lam 0) : 0 < C := by
  have htsum_nn : 0 ≤ ∑' m : ℕ, L ^ (-(m + 1 : ℤ)) :=
    tsum_nonneg fun m ↦ zpow_nonneg hcomb.pos_L.le _
  linarith [hcomb.tsum_inv_pow_L_lt]

/-- Set of tuple seminorm values `{rhoTupleFun lam b i t f | IsNTuple G' t₀ i n t}`. -/
def tripleNormSet {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
    (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (f : C₀(X, ℝ)) : Set ℝ :=
  {r : ℝ | ∃ (i n : ℕ) (t : Fin (n + 1) → X), IsNTuple G' t₀ i n t ∧ rhoTupleFun lam b i t f = r}

theorem tripleNormSet_def {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G)
    (t₀ : ℕ → X) (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (f : C₀(X, ℝ)) :
    tripleNormSet G' t₀ lam b f = {r : ℝ | ∃ (i n : ℕ) (t : Fin (n + 1) → X),
      IsNTuple G' t₀ i n t ∧ rhoTupleFun lam b i t f = r} := rfl

@[simp, grind =]
theorem mem_tripleNormSet_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G)
    (t₀ : ℕ → X) (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (f : C₀(X, ℝ))
    (r : ℝ) :
    r ∈ tripleNormSet G' t₀ lam b f ↔
      ∃ (i n : ℕ) (t : Fin (n + 1) → X), IsNTuple G' t₀ i n t ∧ rhoTupleFun lam b i t f = r :=
  Iff.rfl

/-- `tripleNormSet G' t₀ lam b f` is nonempty, witnessed by the length-2 tuple `(t₀ 0, t₀ 1)`. -/
theorem tripleNormSet_nonempty {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G)
    (t₀ : ℕ → X) (lam : ℕ → ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (f : C₀(X, ℝ)) :
    (tripleNormSet G' t₀ lam b f).Nonempty := by
  refine ⟨rhoTupleFun lam b 0 (fun k : Fin 2 ↦ t₀ k.1) f, 0, 1, fun k : Fin 2 ↦ t₀ k.1, ?_, rfl⟩
  exact (isNTuple_iff G' t₀ 0 1 _).mpr ⟨le_rfl, fun k ↦ by
    simpa only [Nat.zero_add] using self_mem_gPrimeOrbit G' (t₀ k.1)⟩

/-- `tripleNormSet G' t₀ lam b f` is bounded above by `C * ‖f‖`. -/
theorem bddAbove_tripleNormSet {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (f : C₀(X, ℝ)) : BddAbove (tripleNormSet G' t₀ lam b f) := by
  refine ⟨C * ‖f‖, ?_⟩
  rintro _ ⟨i, n, t, ht, rfl⟩
  exact rhoTupleFun_le_mul_norm hcomb (hlam_nn i) ht f

/-- Renormed lattice seminorm `⦀f⦀ = sup_{t ∈ N} ρ_t(f)` on `C₀(X, ℝ)`. -/
noncomputable def tripleNorm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i) :
    Seminorm ℝ C₀(X, ℝ) where
  toFun f := sSup (tripleNormSet G' t₀ lam b f)
  map_zero' := by
    refine le_antisymm
      (csSup_le (tripleNormSet_nonempty G' t₀ lam b 0) fun _ ⟨i, n, t, _, hr⟩ ↦ by
        rw [← hr, rhoTupleFun_zero])
      (le_csSup (bddAbove_tripleNormSet hcomb hlam_nn 0) ?_)
    obtain ⟨_, i, n, t, ht, _⟩ := tripleNormSet_nonempty G' t₀ lam b 0
    exact ⟨i, n, t, ht, rhoTupleFun_zero lam b i t⟩
  add_le' f g := by
    refine csSup_le (tripleNormSet_nonempty G' t₀ lam b (f + g)) fun _ ⟨i, n, t, ht, hr⟩ ↦ ?_
    rw [← hr]
    have hb_nn :
        ∀ k : Fin n, 0 ≤ b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
      fun k ↦ (hcomb.b_pos (ht.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))).le
    have h1 : rhoTupleFun lam b i t f ≤ sSup (tripleNormSet G' t₀ lam b f) :=
      le_csSup (bddAbove_tripleNormSet hcomb hlam_nn f) ⟨i, n, t, ht, rfl⟩
    have h2 : rhoTupleFun lam b i t g ≤ sSup (tripleNormSet G' t₀ lam b g) :=
      le_csSup (bddAbove_tripleNormSet hcomb hlam_nn g) ⟨i, n, t, ht, rfl⟩
    exact (rhoTupleFun_add_le (hlam_nn i) hb_nn f g).trans (add_le_add h1 h2)
  neg' f := by congr 1; ext r; simp only [mem_tripleNormSet_iff, rhoTupleFun_neg]
  smul' r f := by
    rw [Real.norm_eq_abs]
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [zero_smul, abs_zero, zero_mul]
      refine le_antisymm
        (csSup_le (tripleNormSet_nonempty G' t₀ lam b 0) fun _ ⟨i, n, t, _, h0⟩ ↦ by
          rw [← h0, rhoTupleFun_zero])
        (le_csSup (bddAbove_tripleNormSet hcomb hlam_nn 0) ?_)
      obtain ⟨_, i, n, t, ht, _⟩ := tripleNormSet_nonempty G' t₀ lam b 0
      exact ⟨i, n, t, ht, rhoTupleFun_zero lam b i t⟩
    · have hr_pos : 0 < |r| := abs_pos.mpr hr
      refine le_antisymm ?_ ?_
      · refine csSup_le (tripleNormSet_nonempty G' t₀ lam b (r • f)) fun _ ⟨i, n, t, ht, hs⟩ ↦ ?_
        rw [← hs, rhoTupleFun_smul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_tripleNormSet hcomb hlam_nn f) ⟨i, n, t, ht, rfl⟩) hr_pos.le
      · have hle : sSup (tripleNormSet G' t₀ lam b f) ≤
            |r|⁻¹ * sSup (tripleNormSet G' t₀ lam b (r • f)) := by
          refine csSup_le (tripleNormSet_nonempty G' t₀ lam b f) fun _ ⟨i, n, t, ht, hs⟩ ↦ ?_
          rw [← hs, le_inv_mul_iff₀ hr_pos, ← rhoTupleFun_smul]
          exact le_csSup (bddAbove_tripleNormSet hcomb hlam_nn (r • f)) ⟨i, n, t, ht, rfl⟩
        exact (le_inv_mul_iff₀ hr_pos).mp hle

theorem tripleNorm_apply {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (f : C₀(X, ℝ)) : tripleNorm hcomb hlam_nn f = sSup (tripleNormSet G' t₀ lam b f) := rfl

/-- Every `IsNTuple` seminorm `rhoTupleFun lam b i t f` is bounded by `tripleNorm hcomb hlam_nn f`.
-/
theorem rhoTupleFun_le_tripleNorm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i t f ≤ tripleNorm hcomb hlam_nn f :=
  le_csSup (bddAbove_tripleNormSet hcomb hlam_nn f) ⟨i, n, t, ht, rfl⟩

/-- Universal characterization of `tripleNorm hcomb hlam_nn f ≤ r`. -/
theorem tripleNorm_le_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    {f : C₀(X, ℝ)} {r : ℝ} :
    tripleNorm hcomb hlam_nn f ≤ r ↔
      ∀ (i n : ℕ) (t : Fin (n + 1) → X), IsNTuple G' t₀ i n t → rhoTupleFun lam b i t f ≤ r := by
  rw [tripleNorm_apply]
  exact ⟨fun h i n t ht ↦
      (le_csSup (bddAbove_tripleNormSet hcomb hlam_nn f) ⟨i, n, t, ht, rfl⟩).trans h,
    fun h ↦ csSup_le (tripleNormSet_nonempty G' t₀ lam b f) fun _ ⟨i, n, t, ht, hreq⟩ ↦
      hreq ▸ h i n t ht⟩

/-- `G'`-equivariance of the tuple seminorms: `ρ_{g t}(f) = ρ_t(g f)` for `g : G'`. -/
theorem rhoTupleFun_tupleAct {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t) (g : G') (f : C₀(X, ℝ)) :
    rhoTupleFun lam b i (tupleAct (g : LatticeIsometry C₀(X, ℝ)) t) f =
      rhoTupleFun lam b i t ((g : LatticeIsometry C₀(X, ℝ)) f) := by
  rw [rhoTupleFun_def, rhoTupleFun_def]
  simp only [tupleAct_apply, LatticeIsometry.apply_eq_comp_latticeHomeomorph]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hslice : IsNTuple G' t₀ i k.succ.1
      (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
    ht.slice (Nat.succ_pos k.1) (Fin.is_le k.succ)
  rw [← tupleAct_tupleSlice (g : LatticeIsometry C₀(X, ℝ)) t 0 k.succ.1 (Nat.zero_le _)
    (Fin.is_le k.succ), hcomb.b_tupleAct_gPrime hslice g]

end TripleNorm

/-! ### 3. Lattice equivalence, orbit-closure bounds, and `G`-invariance -/

section TripleNormProperties

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Lower equivalence bound `‖f‖ ≤ tripleNorm hcomb hlam_nn f` when `1 ≤ lam i` and `DenseRange t₀`.
-/
theorem norm_le_tripleNorm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (hlam_ge : ∀ i : ℕ, 1 ≤ lam i) (ht₀ : DenseRange t₀) (f : C₀(X, ℝ)) :
    ‖f‖ ≤ tripleNorm hcomb hlam_nn f := by
  refine (ZeroAtInftyContinuousMap.norm_le (apply_nonneg (tripleNorm hcomb hlam_nn) f)).mpr
    fun x ↦ ?_
  rw [Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hnhds : f ⁻¹' Metric.ball (f x) ε ∈ 𝓝 x :=
    (map_continuous f).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x) hε)
  obtain ⟨U, hUx, hU_open, hxU⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨i, hiU⟩ := ht₀.exists_mem_open hU_open ⟨x, hxU⟩
  have hdist : dist (f (t₀ i)) (f x) < ε := Metric.mem_ball.mp (hUx hiU)
  have hx_lt : |f x| < |f (t₀ i)| + ε := by
    rw [Real.dist_eq, abs_sub_comm] at hdist
    linarith [abs_sub_abs_le_abs_sub (f x) (f (t₀ i))]
  let s : Fin 2 → X := fun k ↦ t₀ (i + k.1)
  have hs : IsNTuple G' t₀ i 1 s :=
    (isNTuple_iff G' t₀ i 1 s).mpr ⟨le_rfl, fun k ↦ self_mem_gPrimeOrbit G' (t₀ (i + k.1))⟩
  have hb_nn : 0 ≤ b i (tupleSlice s 0 (0 : Fin 1).succ.1 (Nat.zero_le _)
      (Fin.is_le (0 : Fin 1).succ)) :=
    (hcomb.b_pos (hs.slice (Nat.succ_pos 0) (Fin.is_le (0 : Fin 1).succ))).le
  have hrho : |f (t₀ i)| ≤ rhoTupleFun lam b i s f := by
    rw [rhoTupleFun_def, Fin.sum_univ_one]
    have h1 : |f (t₀ i)| ≤ lam i * |f (s 0)| := by
      simpa only [s, Fin.val_zero, add_zero, one_mul] using
        mul_le_mul_of_nonneg_right (hlam_ge i) (abs_nonneg (f (t₀ i)))
    have h2 : 0 ≤ |f (s (0 : Fin 1).succ)| /
        b i (tupleSlice s 0 (0 : Fin 1).succ.1 (Nat.zero_le _) (Fin.is_le (0 : Fin 1).succ)) :=
      div_nonneg (abs_nonneg _) hb_nn
    linarith
  exact (hx_lt.trans_le (add_le_add (hrho.trans (rhoTupleFun_le_tripleNorm hcomb hlam_nn hs f))
    le_rfl)).le

/-- Upper equivalence bound `tripleNorm hcomb hlam_nn f ≤ C * ‖f‖`. -/
theorem tripleNorm_le_mul_norm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (f : C₀(X, ℝ)) : tripleNorm hcomb hlam_nn f ≤ C * ‖f‖ :=
  (tripleNorm_le_iff hcomb hlam_nn).mpr fun i _ _ ht ↦
    rhoTupleFun_le_mul_norm hcomb (hlam_nn i) ht f

/-- `tripleNorm hcomb hlam_nn` is an equivalent lattice norm on `C₀(X, ℝ)` with constants `1` and
`C`. -/
theorem isLatticeEquivNorm_tripleNorm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (hlam_ge : ∀ i : ℕ, 1 ≤ lam i) (ht₀ : DenseRange t₀) :
    IsLatticeEquivNorm (tripleNorm hcomb hlam_nn) := by
  refine ⟨fun f g hfg ↦ (tripleNorm_le_iff hcomb hlam_nn).mpr fun i n t ht ↦ ?_,
    1, C, zero_lt_one, fun f ↦ ⟨?_, tripleNorm_le_mul_norm hcomb hlam_nn f⟩⟩
  · have hb_nn : ∀ k : Fin n,
        0 ≤ b i (tupleSlice t 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
      fun k ↦ (hcomb.b_pos (ht.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))).le
    exact (rhoTupleFun_mono_abs (hlam_nn i) hb_nn hfg).trans
      (rhoTupleFun_le_tripleNorm hcomb hlam_nn ht g)
  · simpa only [one_mul] using norm_le_tripleNorm hcomb hlam_nn hlam_ge ht₀ f

/-- Pointwise orbit-closure bound `lam i * |f t| ≤ tripleNorm hcomb hlam_nn f` for
`t ∈ ptOrbitClosure G (t₀ i)`. -/
theorem lam_mul_abs_le_tripleNorm {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (hG' : Dense (G' : Set G)) {i : ℕ} {t : X} (ht : t ∈ ptOrbitClosure G (t₀ i))
    (f : C₀(X, ℝ)) : lam i * |f t| ≤ tripleNorm hcomb hlam_nn f := by
  rw [← closure_gPrimeOrbit_eq hG' (t₀ i)] at ht
  refine closure_minimal (fun y hy ↦ ?_)
    (isClosed_le (continuous_const.mul (map_continuous f).abs) continuous_const) ht
  let s : Fin 2 → X := fun k ↦ if k.1 = 0 then y else t₀ (i + 1)
  have hs : IsNTuple G' t₀ i 1 s := (isNTuple_iff G' t₀ i 1 s).mpr ⟨le_rfl, fun k ↦ by
    fin_cases k
    · simpa only [s, Fin.zero_eta, Fin.val_zero, ↓reduceIte, Nat.add_zero] using hy
    · simpa only [s, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte] using
        self_mem_gPrimeOrbit G' (t₀ (i + 1))⟩
  have hb_nn : 0 ≤ b i (tupleSlice s 0 (0 : Fin 1).succ.1 (Nat.zero_le _)
      (Fin.is_le (0 : Fin 1).succ)) :=
    (hcomb.b_pos (hs.slice (Nat.succ_pos 0) (Fin.is_le (0 : Fin 1).succ))).le
  have hle : lam i * |f y| ≤ rhoTupleFun lam b i s f := by
    rw [rhoTupleFun_def, Fin.sum_univ_one]
    have h2 : 0 ≤ |f (s (0 : Fin 1).succ)| /
        b i (tupleSlice s 0 (0 : Fin 1).succ.1 (Nat.zero_le _) (Fin.is_le (0 : Fin 1).succ)) :=
      div_nonneg (abs_nonneg _) hb_nn
    simpa only [s, Fin.val_zero, ↓reduceIte] using le_add_of_nonneg_right h2
  exact hle.trans (rhoTupleFun_le_tripleNorm hcomb hlam_nn hs f)

private lemma tripleNorm_le_map_of_mem {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (hG' : Dense (G' : Set G)) (g : G) (f : C₀(X, ℝ)) :
    tripleNorm hcomb hlam_nn f ≤ tripleNorm hcomb hlam_nn ((g : LatticeIsometry C₀(X, ℝ)) f) := by
  have hC_pos : 0 < C := pos_C_of_isCombinatorialMap hcomb (hlam_nn 0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous fun k : G ↦ (k : LatticeIsometry C₀(X, ℝ)) f :=
    (continuous_eval_const (F := LatticeIsometry C₀(X, ℝ)) f).comp continuous_subtype_val
  let U : Set G :=
    (fun k : G ↦ (k : LatticeIsometry C₀(X, ℝ)) f) ⁻¹'
      Metric.ball ((g : LatticeIsometry C₀(X, ℝ)) f) (ε / C)
  obtain ⟨h_val, hhU, hhG'⟩ := hG'.inter_open_nonempty U (Metric.isOpen_ball.preimage hcont)
    ⟨g, Metric.mem_ball_self (div_pos hε hC_pos)⟩
  let h : G' := ⟨h_val, hhG'⟩
  have hdist : ‖(h : LatticeIsometry C₀(X, ℝ)) f - (g : LatticeIsometry C₀(X, ℝ)) f‖ < ε / C := by
    simpa only [U, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hhU
  refine (tripleNorm_le_iff hcomb hlam_nn).mpr fun i n t ht ↦ ?_
  let s : Fin (n + 1) → X := tupleAct (h⁻¹ : G').1 t
  have hs : IsNTuple G' t₀ i n s := ht.tupleAct h⁻¹
  have hts : tupleAct (h : LatticeIsometry C₀(X, ℝ)) s = t := by
    simp only [s, Subgroup.coe_inv, tupleAct_apply_inv]
  have hr1 :
      rhoTupleFun lam b i t f = rhoTupleFun lam b i s ((h : LatticeIsometry C₀(X, ℝ)) f) := by
    conv_lhs => rw [← hts]
    exact rhoTupleFun_tupleAct hcomb hs h f
  have hb_nn : ∀ k : Fin n, 0 ≤ b i (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
    fun k ↦ (hcomb.b_pos (hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))).le
  have hsplit : (h : LatticeIsometry C₀(X, ℝ)) f =
      (g : LatticeIsometry C₀(X, ℝ)) f +
        ((h : LatticeIsometry C₀(X, ℝ)) f - (g : LatticeIsometry C₀(X, ℝ)) f) :=
    (add_sub_cancel _ _).symm
  have hr2 :
      rhoTupleFun lam b i s ((h : LatticeIsometry C₀(X, ℝ)) f) ≤
        rhoTupleFun lam b i s ((g : LatticeIsometry C₀(X, ℝ)) f) +
          rhoTupleFun lam b i s
            ((h : LatticeIsometry C₀(X, ℝ)) f - (g : LatticeIsometry C₀(X, ℝ)) f) := by
    conv_lhs => rw [hsplit]
    exact rhoTupleFun_add_le (hlam_nn i) hb_nn _ _
  have hr3 :
      rhoTupleFun lam b i s ((g : LatticeIsometry C₀(X, ℝ)) f) ≤
        tripleNorm hcomb hlam_nn ((g : LatticeIsometry C₀(X, ℝ)) f) :=
    rhoTupleFun_le_tripleNorm hcomb hlam_nn hs _
  have hr4 :
      rhoTupleFun lam b i s
          ((h : LatticeIsometry C₀(X, ℝ)) f - (g : LatticeIsometry C₀(X, ℝ)) f) < ε :=
    (rhoTupleFun_le_mul_norm hcomb (hlam_nn i) hs _).trans_lt
      ((mul_lt_mul_of_pos_left hdist hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
  linarith

/-- Every element of `G` preserves `tripleNorm` (`G ⊆ ISO(C₀(X, ℝ), ⦀·⦀)`). -/
theorem tripleNorm_map_of_mem {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    (hG' : Dense (G' : Set G)) (g : G) (f : C₀(X, ℝ)) :
    tripleNorm hcomb hlam_nn ((g : LatticeIsometry C₀(X, ℝ)) f) = tripleNorm hcomb hlam_nn f := by
  refine le_antisymm ?_ (tripleNorm_le_map_of_mem hcomb hlam_nn hG' g f)
  have hinv := tripleNorm_le_map_of_mem hcomb hlam_nn hG' g⁻¹ ((g : LatticeIsometry C₀(X, ℝ)) f)
  simpa only [Subgroup.coe_inv, LatticeIsometry.inv_apply_self] using hinv

end TripleNormProperties

/-! ### 4. Point evaluations on `RenormedLattice` and limits of atoms -/

section EvalRenormed

variable {X : Type*} [TopologicalSpace X]

/-- Point evaluation functional `ofVal f ↦ f t` on `RenormedLattice N hN` as a `StrongDual`. -/
noncomputable def evalRenormed (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N) (t : X) :
    StrongDual ℝ (RenormedLattice N hN) :=
  let hc := hN.2
  let c := hc.choose
  let hc_pos : 0 < c := hc.choose_spec.choose_spec.1
  let hbounds := hc.choose_spec.choose_spec.2
  ({ toFun := fun y ↦ y.val t
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : RenormedLattice N hN →ₗ[ℝ] ℝ).mkContinuous c⁻¹ fun y ↦ by
    have h1 : ‖y.val t‖ ≤ ‖y.val‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm y.val t
    have h2 : c * ‖y.val‖ ≤ ‖y‖ := (hbounds y.val).1
    calc ‖y.val t‖ ≤ ‖y.val‖ := h1
      _ = c⁻¹ * (c * ‖y.val‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc_pos).le

theorem evalRenormed_def (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N) (t : X) :
    evalRenormed N hN t =
      ({ toFun := fun y ↦ y.val t
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : RenormedLattice N hN →ₗ[ℝ] ℝ).mkContinuous
        hN.2.choose⁻¹ (fun y ↦ by
          have h1 : ‖y.val t‖ ≤ ‖y.val‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm y.val t
          have h2 : hN.2.choose * ‖y.val‖ ≤ ‖y‖ := (hN.2.choose_spec.choose_spec.2 y.val).1
          calc ‖y.val t‖ ≤ ‖y.val‖ := h1
            _ = hN.2.choose⁻¹ * (hN.2.choose * ‖y.val‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hN.2.choose_spec.choose_spec.1.ne', one_mul]
            _ ≤ hN.2.choose⁻¹ * ‖y‖ :=
              mul_le_mul_of_nonneg_left h2
                (inv_pos.mpr hN.2.choose_spec.choose_spec.1).le) := rfl

@[simp, grind =]
theorem evalRenormed_apply (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N) (t : X)
    (y : RenormedLattice N hN) : evalRenormed N hN t y = y.val t := rfl

/-- When `∀ f, ‖f‖ ≤ N f`, every point evaluation `evalRenormed N hN t` has dual norm `≤ 1`. -/
theorem norm_evalRenormed_le_one {N : Seminorm ℝ C₀(X, ℝ)} {hN : IsLatticeEquivNorm N}
    (hle : ∀ f : C₀(X, ℝ), ‖f‖ ≤ N f) (t : X) : ‖evalRenormed N hN t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [evalRenormed_apply, one_mul, RenormedLattice.norm_eq]
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm y.val t).trans (hle y.val)

end EvalRenormed

section LimitsOfAtoms

/-- If `s ∈ orbitClosure G t`, then the dual norm of `∑ k, β k • evalRenormed _ _ (s k)` is at
most the dual norm of `∑ k, β k • evalRenormed _ _ (t k)`. -/
theorem norm_linearComb_evalRenormed_le_of_mem_orbitClosure {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G)) {n : ℕ}
    {s t : Fin n → X} (hs : s ∈ orbitClosure G t) (β : Fin n → ℝ) :
    ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ ≤
      ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ := by
  let φs : StrongDual ℝ (RenormedLattice (tripleNorm hcomb hlam_nn) hN) :=
    ∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)
  let φt : StrongDual ℝ (RenormedLattice (tripleNorm hcomb hlam_nn) hN) :=
    ∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)
  change ‖φs‖ ≤ ‖φt‖
  refine ContinuousLinearMap.opNorm_le_bound φs (norm_nonneg φt) fun y ↦ ?_
  rw [Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let F : (Fin n → X) → ℝ := fun u ↦ ∑ k : Fin n, β k * y.val (u k)
  have hF_cont : Continuous F := by fun_prop
  obtain ⟨_, hmem_ball, ⟨g, rfl⟩⟩ :=
    (mem_closure_iff.mp ((orbitClosure_def G t) ▸ hs))
      (F ⁻¹' Metric.ball (F s) ε) (Metric.isOpen_ball.preimage hF_cont) (Metric.mem_ball_self hε)
  have hdist : |F (tupleAct (g : LatticeIsometry C₀(X, ℝ)) t) - F s| < ε := by
    simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hmem_ball
  have hFt : F (tupleAct (g : LatticeIsometry C₀(X, ℝ)) t) =
      φt (RenormedLattice.ofVal ((g : LatticeIsometry C₀(X, ℝ)) y.val)) := by
    simp only [F, φt, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, evalRenormed_apply, tupleAct_apply,
      LatticeIsometry.apply_eq_comp_latticeHomeomorph]
  have hφt_bound :
      |φt (RenormedLattice.ofVal ((g : LatticeIsometry C₀(X, ℝ)) y.val))| ≤ ‖φt‖ * ‖y‖ := by
    have h1 := φt.le_opNorm (RenormedLattice.ofVal ((g : LatticeIsometry C₀(X, ℝ)) y.val))
    rw [Real.norm_eq_abs, RenormedLattice.norm_eq, RenormedLattice.val_ofVal,
      tripleNorm_map_of_mem hcomb hlam_nn hG' g y.val] at h1
    exact h1
  have hφs_eq : φs y = F s := by
    simp only [φs, F, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, evalRenormed_apply]
  rw [hφs_eq]; rw [hFt, abs_sub_comm] at hdist
  linarith [abs_sub_abs_le_abs_sub (F s)
    (φt (RenormedLattice.ofVal ((g : LatticeIsometry C₀(X, ℝ)) y.val)))]

/-- Dual-norm invariance of finite linear combinations of point evaluations along equal tuple orbit
closures (`[t] = [s]`). -/
theorem norm_linearComb_evalRenormed_eq_of_orbitClosure {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G)) {n : ℕ}
    {s t : Fin n → X} (hst : orbitClosure G t = orbitClosure G s) (β : Fin n → ℝ) :
    ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ =
      ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ :=
  le_antisymm
    (norm_linearComb_evalRenormed_le_of_mem_orbitClosure hcomb hlam_nn hG'
      (hst.symm ▸ self_mem_orbitClosure G t) β)
    (norm_linearComb_evalRenormed_le_of_mem_orbitClosure hcomb hlam_nn hG'
      (hst ▸ self_mem_orbitClosure G s) β)

/-- Under local equicontinuity on a metric space `X`, `s ∈ orbitClosure G t` implies equal dual
norms for finite linear combinations of point evaluations. -/
theorem norm_linearComb_evalRenormed_eq_of_mem_orbitClosure {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ i : ℕ, 0 ≤ lam i)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hG' : Dense (G' : Set G))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {n : ℕ} {s t : Fin n → X} (hs : s ∈ orbitClosure G t) (β : Fin n → ℝ) :
    ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ =
      ‖∑ k : Fin n, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖ :=
  norm_linearComb_evalRenormed_eq_of_orbitClosure hcomb hlam_nn hG'
    ((mem_orbitClosure_iff_orbitClosure_eq hG).mp hs).symm β

end LimitsOfAtoms

/-! ### 5. Dual norms of single atomic evaluations -/

section UnitAtomNorms

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma exists_nat_lam_add_zpow_lt {L : ℝ} (h9L : 9 < L) {lam : ℕ → ℝ}
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, i < M ∧ lam M + L ^ (-1 - 3 * (M : ℤ)) < 1 + ε := by
  have h1L : 1 < L := lt_trans (by norm_num) h9L
  have hL0 : 0 < L := zero_lt_one.trans h1L
  have hr_nn : 0 ≤ L ^ (-3 : ℤ) := zpow_nonneg hL0.le _
  have hr_lt : L ^ (-3 : ℤ) < 1 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1L (by omega))
  have hzpow_eq : ∀ M : ℕ, L ^ (-1 - 3 * (M : ℤ)) = L⁻¹ * (L ^ (-3 : ℤ)) ^ M := fun M ↦ by
    rw [show (-1 - 3 * (M : ℤ) : ℤ) = (-1 : ℤ) + (-3 : ℤ) * (M : ℤ) by ring,
      zpow_add₀ hL0.ne', zpow_neg_one, zpow_mul, zpow_natCast]
  have htend_zpow : Tendsto (fun M : ℕ ↦ L ^ (-1 - 3 * (M : ℤ))) atTop (𝓝 0) := by
    simp_rw [hzpow_eq]
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
  have htend_sum : Tendsto (fun M : ℕ ↦ lam M + L ^ (-1 - 3 * (M : ℤ))) atTop (𝓝 1) := by
    simpa only [add_zero] using hlam_tend.add htend_zpow
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (htend_sum.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  exact ⟨max M₀ (i + 1), by omega, hM₀ _ (le_max_left _ _)⟩

private lemma sum_inv_b_tail_lt {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {p q : ℕ} {s : Fin (q + 1) → X}
    (hs : IsNTuple G' t₀ p q s) (M : ℕ) (S : Finset (Fin q))
    (hS : ∀ k ∈ S, M + 1 ≤ p + k.succ.1) :
    ∑ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ <
      L ^ (-1 - 3 * (M : ℤ)) := by
  have h1L : 1 < L := hcomb.one_lt_L
  have hL0 : 0 < L := hcomb.pos_L
  let g : ℕ → ℝ := fun d ↦ L ^ (-2 - 3 * (M : ℤ) - 3 * (d : ℤ))
  let r : ℝ := L ^ (-3 : ℤ)
  have hr_nn : 0 ≤ r := zpow_nonneg hL0.le _
  have hr_lt_half : r < 1 / 2 := by
    have hr_inv : r = (L ^ (3 : ℕ))⁻¹ := by
      dsimp only [r]; rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hL3 : (2 : ℝ) < L ^ (3 : ℕ) := by have h9 := hcomb.nine_lt_L; rw [pow_three]; nlinarith
    rw [hr_inv, one_div]; exact (inv_lt_inv₀ (pow_pos hL0 3) (by norm_num)).mpr hL3
  have hg_eq : ∀ d : ℕ, g d = L ^ (-2 - 3 * (M : ℤ)) * r ^ d := fun d ↦ by
    dsimp only [g, r]
    rw [show (-2 - 3 * (M : ℤ) - 3 * (d : ℤ) : ℤ) =
        (-2 - 3 * (M : ℤ)) + (-3 : ℤ) * (d : ℤ) by ring,
      zpow_add₀ hL0.ne', zpow_mul, zpow_natCast]
  have hg_summable : Summable g :=
    ((summable_geometric_of_lt_one hr_nn
      (hr_lt_half.trans (by norm_num))).mul_left _).congr fun d ↦ (hg_eq d).symm
  have htsum_lt : ∑' d : ℕ, g d < L ^ (-1 - 3 * (M : ℤ)) := by
    simp_rw [hg_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn (hr_lt_half.trans (by norm_num))]
    have hinv_lt_L : (1 - r)⁻¹ < L := by
      have hinv2 : (1 - r)⁻¹ < 2 := by
        simpa using (inv_lt_inv₀ (by linarith) (by norm_num)).mpr
          (by linarith : (1 / 2 : ℝ) < 1 - r)
      linarith [hcomb.nine_lt_L]
    calc L ^ (-2 - 3 * (M : ℤ)) * (1 - r)⁻¹
        < L ^ (-2 - 3 * (M : ℤ)) * L := mul_lt_mul_of_pos_left hinv_lt_L (zpow_pos hL0 _)
      _ = L ^ (-1 - 3 * (M : ℤ)) := by rw [← zpow_add_one₀ hL0.ne']; congr 1; ring
  let φ : Fin q → ℕ := fun k ↦ p + k.succ.1 - (M + 1)
  have hφ_inj : Set.InjOn φ S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 := hS k₁ hk₁; have h2 := hS k₂ hk₂
    ext; dsimp only [φ] at heq; simp only [Fin.val_succ] at heq h1 h2; omega
  have hterm_le : ∀ k ∈ S,
      (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ ≤ g (φ k) :=
    fun k hk ↦ by
      have hk_ge := hS k hk
      have hb_lb := hcomb.pow_le_b (hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))
      have hexp :
          -(3 * ((p + k.succ.1 : ℕ) : ℤ) - 1) = -2 - 3 * (M : ℤ) - 3 * ((φ k : ℕ) : ℤ) := by
        dsimp only [φ]; omega
      have hb_inv :
          (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ ≤
            L ^ (-(3 * ((p + k.succ.1 : ℕ) : ℤ) - 1)) := by
        rw [zpow_neg]; exact inv_anti₀ (zpow_pos hL0 _) hb_lb
      simpa only [g, hexp] using hb_inv
  calc ∑ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹
      ≤ ∑ k ∈ S, g (φ k) := Finset.sum_le_sum hterm_le
    _ = ∑ d ∈ S.image φ, g d := (Finset.sum_image hφ_inj).symm
    _ ≤ ∑' d : ℕ, g d := hg_summable.sum_le_tsum (S.image φ) fun d _ ↦ zpow_nonneg hL0.le _
    _ < L ^ (-1 - 3 * (M : ℤ)) := htsum_lt

private lemma sum_rho_tail_lt {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {p q : ℕ} {s : Fin (q + 1) → X}
    (hs : IsNTuple G' t₀ p q s) (M : ℕ) {x : C₀(X, ℝ)} {B : ℝ} (hB : 0 < B)
    (hx_abs : ∀ z : X, |x z| ≤ B) (hx_tail : ∀ k : Fin q, p + k.succ.1 ≤ M → x (s k.succ) = 0) :
    ∑ k : Fin q,
        |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) <
      B * L ^ (-1 - 3 * (M : ℤ)) := by
  let S : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ M + 1 ≤ p + k.succ.1
  have hS_lt := sum_inv_b_tail_lt hcomb hs M S fun _ hk ↦ (Finset.mem_filter.mp hk).2
  have hzero : ∑ k ∈ Finset.univ \ S,
      |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkS : ¬ M + 1 ≤ p + k.succ.1 := by
        simpa only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] using hk
      rw [hx_tail k (by omega), abs_zero, zero_div]
  have hterm : ∀ k ∈ S,
      |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) ≤
        B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ := fun k _ ↦ by
    have hslice : IsNTuple G' t₀ p k.succ.1
        (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) :=
      hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hx_abs (s k.succ)) (inv_nonneg.mpr (hcomb.b_pos hslice).le)
  calc ∑ k : Fin q,
        |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))
      = ∑ k ∈ S,
          |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), hzero, zero_add]
    _ ≤ ∑ k ∈ S,
          B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = B * ∑ k ∈ S, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ < B * L ^ (-1 - 3 * (M : ℤ)) := mul_lt_mul_of_pos_left hS_lt hB

private lemma one_le_norm_of_forall_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E) (h : ∀ ε > 0, ∃ y : E, ‖y‖ ≤ 1 + ε ∧ 1 ≤ |φ y|) : 1 ≤ ‖φ‖ := by
  by_contra hlt; push Not at hlt
  let ε : ℝ := (1 - ‖φ‖) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨y, hy_norm, hy_eval⟩ := h ε hε
  have h1 : 1 ≤ ‖φ‖ * (1 + ε) :=
    hy_eval.trans ((φ.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg φ)))
  have h2 : ‖φ‖ * (1 + ε) < 1 := by
    have hnn : 0 ≤ ‖φ‖ := norm_nonneg φ
    dsimp only [ε]; nlinarith
  linarith

private lemma ge_one_of_antitone_tendsto_one {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (j : ℕ) : 1 ≤ lam j :=
  le_of_tendsto hlam_tend (Filter.eventually_atTop.mpr ⟨j, fun _ hm ↦ hlam_anti hm⟩)

private lemma rho_lt_case_lt_i {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) {i M p q : ℕ} (hiM : i < M) (hpM : p < M)
    (hpi : p < i) {s : Fin (q + 1) → X} (hs : IsNTuple G' t₀ p q s)
    (hs_pt : ∀ r : Fin (q + 1), s r ∈ ptOrbitClosure G (t₀ (p + r.1)))
    {x : C₀(X, ℝ)} {B : ℝ} (hB_pos : 0 < B) (hB_le : B ≤ 1) (hx_abs : ∀ z : X, |x z| ≤ B)
    (hx_zero : ∀ {j : ℕ} {z : X}, j ≤ M → j ≠ i → z ∈ ptOrbitClosure G (t₀ j) → x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    rhoTupleFun lam b p s x ≤ 1 + ε := by
  have hx0 : x (s 0) = 0 := hx_zero hpM.le hpi.ne (by simpa using hs_pt 0)
  let S₁ : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ p + k.succ.1 = i
  let S : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ M + 1 ≤ p + k.succ.1
  have hS_lt := sum_inv_b_tail_lt hcomb hs M S fun _ hk ↦ (Finset.mem_filter.mp hk).2
  have hS₁_card : S₁.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
    ext; simp only [Fin.val_succ] at h1 h2; omega
  have hS₁_sum : ∑ k ∈ S₁, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ ≤
      L ^ (-2 : ℤ) := by
    have hterm1 : ∀ k ∈ S₁,
        (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ ≤ L ^ (-2 : ℤ) :=
      fun k hk ↦ by
        have hpk : p + k.succ.1 = i := (Finset.mem_filter.mp hk).2
        have hpow := hcomb.pow_le_b (hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ))
        have hexp : (2 : ℤ) ≤ 3 * ((p + k.succ.1 : ℕ) : ℤ) - 1 := by
          simp only [Fin.val_succ] at hpk ⊢; omega
        rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg]
        exact inv_anti₀ (zpow_pos hcomb.pos_L _)
          ((zpow_le_zpow_right₀ hcomb.one_le_L hexp).trans hpow)
    calc ∑ k ∈ S₁, (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹
        ≤ ∑ _k ∈ S₁, L ^ (-2 : ℤ) := Finset.sum_le_sum hterm1
      _ = (S₁.card : ℝ) * L ^ (-2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * L ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS₁_card)
          (zpow_nonneg hcomb.pos_L.le _)
      _ = L ^ (-2 : ℤ) := one_mul _
  have hterm_le : ∀ k : Fin q,
      |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) ≤
        B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ := fun k ↦ by
    have hslice := hs.slice (Nat.succ_pos k.1) (Fin.is_le k.succ)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hx_abs (s k.succ)) (inv_nonneg.mpr (hcomb.b_pos hslice).le)
  have hle_two : ∑ k : Fin q,
        |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) ≤
      B * (L ^ (-2 : ℤ) + L ^ (-1 - 3 * (M : ℤ))) := by
    have hsplit : ∑ k : Fin q,
          |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)) ≤
        ∑ k ∈ S₁, B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ +
          ∑ k ∈ S, B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ := by
      calc ∑ k : Fin q,
            |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))
          ≤ ∑ k : Fin q,
              ((if k ∈ S₁ then B *
                  (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ else 0) +
               (if k ∈ S then B *
                  (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ else 0)) :=
            Finset.sum_le_sum fun k _ ↦ by
              by_cases hk1 : k ∈ S₁
              · have hkS : k ∉ S := by
                  simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 ⊢; omega
                simpa only [hk1, hkS, ↓reduceIte, add_zero] using hterm_le k
              · by_cases hkS : k ∈ S
                · simpa only [hk1, hkS, ↓reduceIte, zero_add] using hterm_le k
                · have hleM : p + k.succ.1 ≤ M := by
                    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hkS
                    omega
                  have hnei : p + k.succ.1 ≠ i := by
                    simpa only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] using hk1
                  simp only [hx_zero hleM hnei (hs_pt k.succ), abs_zero, zero_div,
                    hk1, hkS, ↓reduceIte, add_zero, le_rfl]
        _ = ∑ k ∈ S₁, B * (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ +
              ∑ k ∈ S, B *
                (b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ)))⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]; simp
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at hsplit
    exact hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add hS₁_sum hS_lt.le) hB_pos.le)
  have hL_bound : L ^ (-2 : ℤ) + L ^ (-1 - 3 * (M : ℤ)) < 1 := by
    have hL_2 : L ^ (-2 : ℤ) < 1 / 81 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
      have hpow2 : (81 : ℝ) < L ^ 2 := by have h9 := hcomb.nine_lt_L; rw [pow_two]; nlinarith
      exact (inv_lt_inv₀ (pow_pos hcomb.pos_L 2) (by norm_num)).mpr hpow2
    have hL_tail : L ^ (-1 - 3 * (M : ℤ)) < 1 / 9 := by
      have hle := zpow_le_zpow_right₀ hcomb.one_le_L (by omega : (-1 - 3 * (M : ℤ) : ℤ) ≤ -1)
      have hL1 : L ^ (-1 : ℤ) < 1 / 9 := by
        rw [zpow_neg_one, one_div]
        exact (inv_lt_inv₀ hcomb.pos_L (by norm_num)).mpr hcomb.nine_lt_L
      exact hle.trans_lt hL1
    linarith
  have hmul1 : B * (L ^ (-2 : ℤ) + L ^ (-1 - 3 * (M : ℤ))) ≤ 1 * 1 :=
    mul_le_mul hB_le hL_bound.le
      (add_nonneg (zpow_nonneg hcomb.pos_L.le _) (zpow_nonneg hcomb.pos_L.le _)) zero_le_one
  rw [rhoTupleFun_def, hx0, abs_zero, mul_zero, zero_add]; linarith

/-- For `t ∈ ptOrbitClosure G (t₀ i)`, the scaled point evaluation
`lam i • evalRenormed _ _ t` has unit dual norm. -/
theorem norm_smul_evalRenormed_of_mem_ptOrbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (hG' : Dense (G' : Set G))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i : ℕ} {t : X} (ht : t ∈ ptOrbitClosure G (t₀ i)) :
    ‖lam i • evalRenormed (tripleNorm hcomb hlam_nn) hN t‖ = 1 := by
  have hlam_ge : ∀ j : ℕ, 1 ≤ lam j := ge_one_of_antitone_tendsto_one hlam_anti hlam_tend
  have hlam_i_pos : 0 < lam i := lt_of_lt_of_le zero_lt_one (hlam_ge i)
  have hinv_pos : 0 < (lam i)⁻¹ := inv_pos.mpr hlam_i_pos
  have hinv_le_one : (lam i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hlam_ge i)
  let φ : StrongDual ℝ (RenormedLattice (tripleNorm hcomb hlam_nn) hN) :=
    lam i • evalRenormed (tripleNorm hcomb hlam_nn) hN t
  refine le_antisymm ?_ (one_le_norm_of_forall_pos φ fun ε hε ↦ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun y ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    simp only [φ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, evalRenormed_apply,
      abs_mul, abs_of_nonneg (hlam_nn i), RenormedLattice.norm_eq]
    exact lam_mul_abs_le_tripleNorm hcomb hlam_nn hG' ht y.val
  · obtain ⟨M, hiM, hM_lt⟩ := exists_nat_lam_add_zpow_lt hcomb.nine_lt_L hlam_tend i hε
    have htail_lt_eps : L ^ (-1 - 3 * (M : ℤ)) < ε := by linarith [hlam_ge M]
    let F : Set X := ⋃ j ∈ (Finset.range (M + 1)).erase i, ptOrbitClosure G (t₀ j)
    have hF_closed : IsClosed F :=
      isClosed_biUnion_finset fun j _ ↦ isClosed_ptOrbitClosure G (t₀ j)
    have ht_not_F : t ∉ F := by
      simp only [F, Set.mem_iUnion, Finset.mem_erase, Finset.mem_range, exists_prop]
      rintro ⟨j, ⟨hji, _⟩, htj⟩; exact (Set.disjoint_left.mp (hdisj hji.symm)) ht htj
    obtain ⟨u, hut, hu_zero, hu_Icc⟩ :=
      ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hF_closed.isOpen_compl ht_not_F
    let x : C₀(X, ℝ) := (lam i)⁻¹ • u
    have hx_bounds : ∀ z : X, 0 ≤ x z ∧ x z ≤ (lam i)⁻¹ := fun z ↦ by
      simp only [x, smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hinv_pos.le (hu_Icc z).1, mul_le_of_le_one_right hinv_pos.le (hu_Icc z).2⟩
    have hx_abs : ∀ z : X, |x z| ≤ (lam i)⁻¹ := fun z ↦ by
      rw [abs_of_nonneg (hx_bounds z).1]; exact (hx_bounds z).2
    have hx_zero : ∀ {j : ℕ} {z : X}, j ≤ M → j ≠ i → z ∈ ptOrbitClosure G (t₀ j) → x z = 0 :=
      fun {j z} hjM hji hz ↦ by
        have hzF : z ∈ F := Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_range.mpr
          (Nat.lt_succ_of_le hjM)⟩) hz
        simp only [x, smul_apply, smul_eq_mul, hu_zero z (not_notMem.mpr hzF), mul_zero]
    refine ⟨RenormedLattice.ofVal x, ?_, ?_⟩
    · rw [RenormedLattice.norm_eq, tripleNorm_le_iff]
      intro p q s hs
      have hs_pt : ∀ r : Fin (q + 1), s r ∈ ptOrbitClosure G (t₀ (p + r.1)) := fun r ↦
        gPrimeOrbit_subset_ptOrbitClosure G' _ (((isNTuple_iff G' t₀ p q s).mp hs).2 r)
      rcases le_or_gt M p with hMp | hpM
      · rw [rhoTupleFun_def]
        have hsum_lt := sum_rho_tail_lt hcomb hs M hinv_pos hx_abs fun k hk ↦ by
          have := k.succ.isLt; simp only [Fin.val_succ] at hk; omega
        have hlam_p : lam p * |x (s 0)| ≤ lam M * (lam i)⁻¹ :=
          mul_le_mul (hlam_anti hMp) (hx_abs (s 0)) (abs_nonneg _) (hlam_nn M)
        have hsum_nn : 0 ≤ lam M + L ^ (-1 - 3 * (M : ℤ)) :=
          add_nonneg (hlam_nn M) (zpow_nonneg hcomb.pos_L.le _)
        calc lam p * |x (s 0)| + ∑ k : Fin q,
                |x (s k.succ)| / b p (tupleSlice s 0 k.succ.1 (Nat.zero_le _) (Fin.is_le k.succ))
            ≤ (lam i)⁻¹ * (lam M + L ^ (-1 - 3 * (M : ℤ))) := by linarith
          _ ≤ 1 * (1 + ε) := mul_le_mul hinv_le_one hM_lt.le hsum_nn zero_le_one
          _ = 1 + ε := one_mul _
      · rcases lt_trichotomy p i with hpi | hpi_eq | hip
        · exact rho_lt_case_lt_i hcomb hiM hpM hpi hs hs_pt hinv_pos hinv_le_one hx_abs hx_zero hε
        · subst p
          rw [rhoTupleFun_def]
          have hsum_lt := sum_rho_tail_lt hcomb hs M hinv_pos hx_abs fun k hk ↦
            hx_zero hk (by simp only [Fin.val_succ]; omega) (hs_pt k.succ)
          have h0_le : lam i * |x (s 0)| ≤ 1 := by
            calc lam i * |x (s 0)| ≤ lam i * (lam i)⁻¹ :=
                  mul_le_mul_of_nonneg_left (hx_abs (s 0)) (hlam_nn i)
              _ = 1 := mul_inv_cancel₀ hlam_i_pos.ne'
          have htail1 : (lam i)⁻¹ * L ^ (-1 - 3 * (M : ℤ)) ≤ 1 * ε :=
            mul_le_mul hinv_le_one htail_lt_eps.le (zpow_nonneg hcomb.pos_L.le _) zero_le_one
          linarith
        · rw [rhoTupleFun_def]
          have hx0 : x (s 0) = 0 := hx_zero hpM.le hip.ne' (by simpa using hs_pt 0)
          have hsum_lt := sum_rho_tail_lt hcomb hs M hinv_pos hx_abs fun k hk ↦
            hx_zero hk (by simp only [Fin.val_succ]; omega) (hs_pt k.succ)
          have htail1 : (lam i)⁻¹ * L ^ (-1 - 3 * (M : ℤ)) ≤ 1 * ε :=
            mul_le_mul hinv_le_one htail_lt_eps.le (zpow_nonneg hcomb.pos_L.le _) zero_le_one
          rw [hx0, abs_zero, mul_zero, zero_add]; linarith
    · simp only [φ, smul_eq_mul, evalRenormed_apply, x, smul_apply, hut, mul_one,
        mul_inv_cancel₀ hlam_i_pos.ne', abs_one, le_rfl]

/-- For `t ∉ ⋃ i, ptOrbitClosure G (t₀ i)`, the point evaluation `evalRenormed _ _ t` has unit
dual norm. -/
theorem norm_evalRenormed_of_notMem_ptOrbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (ht₀ : DenseRange t₀) {t : X}
    (ht : ∀ i : ℕ, t ∉ ptOrbitClosure G (t₀ i)) :
    ‖evalRenormed (tripleNorm hcomb hlam_nn) hN t‖ = 1 := by
  have hlam_ge : ∀ j : ℕ, 1 ≤ lam j := ge_one_of_antitone_tendsto_one hlam_anti hlam_tend
  refine le_antisymm
    (norm_evalRenormed_le_one (norm_le_tripleNorm hcomb hlam_nn hlam_ge ht₀) t)
    (one_le_norm_of_forall_pos _ fun ε hε ↦ ?_)
  obtain ⟨M, -, hM_lt⟩ := exists_nat_lam_add_zpow_lt hcomb.nine_lt_L hlam_tend 0 hε
  have htail_lt_eps : L ^ (-1 - 3 * (M : ℤ)) < ε := by linarith [hlam_ge M]
  let F : Set X := ⋃ j ∈ Finset.range (M + 1), ptOrbitClosure G (t₀ j)
  have hF_closed : IsClosed F :=
    isClosed_biUnion_finset fun j _ ↦ isClosed_ptOrbitClosure G (t₀ j)
  have ht_not_F : t ∉ F := by
    simp only [F, Set.mem_iUnion, Finset.mem_range, exists_prop]
    rintro ⟨j, _, htj⟩; exact ht j htj
  obtain ⟨x, hxt, hx_zero, hx_Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hF_closed.isOpen_compl ht_not_F
  have hx_abs : ∀ z : X, |x z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (hx_Icc z).1]; exact (hx_Icc z).2
  have hx_zero_le : ∀ {j : ℕ} {z : X}, j ≤ M → z ∈ ptOrbitClosure G (t₀ j) → x z = 0 :=
    fun {j z} hjM hz ↦
      hx_zero z (not_notMem.mpr (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hjM)) hz))
  refine ⟨RenormedLattice.ofVal x, ?_, ?_⟩
  · rw [RenormedLattice.norm_eq, tripleNorm_le_iff]
    intro p q s hs
    have hs_pt : ∀ r : Fin (q + 1), s r ∈ ptOrbitClosure G (t₀ (p + r.1)) := fun r ↦
      gPrimeOrbit_subset_ptOrbitClosure G' _ (((isNTuple_iff G' t₀ p q s).mp hs).2 r)
    rw [rhoTupleFun_def]
    rcases le_or_gt M p with hMp | hpM
    · have hsum_lt := sum_rho_tail_lt hcomb hs M zero_lt_one hx_abs fun k hk ↦ by
        have := k.succ.isLt; simp only [Fin.val_succ] at hk; omega
      have hlam_p : lam p * |x (s 0)| ≤ lam M := by
        calc lam p * |x (s 0)| ≤ lam M * 1 :=
              mul_le_mul (hlam_anti hMp) (hx_abs (s 0)) (abs_nonneg _) (hlam_nn M)
          _ = lam M := mul_one _
      linarith
    · have hx0 : x (s 0) = 0 := hx_zero_le hpM.le (by simpa using hs_pt 0)
      have hsum_lt := sum_rho_tail_lt hcomb hs M zero_lt_one hx_abs fun k hk ↦
        hx_zero_le hk (hs_pt k.succ)
      rw [hx0, abs_zero, mul_zero, zero_add]; linarith
  · simp only [evalRenormed_apply, hxt, abs_one, le_rfl]

/-- For `t ∈ ptOrbitClosure G (t₀ i)`, the dual norm of `evalRenormed _ _ t` is `(lam i)⁻¹`. -/
theorem norm_evalRenormed_mem_ptOrbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}
    (hcomb : IsCombinatorialMap G G' t₀ C lam L b c) (hlam_nn : ∀ j : ℕ, 0 ≤ lam j)
    {hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)} (hlam_anti : Antitone lam)
    (hlam_tend : Tendsto lam atTop (𝓝 1)) (hG' : Dense (G' : Set G))
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i : ℕ} {t : X} (ht : t ∈ ptOrbitClosure G (t₀ i)) :
    ‖evalRenormed (tripleNorm hcomb hlam_nn) hN t‖ = (lam i)⁻¹ := by
  have h1 := norm_smul_evalRenormed_of_mem_ptOrbitClosure hcomb hlam_nn (hN := hN) hlam_anti
    hlam_tend hG' hdisj ht
  have hlam_pos : 0 < lam i :=
    lt_of_lt_of_le zero_lt_one (ge_one_of_antitone_tendsto_one hlam_anti hlam_tend i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos] at h1
  exact eq_inv_of_mul_eq_one_right h1

end UnitAtomNorms

end Papers.arxiv_2405_11148

end
