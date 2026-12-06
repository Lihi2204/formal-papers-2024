module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A note about the discrete
   Riesz potential on $\mathbb{Z}^n$", arXiv:2407.15262, https://arxiv.org/abs/2407.15262.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHardySpace.Atoms
public import PaperLib.Analysis.DiscreteHardySpace.RieszPotential
public import PaperLib.Optimization.HighOrder.Taylor

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.MeanInequalities

/-!
# Uniform $\ell^q(\mathbb{Z}^n)$ Estimate for the Discrete Riesz Potential on Atoms

Complete formalization (under standard Lean axioms) of the uniform $\ell^q(\mathbb{Z}^n)$ bound
for the discrete Riesz potential $I_\alpha$ evaluated on arbitrary $(p, \infty, d_p)$-atoms on
$\mathbb{Z}^n$, where $0 < \alpha < n$, $0 < p \le 1$, $d_p = \lfloor n(p^{-1} - 1)\rfloor$,
and $q^{-1} = p^{-1} - \alpha / n$:

1. **Dilated cube $4\lfloor\sqrt{n}\rfloor Q_{k^0}$ and near/far-field decomposition**:
   `atomDilatedRadius`, `atomDilatedCube`, `card_atomDilatedCube_le`,
   `tsum_rieszPotential_atom_eq_near_add_far`, and
   `tsum_norm_rieszPotential_rpow_eq_near_add_far`.
2. **Near-field estimate**: finite Hölder bound (`sum_nearField_rieszPotential_holder_le`) with
   auxiliary exponents $1 < p_0 < n / \alpha$, $q_0^{-1} = p_0^{-1} - \alpha / n$, combined with
   $\ell^{p_0} \to \ell^{q_0}$ boundedness of $I_\alpha$ and the atomic size condition to yield
   `sum_nearField_rieszPotential_atom_le`.
3. **Multivariate Taylor polynomial $q_N(i, j)$ and moment cancellation**: genuine degree $N - 1$
   Taylor polynomial `rieszKernelTaylorPoly` of $x \mapsto |x - j|^{\alpha - n}$ around $k^0$,
   polynomial degree check `rieszKernelTaylorPoly_isLatticePolyOfDeg`, and moment cancellation
   `rieszPotential_atom_eq_sum_sub_taylorPoly`.
4. **Segment geometry and Taylor Lagrange remainder bounds**: segment separation
   `norm_sub_segment_ge_half`, 1D slice Taylor remainder `exists_segment_taylor_remainder_bound`,
   and cube-width remainder bound `abs_rieszKernel_sub_taylorPoly_le`.
5. **Fractional maximal domination, far-field bounds, and uniform atom bound**: pointwise
   domination (`norm_rieszPotential_atom_farField_le_pow`,
   `norm_rieszPotential_atom_farField_le_fractionalMaximal`), fractional maximal indicator bound
   (`tsum_fractionalMaximal_indCube_rpow_le`), far-field bounds
   (`tsum_farField_rieszPotential_atom_le_fractionalMaximal`,
   `sum_farField_rieszPotential_atom_le`), uniform $\ell^q(\mathbb{Z}^n)$ atom estimate
   `eLpNorm_discreteRieszPotential_atom_le`, and non-vacuity witness
   `exists_nonzero_atom_two_eLpNorm_discreteRieszPotential_le`.

## Main declarations

* `Papers.arxiv_2407_15262.atomDilatedRadius`, `Papers.arxiv_2407_15262.atomDilatedCube`,
  `Papers.arxiv_2407_15262.card_atomDilatedCube_le`,
  `Papers.arxiv_2407_15262.tsum_rieszPotential_atom_eq_near_add_far`,
  `Papers.arxiv_2407_15262.tsum_norm_rieszPotential_rpow_eq_near_add_far`.
* `Papers.arxiv_2407_15262.sum_nearField_rieszPotential_holder_le`,
  `Papers.arxiv_2407_15262.sum_nearField_rieszPotential_atom_le`.
* `Papers.arxiv_2407_15262.rieszKernelTaylorPoly`,
  `Papers.arxiv_2407_15262.rieszKernelTaylorPoly_isLatticePolyOfDeg`,
  `Papers.arxiv_2407_15262.rieszPotential_atom_eq_sum_sub_taylorPoly`,
  `Papers.arxiv_2407_15262.rieszPotential_atom_eq_sum_sub_taylorPoly_of_notMem_dilated`.
* `Papers.arxiv_2407_15262.norm_sub_segment_ge_half`,
  `Papers.arxiv_2407_15262.exists_segment_taylor_remainder_bound`,
  `Papers.arxiv_2407_15262.abs_rieszKernel_sub_taylorPoly_le`.
* `Papers.arxiv_2407_15262.norm_rieszPotential_atom_farField_le_pow`,
  `Papers.arxiv_2407_15262.norm_rieszPotential_atom_farField_le_fractionalMaximal`,
  `Papers.arxiv_2407_15262.tsum_farField_rieszPotential_atom_le_fractionalMaximal`,
  `Papers.arxiv_2407_15262.tsum_fractionalMaximal_indCube_rpow_le`,
  `Papers.arxiv_2407_15262.sum_farField_rieszPotential_atom_le`,
  `Papers.arxiv_2407_15262.summable_norm_rieszPotential_atom_rpow`,
  `Papers.arxiv_2407_15262.eLpNorm_discreteRieszPotential_atom_le`,
  `Papers.arxiv_2407_15262.exists_nonzero_atom_two_eLpNorm_discreteRieszPotential_le`.

## Source correspondence

* Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$*, `arXiv:2407.15262`,
  `A_note_Riesz_pot_on_Zn.tex`, Section 3, lines 379–443:
  - `\label{sum2}` (lines 384–389): `atomDilatedRadius`, `atomDilatedCube`,
    `tsum_rieszPotential_atom_eq_near_add_far`, `tsum_norm_rieszPotential_rpow_eq_near_add_far`.
  - `\label{estim C}` (lines 390–405): `card_atomDilatedCube_le`,
    `sum_nearField_rieszPotential_holder_le`, `sum_nearField_rieszPotential_atom_le`.
  - Multivariate Taylor polynomial and moment cancellation (lines 407–412):
    `rieszKernelTaylorPoly`, `rieszKernelTaylorPoly_isLatticePolyOfDeg`,
    `rieszPotential_atom_eq_sum_sub_taylorPoly`,
    `rieszPotential_atom_eq_sum_sub_taylorPoly_of_notMem_dilated`.
  - Taylor remainder and segment estimates (lines 413–420): `norm_sub_segment_ge_half`,
    `exists_segment_taylor_remainder_bound`, `abs_rieszKernel_sub_taylorPoly_le`.
  - Fractional maximal domination and `\label{cota afuera}`–`\label{cota afuera 3}` (lines
    421–441): `norm_rieszPotential_atom_farField_le_pow`,
    `norm_rieszPotential_atom_farField_le_fractionalMaximal`,
    `tsum_farField_rieszPotential_atom_le_fractionalMaximal`,
    `tsum_fractionalMaximal_indCube_rpow_le`, `sum_farField_rieszPotential_atom_le`.
  - `\label{uniform estimate}` (lines 379–382, 442–443):
    `summable_norm_rieszPotential_atom_rpow`, `eLpNorm_discreteRieszPotential_atom_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15262

open Filter Finset MeasureTheory Optimization Set
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Dilated Cube $4\lfloor\sqrt{n}\rfloor Q_{k^0}$ and Near/Far-Field Decomposition -/

section DilatedCube

/-- Dilation radius $4 \lfloor \sqrt{n} \rfloor m$ separating near-field and far-field lattice
zones around a discrete cube of radius $m$ in $\mathbb{Z}^n$. -/
noncomputable def atomDilatedRadius (n m : ℕ) : ℕ := 4 * Nat.floor (√(n : ℝ)) * m

/-- Unfolding formula for `atomDilatedRadius`. -/
theorem atomDilatedRadius_def (n m : ℕ) :
    atomDilatedRadius n m = 4 * Nat.floor (√(n : ℝ)) * m := by rfl

@[simp] theorem atomDilatedRadius_zero_right (n : ℕ) : atomDilatedRadius n 0 = 0 := by
  simp [atomDilatedRadius_def]

@[simp] theorem atomDilatedRadius_zero_left (m : ℕ) : atomDilatedRadius 0 m = 0 := by
  simp [atomDilatedRadius_def]

private lemma one_le_floor_sqrt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.floor (√(n : ℝ)) :=
  Nat.floor_pos.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

private lemma two_mul_sqrt_mul_le_atomDilatedRadius {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    2 * √(n : ℝ) * (m : ℝ) ≤ (atomDilatedRadius n m : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (Nat.floor (√(n : ℝ)) : ℝ) := by exact_mod_cast one_le_floor_sqrt hn
  have h2 : 2 * √(n : ℝ) ≤ 4 * (Nat.floor (√(n : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (√(n : ℝ))]
  rw [atomDilatedRadius_def]; push_cast
  exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m)

/-- Dilated symmetric discrete cube $4\lfloor\sqrt{n}\rfloor Q_{k^0} =
\prod_{l=1}^n [k^0_l - 4\lfloor\sqrt{n}\rfloor m, k^0_l + 4\lfloor\sqrt{n}\rfloor m]$ on
$\mathbb{Z}^n$. -/
noncomputable def atomDilatedCube {n : ℕ} (k₀ : Fin n → ℤ) (m : ℕ) : Finset (Fin n → ℤ) :=
  discreteSymmCube k₀ (atomDilatedRadius n m)

/-- Unfolding formula for `atomDilatedCube`. -/
theorem atomDilatedCube_def {n : ℕ} (k₀ : Fin n → ℤ) (m : ℕ) :
    atomDilatedCube k₀ m = discreteSymmCube k₀ (atomDilatedRadius n m) := by rfl

@[simp] theorem mem_atomDilatedCube {n : ℕ} {k₀ j : Fin n → ℤ} {m : ℕ} :
    j ∈ atomDilatedCube k₀ m ↔ ∀ l : Fin n, |j l - k₀ l| ≤ (atomDilatedRadius n m : ℤ) := by
  rw [atomDilatedCube_def, mem_discreteSymmCube_iff_abs]

@[simp] theorem card_atomDilatedCube {n : ℕ} (k₀ : Fin n → ℤ) (m : ℕ) :
    (atomDilatedCube k₀ m).card = (2 * atomDilatedRadius n m + 1) ^ n := by
  rw [atomDilatedCube_def, card_discreteSymmCube]

@[simp] theorem atomDilatedCube_zero {n : ℕ} (k₀ : Fin n → ℤ) :
    atomDilatedCube k₀ 0 = {k₀} := by
  rw [atomDilatedCube_def, atomDilatedRadius_zero_right, discreteSymmCube_zero]

/-- For $n \ge 1$, the base cube $Q_{k^0}$ is contained in $4\lfloor\sqrt{n}\rfloor Q_{k^0}$. -/
theorem discreteSymmCube_subset_atomDilatedCube {n : ℕ} (hn : 1 ≤ n) (k₀ : Fin n → ℤ) (m : ℕ) :
    discreteSymmCube k₀ m ⊆ atomDilatedCube k₀ m := by
  rw [atomDilatedCube_def, atomDilatedRadius_def]
  have hk := one_le_floor_sqrt hn
  exact discreteSymmCube_mono k₀ (le_mul_of_one_le_left' (by omega))

/-- Uniform cardinality bound $\#(4\lfloor\sqrt{n}\rfloor Q_{k^0}) \le
\left(\frac{8\lfloor\sqrt{n}\rfloor + 1}{2}\right)^n \# Q_{k^0}$ for all $n \ge 1$ and $m \in
\mathbb{N}$. -/
theorem card_atomDilatedCube_le {n : ℕ} (hn : 1 ≤ n) (k₀ : Fin n → ℤ) (m : ℕ) :
    ((atomDilatedCube k₀ m).card : ℝ) ≤
      ((8 * (Nat.floor (√(n : ℝ)) : ℝ) + 1) / 2) ^ n * ((discreteSymmCube k₀ m).card : ℝ) := by
  rw [card_atomDilatedCube, card_discreteSymmCube, atomDilatedRadius_def]; push_cast
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have hk1 : (1 : ℝ) ≤ (Nat.floor (√(n : ℝ)) : ℝ) := by exact_mod_cast one_le_floor_sqrt hn
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Extended-norm decomposition of $\sum_{j \in \mathbb{Z}^n} |(I_\alpha a)(j)|^q$ into near-field
and far-field sums. -/
theorem tsum_rieszPotential_atom_eq_near_add_far {n : ℕ} (α q : ℝ) (k₀ : Fin n → ℤ) (m : ℕ)
    (a : (Fin n → ℤ) → ℂ) :
    ∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ₑ ^ q =
      (∑ j ∈ atomDilatedCube k₀ m, ‖discreteRieszPotential α a j‖ₑ ^ q) +
        ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
          ‖discreteRieszPotential α a j.1‖ₑ ^ q := by
  rw [← sum_add_tsum_compl (atomDilatedCube k₀ m)]; rfl

/-- Real-valued decomposition of $\sum_{j \in \mathbb{Z}^n} \|(I_\alpha a)(j)\|^q$ into near-field
and far-field terms whenever $j \mapsto \|(I_\alpha a)(j)\|^q$ is summable. -/
theorem tsum_norm_rieszPotential_rpow_eq_near_add_far {n : ℕ} (α q : ℝ) (k₀ : Fin n → ℤ) (m : ℕ)
    (a : (Fin n → ℤ) → ℂ)
    (hsumm : Summable fun j : Fin n → ℤ ↦ ‖discreteRieszPotential α a j‖ ^ q) :
    ∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q =
      (∑ j ∈ atomDilatedCube k₀ m, ‖discreteRieszPotential α a j‖ ^ q) +
        ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
          ‖discreteRieszPotential α a j.1‖ ^ q := by
  rw [← hsumm.sum_add_tsum_compl (s := atomDilatedCube k₀ m)]; rfl

end DilatedCube

/-! ### 2. Near-Field Estimate via Hölder and $\ell^{p_0} \to \ell^{q_0}$ Boundedness -/

section NearField

private lemma one_le_dim_of_alpha {n : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαn : α < (n : ℝ)) : 1 ≤ n :=
  Nat.succ_le_of_lt (Nat.cast_pos.mp (hα₀.trans hαn))

private lemma rpow_pos_of_sobolev {n : ℕ} {α p q : ℝ} (hα₀ : 0 < α) (hαn : α < (n : ℝ))
    (hp₀ : 0 < p) (hpα : p < (n : ℝ) / α) (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) : 0 < q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  refine inv_pos.mp ?_
  rw [hpq, sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀]
  linarith [(lt_div_iff₀ hα₀).mp hpα]

private lemma ofReal_rpow_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x ^ y = ENNReal.ofReal (x ^ y) :=
  ENNReal.ofReal_rpow_of_nonneg hx hy

private lemma summable_rpow_of_tsum_ofReal_lt_top {ι : Type*} {r : ℝ} (hr : 0 < r)
    {g : ι → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hlt : ∑' j : ι, ENNReal.ofReal (g j) ^ r < ⊤) :
    Summable (fun j : ι ↦ g j ^ r) ∧
      ENNReal.ofReal (∑' j : ι, g j ^ r) = ∑' j : ι, ENNReal.ofReal (g j) ^ r := by
  have hsumm : Summable fun j : ι ↦ g j ^ r := by
    refine summable_of_sum_le (c := (∑' j : ι, ENNReal.ofReal (g j) ^ r).toReal)
      (fun j ↦ Real.rpow_nonneg (hg j) _) fun s ↦ ?_
    have hs : ENNReal.ofReal (∑ j ∈ s, g j ^ r) ≤ ∑' j : ι, ENNReal.ofReal (g j) ^ r := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (hg j) _]
      exact (Finset.sum_congr rfl fun j _ ↦ (ofReal_rpow_eq (hg j) hr.le).symm).trans_le
        (sum_le_tsum s)
    have htr := ENNReal.toReal_mono hlt.ne hs
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hg j) _)] at htr
  refine ⟨hsumm, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (hg j) _) hsumm]
  exact tsum_congr fun j ↦ (ofReal_rpow_eq (hg j) hr.le).symm

private lemma tsum_enorm_lt_top_of_eLpNorm {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : (Fin n → ℤ) → ℂ} (hf : eLpNorm f (ENNReal.ofReal r) Measure.count < ⊤) :
    ∑' j : Fin n → ℤ, ENNReal.ofReal ‖f j‖ ^ r < ⊤ := by
  rw [eLpNorm_ofReal_count_eq_tsum hr] at hf
  simp_rw [ofReal_norm]
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr)] at hf
  exact lt_irrefl ⊤ hf

/-- Hölder near-field estimate: for $1 \le n$, $0 < q < q_0$, and summable
$\|(I_\alpha a)(j)\|^{q_0}$,
$$\sum_{j \in 4\lfloor\sqrt{n}\rfloor Q_{k^0}} \|(I_\alpha a)(j)\|^q \le
  \left(\frac{8\lfloor\sqrt{n}\rfloor + 1}{2}\right)^{n(q_0 - q)/q_0}
  \left(\sum_{j \in \mathbb{Z}^n} \|(I_\alpha a)(j)\|^{q_0}\right)^{q/q_0}
  (\# Q_{k^0})^{(q_0 - q)/q_0}.$$ -/
theorem sum_nearField_rieszPotential_holder_le {n : ℕ} (hn : 1 ≤ n) {α q q₀ : ℝ}
    (hq_pos : 0 < q) (hqq₀ : q < q₀) (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ)
    (hsumm : Summable fun j : Fin n → ℤ ↦ ‖discreteRieszPotential α a j‖ ^ q₀) :
    ∑ j ∈ atomDilatedCube k₀ m, ‖discreteRieszPotential α a j‖ ^ q ≤
      ((8 * (Nat.floor (√(n : ℝ)) : ℝ) + 1) / 2) ^ ((n : ℝ) * (q₀ - q) / q₀) *
        (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q₀) ^ (q / q₀) *
        ((discreteSymmCube k₀ m).card : ℝ) ^ ((q₀ - q) / q₀) := by
  have hq₀ : 0 < q₀ := hq_pos.trans hqq₀
  have hsub_pos : 0 < q₀ - q := sub_pos.mpr hqq₀
  have hconj : (q₀ / q).HolderConjugate (q₀ / (q₀ - q)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq_pos).mpr hqq₀, ?_⟩
    field_simp [hq₀.ne', hq_pos.ne', hsub_pos.ne']; ring
  let S := atomDilatedCube k₀ m
  have hholder := Real.inner_le_Lp_mul_Lq S
    (fun j ↦ ‖discreteRieszPotential α a j‖ ^ q) (fun _ ↦ (1 : ℝ)) hconj
  have hterm1 : (∑ j ∈ S, |‖discreteRieszPotential α a j‖ ^ q| ^ (q₀ / q)) ^ (1 / (q₀ / q)) ≤
      (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q₀) ^ (q / q₀) := by
    rw [one_div_div]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
    have heq : ∑ j ∈ S, |‖discreteRieszPotential α a j‖ ^ q| ^ (q₀ / q) =
        ∑ j ∈ S, ‖discreteRieszPotential α a j‖ ^ q₀ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
          show q * (q₀ / q) = q₀ by field_simp [hq_pos.ne']]
    exact heq.trans_le (hsumm.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hterm2 : (∑ _j ∈ S, |(1 : ℝ)| ^ (q₀ / (q₀ - q))) ^ (1 / (q₀ / (q₀ - q))) ≤
      ((8 * (Nat.floor (√(n : ℝ)) : ℝ) + 1) / 2) ^ ((n : ℝ) * (q₀ - q) / q₀) *
        ((discreteSymmCube k₀ m).card : ℝ) ^ ((q₀ - q) / q₀) := by
    rw [one_div_div, show ∑ _j ∈ S, |(1 : ℝ)| ^ (q₀ / (q₀ - q)) = (S.card : ℝ) by simp]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (card_atomDilatedCube_le hn k₀ m)
      (div_nonneg hsub_pos.le hq₀.le)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast _ n,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  calc
    ∑ j ∈ S, ‖discreteRieszPotential α a j‖ ^ q
      = ∑ j ∈ S, (‖discreteRieszPotential α a j‖ ^ q) * 1 := by simp
    _ ≤ (∑ j ∈ S, |‖discreteRieszPotential α a j‖ ^ q| ^ (q₀ / q)) ^ (1 / (q₀ / q)) *
          (∑ _j ∈ S, |(1 : ℝ)| ^ (q₀ / (q₀ - q))) ^ (1 / (q₀ / (q₀ - q))) := hholder
    _ ≤ (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q₀) ^ (q / q₀) *
          (((8 * (Nat.floor (√(n : ℝ)) : ℝ) + 1) / 2) ^ ((n : ℝ) * (q₀ - q) / q₀) *
            ((discreteSymmCube k₀ m).card : ℝ) ^ ((q₀ - q) / q₀)) :=
        mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform near-field bound for the discrete Riesz potential over all $(p, \infty, d_p)$-atoms:
for $0 < \alpha < n$, $0 < p \le 1$, and $q^{-1} = p^{-1} - \alpha / n$, there exists $C > 0$
independent of $k_0$, $m$, and $a$ such that
$\sum_{j \in 4\lfloor\sqrt{n}\rfloor Q_{k^0}} \|(I_\alpha a)(j)\|^q \le C$. -/
theorem sum_nearField_rieszPotential_atom_le {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a →
        ∑ j ∈ atomDilatedCube k₀ m, ‖discreteRieszPotential α a j‖ ^ q ≤ C := by
  have hn : 1 ≤ n := one_le_dim_of_alpha hα₀ hαn
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hnα_gt1 : 1 < (n : ℝ) / α := (one_lt_div hα₀).mpr hαn
  let p₀ : ℝ := (1 + (n : ℝ) / α) / 2
  have hp₀_gt1 : 1 < p₀ := by dsimp [p₀]; linarith
  have hp₀_lt : p₀ < (n : ℝ) / α := by dsimp [p₀]; linarith
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀_gt1
  let q₀ : ℝ := (p₀⁻¹ - α / (n : ℝ))⁻¹
  have hq₀_pos : 0 < q₀ := inv_pos.mpr <| by
    rw [sub_pos, inv_eq_one_div, div_lt_div_iff₀ hn_pos hp₀_pos]
    linarith [(lt_div_iff₀ hα₀).mp hp₀_lt]
  have hpq₀ : q₀⁻¹ = p₀⁻¹ - α / (n : ℝ) := inv_inv _
  have hq_pos : 0 < q := rpow_pos_of_sobolev hα₀ hαn hp₀ (hp₁.trans_lt hnα_gt1) hpq
  have hqq₀ : q < q₀ := (inv_lt_inv₀ hq₀_pos hq_pos).mp <| by
    rw [hpq₀, hpq]; linarith [inv_strictAnti₀ hp₀ (hp₁.trans_lt hp₀_gt1)]
  obtain ⟨C₁, hC₁_pos, hRiesz⟩ :=
    eLpNorm_discreteRieszPotential_le hn hα₀ hαn hp₀_gt1 hp₀_lt hpq₀
  let K_dil : ℝ := ((8 * (Nat.floor (√(n : ℝ)) : ℝ) + 1) / 2) ^ ((n : ℝ) * (q₀ - q) / q₀)
  refine ⟨K_dil * C₁ ^ q, mul_pos (by positivity) (Real.rpow_pos_of_pos hC₁_pos q),
    fun k₀ m a ha ↦ ?_⟩
  let cardQ : ℝ := ((discreteSymmCube k₀ m).card : ℝ)
  have hcard_pos : 0 < cardQ := Nat.cast_pos.mpr (discreteSymmCube_nonempty k₀ m).card_pos
  have ha_lp : eLpNorm a (ENNReal.ofReal p₀) Measure.count ≤
      ENNReal.ofReal (cardQ ^ (1 / p₀ - 1 / p)) := by
    rw [eLpNorm_ofReal_count_eq_tsum hp₀_pos]
    have hsum_eq : ∑' j : Fin n → ℤ, ‖a j‖ₑ ^ p₀ =
        ENNReal.ofReal (∑' j : Fin n → ℤ, ‖a j‖ ^ p₀) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (ha.summable_norm_rpow hp₀_pos.ne')]
      exact tsum_congr fun j ↦ by rw [← ofReal_rpow_eq (norm_nonneg _) hp₀_pos.le, ofReal_norm]
    rw [hsum_eq, ofReal_rpow_eq (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_nonneg.mpr hp₀_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ha.tsum_norm_rpow_le hp₀_pos) (one_div_nonneg.mpr hp₀_pos.le)).trans_eq ?_
    rw [← Real.rpow_mul hcard_pos.le]
    congr 1; field_simp [hp₀_pos.ne', hp₀.ne']
  have hIa_fin : eLpNorm (discreteRieszPotential α a) (ENNReal.ofReal q₀) Measure.count < ⊤ :=
    (hRiesz a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ha_lp.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨hsumm_q₀, hofReal_q₀⟩ := summable_rpow_of_tsum_ofReal_lt_top hq₀_pos
    (fun j ↦ norm_nonneg (discreteRieszPotential α a j))
    (tsum_enorm_lt_top_of_eLpNorm hq₀_pos hIa_fin)
  have hbound_q₀ : (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q₀) ^ (q / q₀) ≤
      C₁ ^ q * cardQ ^ (q / p₀ - q / p) := by
    have h1 := (hRiesz a).trans (mul_le_mul_right ha_lp (ENNReal.ofReal C₁))
    rw [← ENNReal.ofReal_mul hC₁_pos.le, eLpNorm_ofReal_count_eq_tsum hq₀_pos] at h1
    simp_rw [← ofReal_norm (discreteRieszPotential α a _)] at h1
    rw [← hofReal_q₀, ofReal_rpow_eq (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (one_div_nonneg.mpr hq₀_pos.le)] at h1
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hrpow := Real.rpow_le_rpow (by positivity) hreal hq_pos.le
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_eq_div, Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hcard_pos.le _),
      ← Real.rpow_mul hcard_pos.le] at hrpow
    exact hrpow.trans_eq (by congr 2; field_simp [hp₀_pos.ne', hp₀.ne'])
  have hexp_zero : (q / p₀ - q / p) + (q₀ - q) / q₀ = 0 := by
    have hmul := congrArg (q * ·) (show p₀⁻¹ - p⁻¹ = q₀⁻¹ - q⁻¹ by rw [hpq₀, hpq]; ring)
    rw [mul_sub, mul_sub, mul_inv_cancel₀ hq_pos.ne', ← div_eq_mul_inv, ← div_eq_mul_inv,
      ← div_eq_mul_inv] at hmul
    linarith [show (q₀ - q) / q₀ = 1 - q / q₀ by rw [sub_div, div_self hq₀_pos.ne']]
  calc
    ∑ j ∈ atomDilatedCube k₀ m, ‖discreteRieszPotential α a j‖ ^ q
      ≤ K_dil * (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q₀) ^ (q / q₀) *
          cardQ ^ ((q₀ - q) / q₀) :=
        sum_nearField_rieszPotential_holder_le hn hq_pos hqq₀ k₀ m a hsumm_q₀
    _ ≤ K_dil * (C₁ ^ q * cardQ ^ (q / p₀ - q / p)) * cardQ ^ ((q₀ - q) / q₀) := by gcongr
    _ = K_dil * C₁ ^ q * (cardQ ^ (q / p₀ - q / p) * cardQ ^ ((q₀ - q) / q₀)) := by ring
    _ = K_dil * C₁ ^ q := by rw [← Real.rpow_add hcard_pos, hexp_zero, Real.rpow_zero, mul_one]

end NearField

/-! ### 3. Multivariate Taylor Polynomial $q_N(i, j)$ and Moment Cancellation -/

section TaylorMomentCancellation

/-- Degree $N - 1$ multivariate Taylor polynomial $q_N(i, j)$ of the Riesz kernel function
$x \mapsto \|x - j\|^{\alpha - n}$ expanded around $k_0$ and evaluated at $i$. -/
noncomputable def rieszKernelTaylorPoly {n : ℕ} (α : ℝ) (k₀ : Fin n → ℤ) (N : ℕ)
    (i j : Fin n → ℤ) : ℝ :=
  highOrderTaylorPoly
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - latticeToEuclid j‖ ^ (α - (n : ℝ)))
    (N - 1) (latticeToEuclid k₀) (latticeToEuclid i)

/-- Unfolding formula for `rieszKernelTaylorPoly`. -/
theorem rieszKernelTaylorPoly_def {n : ℕ} (α : ℝ) (k₀ : Fin n → ℤ) (N : ℕ) (i j : Fin n → ℤ) :
    rieszKernelTaylorPoly α k₀ N i j =
      highOrderTaylorPoly
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - latticeToEuclid j‖ ^ (α - (n : ℝ)))
        (N - 1) (latticeToEuclid k₀) (latticeToEuclid i) := by rfl

@[simp] theorem rieszKernelTaylorPoly_self {n : ℕ} (α : ℝ) (k₀ : Fin n → ℤ) (N : ℕ)
    (j : Fin n → ℤ) :
    rieszKernelTaylorPoly α k₀ N k₀ j = latticeNorm (k₀ - j) ^ (α - (n : ℝ)) := by
  rw [rieszKernelTaylorPoly_def, highOrderTaylorPoly_self, latticeNorm_eq_norm_latticeToEuclid,
    latticeToEuclid_sub]

/-- For $N \ge 1$, $i \mapsto q_N(i, j)$ is a multivariate lattice polynomial on $\mathbb{Z}^n$
of total degree at most $N - 1$. -/
theorem rieszKernelTaylorPoly_isLatticePolyOfDeg {n : ℕ} (α : ℝ) (k₀ j : Fin n → ℤ)
    {N : ℕ} (hN : 1 ≤ N) :
    IsLatticePolyOfDeg (N - 1) (fun i ↦ (rieszKernelTaylorPoly α k₀ N i j : ℂ)) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x - latticeToEuclid j‖ ^ (α - (n : ℝ))
  have hexp : ∀ i : Fin n → ℤ, rieszKernelTaylorPoly α k₀ N i j =
      ∑ r ∈ Finset.range N, (1 / (r.factorial : ℝ)) *
        ∑ idx : Fin r → Fin n, iteratedPartialDeriv F r idx (latticeToEuclid k₀) *
          ∏ s : Fin r, ((i (idx s) : ℝ) - (k₀ (idx s) : ℝ)) := fun i ↦ by
    rw [rieszKernelTaylorPoly_def, highOrderTaylorPoly_eq_sum_range, Nat.sub_add_cancel hN]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDirectionalDeriv_euclideanSpace_eq_sum]
    exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦
      congrArg _ (Finset.prod_congr rfl fun s _ ↦ by simp))
  simp_rw [hexp]
  refine isLatticePolyOfDeg_ofReal_sum (Finset.range N) fun r hr ↦ ?_
  have hr_le : r ≤ N - 1 := by have := Finset.mem_range.mp hr; omega
  refine isLatticePolyOfDeg_ofReal_smul (1 / (r.factorial : ℝ)) <|
    isLatticePolyOfDeg_ofReal_sum Finset.univ fun idx _ ↦
      isLatticePolyOfDeg_ofReal_smul (iteratedPartialDeriv F r idx (latticeToEuclid k₀)) ?_
  rw [show (fun i : Fin n → ℤ ↦ ((∏ s : Fin r, ((i (idx s) : ℝ) - (k₀ (idx s) : ℝ)) : ℝ) : ℂ)) =
      fun i ↦ ∏ s : Fin r, ((i (idx s) : ℂ) - (k₀ (idx s) : ℂ)) by ext i; simp]
  refine isLatticePolyOfDeg_mono (d₁ := ∑ _s : Fin r, 1) (by simpa using hr_le) ?_
  exact isLatticePolyOfDeg_prod Finset.univ fun s _ ↦
    isLatticePolyOfDeg_sub (IsLatticePolyOfDeg.coord (idx s) le_rfl)
      (IsLatticePolyOfDeg.const (k₀ (idx s) : ℂ))

/-- Moment cancellation identity: for any $(p, \infty, d_p)$-atom $a$ supported in $Q_{k^0}$ and
any $j \notin Q_{k^0}$,
$(I_\alpha a)(j) = \sum_{i \in Q_{k^0}} (|i - j|^{\alpha - n} - q_{d_p + 1}(i, j)) a(i)$. -/
theorem rieszPotential_atom_eq_sum_sub_taylorPoly {n : ℕ} (α : ℝ) {p : ℝ} {k₀ : Fin n → ℤ}
    {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) {j : Fin n → ℤ}
    (hj : j ∉ discreteSymmCube k₀ m) :
    discreteRieszPotential α a j =
      ∑ i ∈ discreteSymmCube k₀ m,
        ((latticeNorm (i - j) ^ (α - (n : ℝ)) -
            rieszKernelTaylorPoly α k₀ (discreteAtomOrder n p + 1) i j : ℝ) : ℂ) * a i := by
  rw [discreteRieszPotential_def,
    tsum_eq_sum (s := discreteSymmCube k₀ m) fun i hi ↦ by simp [ha.eq_zero_of_notMem i hi]]
  have hker : ∑ i ∈ discreteSymmCube k₀ m, (discreteRieszKernel n α (i - j) : ℂ) * a i =
      ∑ i ∈ discreteSymmCube k₀ m, ((latticeNorm (i - j) ^ (α - (n : ℝ)) : ℝ) : ℂ) * a i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : i - j ≠ 0 := sub_ne_zero.mpr fun heq : i = j ↦ hj (heq ▸ hi)
      simp [discreteRieszKernel_def, hij]
  have hdeg := rieszKernelTaylorPoly_isLatticePolyOfDeg α k₀ j
    (N := discreteAtomOrder n p + 1) (by omega)
  rw [Nat.add_sub_cancel] at hdeg
  have hpoly := ha.sum_of_isLatticePolyOfDeg_eq_zero hdeg le_rfl
  rw [hker]; simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, hpoly, sub_zero]

/-- Moment cancellation identity in the far-field region $j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$
for $n \ge 1$. -/
theorem rieszPotential_atom_eq_sum_sub_taylorPoly_of_notMem_dilated {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) {p : ℝ} {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscreteAtom p k₀ m a) {j : Fin n → ℤ} (hj : j ∉ atomDilatedCube k₀ m) :
    discreteRieszPotential α a j =
      ∑ i ∈ discreteSymmCube k₀ m,
        ((latticeNorm (i - j) ^ (α - (n : ℝ)) -
            rieszKernelTaylorPoly α k₀ (discreteAtomOrder n p + 1) i j : ℝ) : ℂ) * a i :=
  rieszPotential_atom_eq_sum_sub_taylorPoly α ha
    fun hmem ↦ hj (discreteSymmCube_subset_atomDilatedCube hn k₀ m hmem)

end TaylorMomentCancellation

/-! ### 4. Segment Geometry, 1D Slice Taylor Expansion, and Remainder Bounds -/

section TaylorRemainder

/-- For $n \ge 1$, $i \in Q_{k^0}$, $j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$, and any
$\xi \in [k^0, i]$, $\|j - \xi\| \ge \|j - k^0\| / 2$ and $\|j - k^0\| \ge 1$. -/
theorem norm_sub_segment_ge_half {n : ℕ} (hn : 1 ≤ n) {k₀ : Fin n → ℤ} {m : ℕ}
    {i j : Fin n → ℤ} (hi : i ∈ discreteSymmCube k₀ m) (hj : j ∉ atomDilatedCube k₀ m)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ segment ℝ (latticeToEuclid k₀) (latticeToEuclid i)) :
    ‖latticeToEuclid j - latticeToEuclid k₀‖ / 2 ≤ ‖latticeToEuclid j - ξ‖ ∧
      1 ≤ ‖latticeToEuclid j - latticeToEuclid k₀‖ := by
  have hj_ne : j - k₀ ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, atomDilatedCube_def] at hj
    exact hj (self_mem_discreteSymmCube k₀ (atomDilatedRadius n m))
  have hjk_ge1 : 1 ≤ ‖latticeToEuclid j - latticeToEuclid k₀‖ := by
    rw [← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
    exact one_le_latticeNorm_of_ne_zero hj_ne
  refine ⟨?_, hjk_ge1⟩
  rw [segment_eq_image'] at hξ
  rcases hξ with ⟨t, ht, rfl⟩
  have hi_norm : ‖latticeToEuclid i - latticeToEuclid k₀‖ ≤ √(n : ℝ) * (m : ℝ) := by
    rw [← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
    exact latticeNorm_le_sqrt_mul_of_forall_abs_le (Nat.cast_nonneg m) fun l ↦ by
      exact_mod_cast (mem_discreteSymmCube_iff_abs.mp hi) l
  have hj_norm : (atomDilatedRadius n m : ℝ) < ‖latticeToEuclid j - latticeToEuclid k₀‖ := by
    rw [mem_atomDilatedCube] at hj; push Not at hj
    obtain ⟨l, hl⟩ := hj
    have hlR : (atomDilatedRadius n m : ℝ) < |((j - k₀) l : ℝ)| := by
      simpa using (show (atomDilatedRadius n m : ℝ) < |(j l : ℝ) - (k₀ l : ℝ)| by
        exact_mod_cast hl)
    rw [← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
    exact hlR.trans_le (abs_coord_le_latticeNorm (j - k₀) l)
  have h2h : 2 * ‖latticeToEuclid i - latticeToEuclid k₀‖ <
      ‖latticeToEuclid j - latticeToEuclid k₀‖ :=
    (by linarith : 2 * ‖latticeToEuclid i - latticeToEuclid k₀‖ ≤ 2 * √(n : ℝ) * (m : ℝ)).trans_lt
      ((two_mul_sqrt_mul_le_atomDilatedRadius hn m).trans_lt hj_norm)
  have hth : ‖t • (latticeToEuclid i - latticeToEuclid k₀)‖ ≤
      ‖latticeToEuclid i - latticeToEuclid k₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hrev := norm_sub_norm_le (latticeToEuclid j - latticeToEuclid k₀)
    (t • (latticeToEuclid i - latticeToEuclid k₀))
  rw [show (latticeToEuclid j - latticeToEuclid k₀) -
      t • (latticeToEuclid i - latticeToEuclid k₀) =
    latticeToEuclid j - (latticeToEuclid k₀ + t • (latticeToEuclid i - latticeToEuclid k₀)) by
      abel] at hrev
  linarith

private lemma rpow_norm_eq_norm_sq_rpow {E : Type*} [SeminormedAddCommGroup E] (w : E) (γ : ℝ) :
    ‖w‖ ^ γ = (‖w‖ ^ 2) ^ (γ / 2) := by
  rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
  congr 1; ring

private lemma contDiffAt_rpow_norm_sub {n : ℕ} (α : ℝ) (y₀ x : EuclideanSpace ℝ (Fin n))
    (hx : x ≠ y₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - y₀‖ ^ (α - (n : ℝ))) x := by
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - y₀‖ ^ (α - (n : ℝ))) =
      fun w ↦ (‖w - y₀‖ ^ 2) ^ ((α - (n : ℝ)) / 2) from
    funext fun w ↦ rpow_norm_eq_norm_sq_rpow (w - y₀) (α - (n : ℝ))]
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - y₀‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact hsq.contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

private lemma iteratedDeriv_comp_line_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y₀ z h : E} (hf : ∀ w : E, w ≠ y₀ → ContDiffAt ℝ (⊤ : ℕ∞) f w) :
    ∀ (r : ℕ) {t : ℝ}, z + t • h ≠ y₀ →
      iteratedDeriv r (fun s : ℝ ↦ f (z + s • h)) t =
        iteratedFDeriv ℝ r f (z + t • h) (fun _ ↦ h)
  | 0, _, _ => by simp
  | r + 1, t, hzt => by
    have hline : Continuous (fun s : ℝ ↦ z + s • h) := by fun_prop
    have hev_ne : ∀ᶠ s in 𝓝 t, z + s • h ≠ y₀ :=
      hline.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hzt)
    have hev_eq : iteratedDeriv r (fun s : ℝ ↦ f (z + s • h)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedFDeriv ℝ r f (z + s • h) (fun _ ↦ h) :=
      hev_ne.mono fun s hs ↦ iteratedDeriv_comp_line_compl hf r hs
    rw [iteratedDeriv_succ, hev_eq.deriv_eq]
    exact ((hf (z + t • h) hzt).of_le (by simp)).deriv_fderiv_add_smul

private lemma taylorWithinEval_comp_line_eq_highOrderTaylorPoly {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {y₀ z x : E}
    (hf : ∀ w : E, w ≠ y₀ → ContDiffAt ℝ (⊤ : ℕ∞) f w) (hz : z ≠ y₀) (p : ℕ) :
    taylorWithinEval (fun s : ℝ ↦ f (z + s • (x - z))) p Set.univ 0 1 =
      highOrderTaylorPoly f p z x := by
  rw [taylor_within_apply, highOrderTaylorPoly_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDerivWithin_univ, sub_zero, one_pow, mul_one, smul_eq_mul, one_div]
  congr 1
  have hz0 : z + (0 : ℝ) • (x - z) ≠ y₀ := by simpa using hz
  simpa [iteratedDirectionalDeriv_def] using iteratedDeriv_comp_line_compl hf r hz0

private noncomputable def quadRpowBasis (β : ℝ) (r k : ℕ) (A B C t : ℝ) : ℝ :=
  (B + C * t) ^ (r - 2 * k) * C ^ k * (A + 2 * B * t + C * t ^ 2) ^ (β - (r : ℝ) + (k : ℝ))

private lemma hasDerivAt_quadRpowBasis_term (β : ℝ) (r k : ℕ) (ck A B C t : ℝ)
    (hck : r < 2 * k → ck = 0) (ht : 0 < A + 2 * B * t + C * t ^ 2) :
    HasDerivAt (fun s ↦ ck * quadRpowBasis β r k A B C s)
      (ck * (2 * (β - (r : ℝ) + (k : ℝ))) * quadRpowBasis β (r + 1) k A B C t +
        ck * ((r - 2 * k : ℕ) : ℝ) * quadRpowBasis β (r + 1) (k + 1) A B C t) t := by
  by_cases hgt : r < 2 * k
  · rw [hck hgt]; simpa using hasDerivAt_const t (0 : ℝ)
  · let γ : ℝ := β - (r : ℝ) + (k : ℝ)
    have hg_deriv : HasDerivAt (fun s ↦ A + 2 * B * s + C * s ^ 2) (2 * (B + C * t)) t := by
      convert (((hasDerivAt_id t).const_mul (2 * B)).const_add A).add
        ((hasDerivAt_pow 2 t).const_mul C) using 1
      · ext s; dsimp
      · push_cast; ring
    have hrpow_deriv := hg_deriv.rpow_const (p := γ) (Or.inl ht.ne')
    have hγ_sub : β - ((r + 1 : ℕ) : ℝ) + (k : ℝ) = γ - 1 := by dsimp [γ]; push_cast; ring
    have hγ_succ : β - ((r + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = γ := by
      dsimp [γ]; push_cast; ring
    rcases Nat.eq_zero_or_pos (r - 2 * k) with ha0 | hapos
    · have ha1 : r + 1 - 2 * k = 1 := by omega
      rw [show (fun s ↦ ck * quadRpowBasis β r k A B C s) =
          fun s ↦ (ck * C ^ k) * (A + 2 * B * s + C * s ^ 2) ^ γ by
        ext s; simp [quadRpowBasis, ha0, γ, mul_assoc]]
      convert hrpow_deriv.const_mul (ck * C ^ k) using 1
      simp only [quadRpowBasis, ha0, ha1, hγ_sub, Nat.cast_zero, mul_zero, pow_one]; ring
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, r - 2 * k = m + 1 := ⟨r - 2 * k - 1, by omega⟩
      have ha1 : r + 1 - 2 * k = m + 2 := by omega
      have ha2 : r + 1 - 2 * (k + 1) = m := by omega
      have hb : HasDerivAt (fun s : ℝ ↦ B + C * s) C t := by
        simpa using ((hasDerivAt_id t).const_mul C).const_add B
      have hlin_deriv : HasDerivAt (fun s ↦ (B + C * s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (B + C * t) ^ m * C) t := by
        convert hb.pow (m + 1) using 1; simp [mul_assoc]
      rw [show (fun s ↦ ck * quadRpowBasis β r k A B C s) =
          fun s ↦ (ck * C ^ k) * ((B + C * s) ^ (m + 1) * (A + 2 * B * s + C * s ^ 2) ^ γ) by
        ext s; simp only [quadRpowBasis, hm, γ]; ring]
      convert (hlin_deriv.mul hrpow_deriv).const_mul (ck * C ^ k) using 1
      simp only [quadRpowBasis, hm, ha1, ha2, hγ_sub, hγ_succ, pow_succ]; ring

private lemma exists_iteratedDeriv_quad_rpow_eq (β : ℝ) :
    ∀ r : ℕ, ∃ c : ℕ → ℝ, (∀ k : ℕ, r < 2 * k → c k = 0) ∧
      ∀ (A B C t : ℝ), 0 < A + 2 * B * t + C * t ^ 2 →
        iteratedDeriv r (fun s ↦ (A + 2 * B * s + C * s ^ 2) ^ β) t =
          ∑ k ∈ Finset.range (r + 1), c k * quadRpowBasis β r k A B C t
  | 0 => ⟨fun k ↦ if k = 0 then 1 else 0,
      fun k hk ↦ by simp only [ite_eq_right_iff]; intro hk0; omega,
      fun A B C t _ ↦ by simp [quadRpowBasis]⟩
  | r + 1 => by
    obtain ⟨c, hc_zero, ih⟩ := exists_iteratedDeriv_quad_rpow_eq β r
    let c' : ℕ → ℝ := fun k ↦
      (if k ≤ r then c k * (2 * (β - (r : ℝ) + (k : ℝ))) else 0) +
        (if 1 ≤ k ∧ k ≤ r + 1 then c (k - 1) * ((r - 2 * (k - 1) : ℕ) : ℝ) else 0)
    refine ⟨c', fun k hk ↦ ?_, fun A B C t ht ↦ ?_⟩
    · dsimp [c']
      have h1 : (if k ≤ r then c k * (2 * (β - (r : ℝ) + (k : ℝ))) else 0) = 0 := by
        split_ifs with hkr; · rw [hc_zero k (by omega), zero_mul]
        · rfl
      have h2 :
          (if 1 ≤ k ∧ k ≤ r + 1 then c (k - 1) * ((r - 2 * (k - 1) : ℕ) : ℝ) else 0) = 0 := by
        split_ifs with hk1
        · by_cases hgt : r < 2 * (k - 1)
          · rw [hc_zero (k - 1) hgt, zero_mul]
          · rw [show r - 2 * (k - 1) = 0 by omega, Nat.cast_zero, mul_zero]
        · rfl
      rw [h1, h2, add_zero]
    · have hcont : Continuous (fun s : ℝ ↦ A + 2 * B * s + C * s ^ 2) := by fun_prop
      have hev_pos : ∀ᶠ s in 𝓝 t, 0 < A + 2 * B * s + C * s ^ 2 :=
        hcont.continuousAt.eventually (Ioi_mem_nhds ht)
      have hev_eq : iteratedDeriv r (fun s ↦ (A + 2 * B * s + C * s ^ 2) ^ β) =ᶠ[𝓝 t]
          fun s ↦ ∑ k ∈ Finset.range (r + 1), c k * quadRpowBasis β r k A B C s :=
        hev_pos.mono fun s hs ↦ ih A B C s hs
      rw [iteratedDeriv_succ, hev_eq.deriv_eq]
      have hsum_deriv :
          HasDerivAt (fun s ↦ ∑ k ∈ Finset.range (r + 1), c k * quadRpowBasis β r k A B C s)
            (∑ k ∈ Finset.range (r + 1),
              (c k * (2 * (β - (r : ℝ) + (k : ℝ))) * quadRpowBasis β (r + 1) k A B C t +
                c k * ((r - 2 * k : ℕ) : ℝ) * quadRpowBasis β (r + 1) (k + 1) A B C t)) t :=
        HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_quadRpowBasis_term β r k (c k) A B C t
          (hc_zero k) ht
      rw [hsum_deriv.deriv, Finset.sum_add_distrib]
      have hleft : ∑ k ∈ Finset.range (r + 1),
            c k * (2 * (β - (r : ℝ) + (k : ℝ))) * quadRpowBasis β (r + 1) k A B C t =
          ∑ k ∈ Finset.range (r + 2),
            (if k ≤ r then c k * (2 * (β - (r : ℝ) + (k : ℝ))) else 0) *
              quadRpowBasis β (r + 1) k A B C t := by
        conv_rhs => rw [Finset.sum_range_succ]
        have hnot : ¬ (r + 1 ≤ r) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
      have hright : ∑ k ∈ Finset.range (r + 1),
            c k * ((r - 2 * k : ℕ) : ℝ) * quadRpowBasis β (r + 1) (k + 1) A B C t =
          ∑ k ∈ Finset.range (r + 2),
            (if 1 ≤ k ∧ k ≤ r + 1 then c (k - 1) * ((r - 2 * (k - 1) : ℕ) : ℝ) else 0) *
              quadRpowBasis β (r + 1) k A B C t := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hkr : k + 1 ≤ r + 1 := by have := Finset.mem_range.mp hk; omega
          simp [hkr]
      rw [hleft, hright, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c']; ring

private lemma exists_abs_iteratedDeriv_line_rpow_le (α : ℝ) (n r : ℕ) :
    ∃ K > (0 : ℝ), ∀ (v₀ h : EuclideanSpace ℝ (Fin n)) (t : ℝ), v₀ + t • h ≠ 0 →
      |iteratedDeriv r (fun s : ℝ ↦ ‖v₀ + s • h‖ ^ (α - (n : ℝ))) t| ≤
        K * ‖h‖ ^ r * ‖v₀ + t • h‖ ^ (α - (n : ℝ) - (r : ℝ)) := by
  let β : ℝ := (α - (n : ℝ)) / 2
  obtain ⟨c, hc_zero, hformula⟩ := exists_iteratedDeriv_quad_rpow_eq β r
  let K : ℝ := (∑ k ∈ Finset.range (r + 1), |c k|) + 1
  have hK_pos : 0 < K := by
    dsimp [K]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (r + 1)) ↦ abs_nonneg (c k)]
  refine ⟨K, hK_pos, fun v₀ h t hvt ↦ ?_⟩
  let A : ℝ := ‖v₀‖ ^ 2; let B : ℝ := ⟪v₀, h⟫; let C : ℝ := ‖h‖ ^ 2
  have hquad_all : ∀ s : ℝ, A + 2 * B * s + C * s ^ 2 = ‖v₀ + s • h‖ ^ 2 := fun s ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    dsimp [A, B, C]; ring
  have hfun : (fun s : ℝ ↦ ‖v₀ + s • h‖ ^ (α - (n : ℝ))) =
      fun s ↦ (A + 2 * B * s + C * s ^ 2) ^ β :=
    funext fun s ↦ by rw [rpow_norm_eq_norm_sq_rpow, hquad_all s]
  have hvt_pos : 0 < ‖v₀ + t • h‖ := norm_pos_iff.mpr hvt
  have hlin_eq : B + C * t = ⟪v₀ + t • h, h⟫ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    dsimp [B, C]; ring
  rw [hfun, hformula A B C t (by rw [hquad_all t]; exact sq_pos_of_pos hvt_pos)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (r + 1),
      |c k * quadRpowBasis β r k A B C t| ≤
        |c k| * (‖h‖ ^ r * ‖v₀ + t • h‖ ^ (α - (n : ℝ) - (r : ℝ))) := fun k _ ↦ by
    rw [abs_mul]
    by_cases hgt : r < 2 * k
    · rw [hc_zero k hgt, abs_zero, zero_mul, zero_mul]
    · have hle : 2 * k ≤ r := Nat.le_of_not_lt hgt
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      dsimp [quadRpowBasis]
      rw [hlin_eq, hquad_all t, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (pow_nonneg (sq_nonneg ‖h‖) k),
        abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
      calc
        |⟪v₀ + t • h, h⟫| ^ (r - 2 * k) * C ^ k * (‖v₀ + t • h‖ ^ 2) ^ (β - (r : ℝ) + (k : ℝ))
          ≤ (‖v₀ + t • h‖ * ‖h‖) ^ (r - 2 * k) * (‖h‖ ^ 2) ^ k *
              (‖v₀ + t • h‖ ^ 2) ^ (β - (r : ℝ) + (k : ℝ)) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = (‖h‖ ^ (r - 2 * k) * ‖h‖ ^ (2 * k)) *
              (‖v₀ + t • h‖ ^ ((r - 2 * k : ℕ) : ℝ) *
                ‖v₀ + t • h‖ ^ (2 * (β - (r : ℝ) + (k : ℝ)))) := by
            rw [mul_pow, ← pow_mul ‖h‖ 2 k, Real.rpow_natCast ‖v₀ + t • h‖ (r - 2 * k),
              ← Real.rpow_natCast ‖v₀ + t • h‖ 2, ← Real.rpow_mul hvt_pos.le]
            push_cast; ring
        _ = ‖h‖ ^ r * ‖v₀ + t • h‖ ^ (α - (n : ℝ) - (r : ℝ)) := by
            rw [← pow_add, Nat.sub_add_cancel hle, ← Real.rpow_add hvt_pos]
            congr 2; rw [Nat.cast_sub hle]; dsimp [β]; push_cast; ring
  calc
    ∑ k ∈ Finset.range (r + 1), |c k * quadRpowBasis β r k A B C t|
      ≤ (∑ k ∈ Finset.range (r + 1), |c k|) *
          (‖h‖ ^ r * ‖v₀ + t • h‖ ^ (α - (n : ℝ) - (r : ℝ))) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
    _ ≤ K * ‖h‖ ^ r * ‖v₀ + t • h‖ ^ (α - (n : ℝ) - (r : ℝ)) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [K]; linarith

/-- Taylor Lagrange remainder bound on the Euclidean segment $[k^0, i]$: for $n \ge 1$ and
$N \ge 1$, there exists $C > 0$ depending only on $n$, $\alpha$, and $N$ such that for every
$i \in Q_{k^0}$ and $j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$, there is $\xi \in [k^0, i]$ with
$\bigl||i - j|^{\alpha - n} - q_N(i, j)\bigr| \le C \|i - k^0\|^N \|j - \xi\|^{\alpha - n - N}$. -/
theorem exists_segment_taylor_remainder_bound {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) {i j : Fin n → ℤ},
      i ∈ discreteSymmCube k₀ m → j ∉ atomDilatedCube k₀ m →
        ∃ ξ ∈ segment ℝ (latticeToEuclid k₀) (latticeToEuclid i),
          |latticeNorm (i - j) ^ (α - (n : ℝ)) - rieszKernelTaylorPoly α k₀ N i j| ≤
            C * ‖latticeToEuclid i - latticeToEuclid k₀‖ ^ N *
              ‖latticeToEuclid j - ξ‖ ^ (α - (n : ℝ) - (N : ℝ)) := by
  obtain ⟨K, hK_pos, hderiv_bound⟩ := exists_abs_iteratedDeriv_line_rpow_le α n N
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  refine ⟨K / (N.factorial : ℝ), div_pos hK_pos hfac_pos, fun k₀ m {i j} hi hj ↦ ?_⟩
  let z := latticeToEuclid k₀; let x := latticeToEuclid i
  let y₀ := latticeToEuclid j; let h := x - z
  by_cases hik : i = k₀
  · subst hik
    refine ⟨z, left_mem_segment ℝ z z, ?_⟩
    rw [rieszKernelTaylorPoly_self, sub_self, abs_zero]; positivity
  · let F : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ‖w - y₀‖ ^ (α - (n : ℝ))
    let phi : ℝ → ℝ := fun t ↦ F (z + t • h)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + t • h ∈ segment ℝ z x := fun t ht ↦ by
      rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + t • h ≠ y₀ := fun t ht heq ↦ by
      obtain ⟨h1, h2⟩ := norm_sub_segment_ge_half hn hi hj (hseg t ht)
      rw [heq, sub_self, norm_zero] at h1; linarith
    have hF_cd : ∀ w : EuclideanSpace ℝ (Fin n), w ≠ y₀ → ContDiffAt ℝ (⊤ : ℕ∞) F w :=
      fun w hw ↦ contDiffAt_rpow_norm_sub α y₀ w hw
    have hphi_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) phi t := fun t ht ↦
      (hF_cd _ (hne t ht)).comp t (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hphi_cd : ContDiffOn ℝ N phi (uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ ((hphi_at t ht).of_le (by simp)).contDiffWithinAt
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    obtain ⟨t', ht', hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := phi) (x₀ := 0) (x := 1) (n := N - 1) zero_ne_one (hN_eq.symm ▸ hphi_cd)
    have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using uIoo_subset_uIcc_self ht'
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ zero_ne_one
      ((hphi_at 0 ⟨le_rfl, zero_le_one⟩).of_le (by simp)), hN_eq] at hlag
    have hphi1 : phi 1 = latticeNorm (i - j) ^ (α - (n : ℝ)) := by
      dsimp [phi, F, z, x, y₀, h]
      rw [one_smul, add_sub_cancel, ← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
    have htay : taylorWithinEval phi (N - 1) Set.univ 0 1 = rieszKernelTaylorPoly α k₀ N i j :=
      taylorWithinEval_comp_line_eq_highOrderTaylorPoly hF_cd
        (by simpa using hne 0 ⟨le_rfl, zero_le_one⟩) (N - 1)
    rw [hphi1, htay, sub_zero, one_pow, mul_one] at hlag
    refine ⟨z + t' • h, hseg t' ht'_Icc, ?_⟩
    rw [hlag, abs_div, abs_of_pos hfac_pos]
    have hv_eq : (fun s : ℝ ↦ ‖(z - y₀) + s • h‖ ^ (α - (n : ℝ))) = phi :=
      funext fun s ↦ by dsimp [phi, F]; rw [show z + s • h - y₀ = (z - y₀) + s • h by abel]
    have hd := hderiv_bound (z - y₀) h t'
      (by rw [show (z - y₀) + t' • h = (z + t' • h) - y₀ by abel]
          exact sub_ne_zero.mpr (hne t' ht'_Icc))
    rw [hv_eq, show (z - y₀) + t' • h = (z + t' • h) - y₀ by abel,
      norm_sub_rev (z + t' • h) y₀] at hd
    exact (div_le_div_of_nonneg_right hd hfac_pos.le).trans_eq (by dsimp [h]; ring)

/-- Uniform cube-width Taylor remainder bound outside $4\lfloor\sqrt{n}\rfloor Q_{k^0}$: for
$1 \le n$, $\alpha < n$, and $N \ge 1$, there exists $C > 0$ depending only on $n$, $\alpha$, and
$N$ such that for all $i \in Q_{k^0}$ and $j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$,
$\bigl||i - j|^{\alpha - n} - q_N(i, j)\bigr| \le C (2m + 1)^N |j - k^0|^{\alpha - n - N}$. -/
theorem abs_rieszKernel_sub_taylorPoly_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (hαn : α < (n : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) {i j : Fin n → ℤ},
      i ∈ discreteSymmCube k₀ m → j ∉ atomDilatedCube k₀ m →
        |latticeNorm (i - j) ^ (α - (n : ℝ)) - rieszKernelTaylorPoly α k₀ N i j| ≤
          C * ((2 * (m : ℝ) + 1) ^ N) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hseg_bound⟩ := exists_segment_taylor_remainder_bound hn α hN
  let C : ℝ := C₀ * (√(n : ℝ)) ^ N * (2 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨C, by dsimp [C]; positivity, fun k₀ m {i j} hi hj ↦ ?_⟩
  obtain ⟨ξ, hξ_seg, hrem⟩ := hseg_bound k₀ m hi hj
  obtain ⟨hhalf, hjk1⟩ := norm_sub_segment_ge_half hn hi hj hξ_seg
  have hjk_pos : 0 < ‖latticeToEuclid j - latticeToEuclid k₀‖ := zero_lt_one.trans_le hjk1
  have hi_le : ‖latticeToEuclid i - latticeToEuclid k₀‖ ≤ √(n : ℝ) * (2 * (m : ℝ) + 1) := by
    have hi_m : ‖latticeToEuclid i - latticeToEuclid k₀‖ ≤ √(n : ℝ) * (m : ℝ) := by
      rw [← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
      exact latticeNorm_le_sqrt_mul_of_forall_abs_le (Nat.cast_nonneg m) fun l ↦ by
        exact_mod_cast (mem_discreteSymmCube_iff_abs.mp hi) l
    exact hi_m.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (Real.sqrt_nonneg _))
  have hi_pow : ‖latticeToEuclid i - latticeToEuclid k₀‖ ^ N ≤
      (√(n : ℝ)) ^ N * (2 * (m : ℝ) + 1) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) hi_le N).trans_eq (mul_pow _ _ _)
  have hexp_nonpos : α - (n : ℝ) - (N : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hξ_pow : ‖latticeToEuclid j - ξ‖ ^ (α - (n : ℝ) - (N : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hjk_pos) hhalf hexp_nonpos).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hjk_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(α - (n : ℝ) - (N : ℝ)) = (n : ℝ) + (N : ℝ) - α by ring,
      ← latticeToEuclid_sub, ← latticeNorm_eq_norm_latticeToEuclid]
    ring
  calc
    |latticeNorm (i - j) ^ (α - (n : ℝ)) - rieszKernelTaylorPoly α k₀ N i j|
      ≤ C₀ * ‖latticeToEuclid i - latticeToEuclid k₀‖ ^ N *
          ‖latticeToEuclid j - ξ‖ ^ (α - (n : ℝ) - (N : ℝ)) := hrem
    _ ≤ C₀ * ((√(n : ℝ)) ^ N * (2 * (m : ℝ) + 1) ^ N) *
          ((2 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
            latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ))) := by gcongr
    _ = C * ((2 * (m : ℝ) + 1) ^ N) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ)) := by
        dsimp [C]; ring

end TaylorRemainder

/-! ### 5. Fractional Maximal Domination, Far-Field Bounds, and Uniform Atom Estimate -/

section FarFieldAndUniformBound

/-- Pointwise power decay bound for the discrete Riesz potential of a $(p, \infty, d_p)$-atom in
the far-field region $j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$ ($N = d_p + 1$). -/
theorem norm_rieszPotential_atom_farField_le_pow {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hαn : α < (n : ℝ)) (p : ℝ) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a → ∀ {j : Fin n → ℤ}, j ∉ atomDilatedCube k₀ m →
        ‖discreteRieszPotential α a j‖ ≤
          C * ((2 * (m : ℝ) + 1) ^ (n + (discreteAtomOrder n p + 1)) /
              ((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p)) *
            latticeNorm (j - k₀) ^
              (α - (n : ℝ) - ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) := by
  let N : ℕ := discreteAtomOrder n p + 1
  obtain ⟨C₁, hC₁_pos, hrem⟩ := abs_rieszKernel_sub_taylorPoly_le hn α hαn (Nat.succ_pos _)
  refine ⟨C₁, hC₁_pos, fun k₀ m a ha {j} hj ↦ ?_⟩
  rw [rieszPotential_atom_eq_sum_sub_taylorPoly_of_notMem_dilated hn α ha hj]
  have hcard_pos : (0 : ℝ) < ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos
  calc
    ‖∑ i ∈ discreteSymmCube k₀ m,
        ((latticeNorm (i - j) ^ (α - (n : ℝ)) -
            rieszKernelTaylorPoly α k₀ N i j : ℝ) : ℂ) * a i‖
      ≤ ∑ _i ∈ discreteSymmCube k₀ m,
          (C₁ * (2 * (m : ℝ) + 1) ^ N * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ))) *
            ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hrem k₀ m hi hj) (ha.norm_le_card i) (norm_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (latticeNorm_nonneg _) _))
    _ = ((discreteSymmCube k₀ m).card : ℝ) *
          ((C₁ * (2 * (m : ℝ) + 1) ^ N * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ))) *
            ((discreteSymmCube k₀ m).card : ℝ) ^ (-(1 / p))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        nth_rw 1 [show ((discreteSymmCube k₀ m).card : ℝ) = (2 * (m : ℝ) + 1) ^ n by
          rw [card_discreteSymmCube]; push_cast; rfl]
        rw [Real.rpow_neg hcard_pos.le, div_eq_mul_inv, pow_add]; ring

private lemma indCube_fractionalMaximal_lt_top {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hαn : α < (n : ℝ)) (N : ℕ) (k₀ : Fin n → ℤ) (m : ℕ) (j : Fin n → ℤ) :
    discreteFractionalMaximalENorm (α * (n : ℝ) / ((n : ℝ) + (N : ℝ)))
        (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j < ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let α_tilde : ℝ := α * (n : ℝ) / ((n : ℝ) + (N : ℝ))
  have hexp_pos : 0 < 1 - α_tilde / (n : ℝ) := by
    rw [show α_tilde / (n : ℝ) = α / ((n : ℝ) + (N : ℝ)) by
        dsimp [α_tilde]; field_simp [hn_pos.ne'],
      sub_pos, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  refine (iSup_le fun R ↦ ?_).trans_lt (ENNReal.natCast_lt_top (discreteSymmCube k₀ m).card)
  have hcard1 : (1 : ℝ≥0∞) ≤ ((discreteSymmCube j R).card : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty j R).card_pos
  have hinv_le1 : (((discreteSymmCube j R).card : ℝ≥0∞) ^ (1 - α_tilde / (n : ℝ)))⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (ENNReal.one_le_rpow hcard1 hexp_pos)
  have hsum_le : (∑ i ∈ discreteSymmCube j R,
        ‖(if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0)‖ₑ) ≤
      ((discreteSymmCube k₀ m).card : ℝ≥0∞) := by
    have hite : ∀ i : Fin n → ℤ, ‖(if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0)‖ₑ =
        if i ∈ discreteSymmCube k₀ m then (1 : ℝ≥0∞) else 0 := fun i ↦ by split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  simpa using mul_le_mul' hinv_le1 hsum_le

private lemma pow_latticeNorm_le_fractionalMaximal_indCube {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hαn : α < (n : ℝ)) (N : ℕ) (k₀ : Fin n → ℤ) (m : ℕ)
    {j : Fin n → ℤ} (hj : j ∉ atomDilatedCube k₀ m) :
    (2 * (m : ℝ) + 1) ^ (n + N) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ)) ≤
      (3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
        (discreteFractionalMaximal (α * (n : ℝ) / ((n : ℝ) + (N : ℝ)))
          (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
          (((n : ℝ) + (N : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnN_pos : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by positivity
  let α_tilde : ℝ := α * (n : ℝ) / ((n : ℝ) + (N : ℝ))
  let χQ : (Fin n → ℤ) → ℂ := fun i ↦ if i ∈ discreteSymmCube k₀ m then 1 else 0
  let dInf : ℕ := Finset.univ.sup fun l : Fin n ↦ (j l - k₀ l).natAbs
  let Rj : ℕ := dInf + m
  have hj_sub : discreteSymmCube k₀ m ⊆ discreteSymmCube j Rj := fun i hi ↦ by
    rw [mem_discreteSymmCube_iff_abs] at hi ⊢
    intro l
    have hi_l := hi l
    have hj_l : (j l - k₀ l).natAbs ≤ dInf :=
      Finset.le_sup (f := fun s : Fin n ↦ (j s - k₀ s).natAbs) (Finset.mem_univ l)
    have hj_abs : |j l - k₀ l| ≤ (dInf : ℤ) := by
      simpa [Int.natCast_natAbs] using (show ((j l - k₀ l).natAbs : ℤ) ≤ (dInf : ℤ) by
        exact_mod_cast hj_l)
    have htri : |i l - j l| ≤ |i l - k₀ l| + |j l - k₀ l| := by
      rw [show i l - j l = (i l - k₀ l) - (j l - k₀ l) by ring]; exact abs_sub _ _
    dsimp [Rj]; omega
  have hdInf_gt : atomDilatedRadius n m < dInf := by
    rw [mem_atomDilatedCube] at hj; push Not at hj
    obtain ⟨l₀, hl₀⟩ := hj
    exact (by zify; exact hl₀ : atomDilatedRadius n m < (j l₀ - k₀ l₀).natAbs).trans_le
      (Finset.le_sup (f := fun s : Fin n ↦ (j s - k₀ s).natAbs) (Finset.mem_univ l₀))
  have h4m_lt : 4 * m < dInf := by
    have hk := one_le_floor_sqrt hn
    exact (show 4 * m ≤ atomDilatedRadius n m by
      rw [atomDilatedRadius_def]; exact Nat.mul_le_mul_right m (by omega)).trans_lt hdInf_gt
  have h2Rj_le : 2 * Rj + 1 ≤ 3 * dInf := by dsimp [Rj]; omega
  have hdInf_le_norm : (dInf : ℝ) ≤ latticeNorm (j - k₀) := by
    obtain ⟨l_max, _, hl_max⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun l : Fin n ↦ (j l - k₀ l).natAbs)
    have hd_eq : dInf = (j l_max - k₀ l_max).natAbs := hl_max
    rw [hd_eq, show ((j l_max - k₀ l_max).natAbs : ℝ) = |((j - k₀) l_max : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs]; simp]
    exact abs_coord_le_latticeNorm (j - k₀) l_max
  have hRj_norm : ((2 * Rj + 1 : ℕ) : ℝ) ≤ 3 * latticeNorm (j - k₀) := by
    calc
      ((2 * Rj + 1 : ℕ) : ℝ) ≤ ((3 * dInf : ℕ) : ℝ) := by exact_mod_cast h2Rj_le
      _ = 3 * (dInf : ℝ) := by push_cast; ring
      _ ≤ 3 * latticeNorm (j - k₀) := mul_le_mul_of_nonneg_left hdInf_le_norm (by norm_num)
  have hsum_Rj : ∑ i ∈ discreteSymmCube j Rj, ‖χQ i‖ₑ = ((discreteSymmCube k₀ m).card : ℝ≥0∞) := by
    have hite : ∀ i : Fin n → ℤ,
        ‖χQ i‖ₑ = if i ∈ discreteSymmCube k₀ m then (1 : ℝ≥0∞) else 0 := fun i ↦ by
      dsimp [χQ]; split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hj_sub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmax_ge : ((2 * (m : ℝ) + 1) ^ n) /
        (((2 * Rj + 1 : ℕ) : ℝ) ^ ((n : ℝ) * (1 - α_tilde / (n : ℝ)))) ≤
      discreteFractionalMaximal α_tilde χQ j := by
    have hlt_top := indCube_fractionalMaximal_lt_top hn hαn N k₀ m j
    have henn : ENNReal.ofReal (((2 * (m : ℝ) + 1) ^ n) /
          (((2 * Rj + 1 : ℕ) : ℝ) ^ ((n : ℝ) * (1 - α_tilde / (n : ℝ))))) ≤
        discreteFractionalMaximalENorm α_tilde χQ j := by
      refine (le_of_eq ?_).trans (le_iSup (fun R ↦
        (((discreteSymmCube j R).card : ℝ≥0∞) ^ (1 - α_tilde / (n : ℝ)))⁻¹ *
          ∑ i ∈ discreteSymmCube j R, ‖χQ i‖ₑ) Rj)
      have hbase_pos : (0 : ℝ) < ((2 * Rj + 1 : ℕ) : ℝ) := by positivity
      have hden_pos : 0 < ((2 * Rj + 1 : ℕ) : ℝ) ^ ((n : ℝ) * (1 - α_tilde / (n : ℝ))) :=
        Real.rpow_pos_of_pos hbase_pos _
      rw [hsum_Rj, card_discreteSymmCube j Rj, card_discreteSymmCube k₀ m,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      congr 1
      · rw [ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_natCast ((2 * Rj + 1) ^ n),
          Nat.cast_pow, ENNReal.ofReal_rpow_of_pos (pow_pos hbase_pos n),
          ← Real.rpow_natCast ((2 * Rj + 1 : ℕ) : ℝ) n, ← Real.rpow_mul hbase_pos.le]
      · rw [← ENNReal.ofReal_natCast ((2 * m + 1) ^ n)]; push_cast; rfl
    have htr := ENNReal.toReal_mono hlt_top.ne henn
    rwa [ENNReal.toReal_ofReal (by positivity), ← discreteFractionalMaximal_def] at htr
  have hrpow_max := Real.rpow_le_rpow (by positivity) hmax_ge (div_nonneg hnN_pos.le hn_pos.le)
  have hRj_pos : (0 : ℝ) < ((2 * Rj + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
  rw [Real.div_rpow (pow_nonneg hm_pos.le n) (Real.rpow_nonneg hRj_pos.le _),
    ← Real.rpow_natCast (2 * (m : ℝ) + 1) n, ← Real.rpow_mul hm_pos.le,
    show (n : ℝ) * (((n : ℝ) + (N : ℝ)) / (n : ℝ)) = ((n + N : ℕ) : ℝ) by
      push_cast; field_simp [hn_pos.ne'],
    Real.rpow_natCast, ← Real.rpow_mul hRj_pos.le, div_eq_mul_inv,
    ← Real.rpow_neg hRj_pos.le,
    show -((n : ℝ) * (1 - α_tilde / (n : ℝ)) * (((n : ℝ) + (N : ℝ)) / (n : ℝ))) =
      α - (n : ℝ) - (N : ℝ) by dsimp [α_tilde]; field_simp [hn_pos.ne', hnN_pos.ne']; ring]
    at hrpow_max
  have hnorm_rpow : latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ)) ≤
      (3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
        ((2 * Rj + 1 : ℕ) : ℝ) ^ (α - (n : ℝ) - (N : ℝ)) := by
    have hjk_pos : 0 < latticeNorm (j - k₀) := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (z := α - (n : ℝ) - (N : ℝ)) hRj_pos hRj_norm
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Real.mul_rpow (by norm_num) hjk_pos.le] at hle
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hle
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((n : ℝ) + (N : ℝ) - α)))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show ((n : ℝ) + (N : ℝ) - α) + (α - (n : ℝ) - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
  calc
    (2 * (m : ℝ) + 1) ^ (n + N) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ))
      ≤ (3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
          ((2 * (m : ℝ) + 1) ^ (n + N) * ((2 * Rj + 1 : ℕ) : ℝ) ^ (α - (n : ℝ) - (N : ℝ))) := by
        linarith [mul_le_mul_of_nonneg_left hnorm_rpow
          (by positivity : 0 ≤ (2 * (m : ℝ) + 1) ^ (n + N))]
    _ ≤ (3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
          (discreteFractionalMaximal α_tilde χQ j) ^ (((n : ℝ) + (N : ℝ)) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_max (by positivity)

/-- Pointwise fractional maximal domination for $(I_\alpha a)(j)$ in the far-field region
$j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}$: with $N = d_p + 1$,
$\|(I_\alpha a)(j)\| \le \frac{C}{(\# Q_{k^0})^{1/p}}
  [M_{\alpha n / (n + N)}(\chi_{Q_{k^0}})(j)]^{(n + N)/n}$. -/
theorem norm_rieszPotential_atom_farField_le_fractionalMaximal {n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (p : ℝ) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a → ∀ {j : Fin n → ℤ}, j ∉ atomDilatedCube k₀ m →
        ‖discreteRieszPotential α a j‖ ≤
          C / ((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p) *
            (discreteFractionalMaximal
              (α * (n : ℝ) / ((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)))
              (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
              (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ)) := by
  have hn : 1 ≤ n := one_le_dim_of_alpha hα₀ hαn
  let N : ℕ := discreteAtomOrder n p + 1
  obtain ⟨C₁, hC₁_pos, hpow⟩ := norm_rieszPotential_atom_farField_le_pow hn hαn p
  let C : ℝ := C₁ * (3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α)
  refine ⟨C, by positivity, fun k₀ m a ha {j} hj ↦ ?_⟩
  have hcard_pos : 0 < ((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos) _
  calc
    ‖discreteRieszPotential α a j‖
      ≤ (C₁ / ((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p)) *
          ((2 * (m : ℝ) + 1) ^ (n + N) * latticeNorm (j - k₀) ^ (α - (n : ℝ) - (N : ℝ))) :=
        (hpow k₀ m a ha hj).trans_eq (by dsimp [N]; ring)
    _ ≤ (C₁ / ((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p)) *
          ((3 : ℝ) ^ ((n : ℝ) + (N : ℝ) - α) *
            (discreteFractionalMaximal (α * (n : ℝ) / ((n : ℝ) + (N : ℝ)))
              (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
              (((n : ℝ) + (N : ℝ)) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (pow_latticeNorm_le_fractionalMaximal_indCube hn hαn N k₀ m hj)
          (div_nonneg hC₁_pos.le hcard_pos.le)
    _ = _ := by dsimp [C, N]; ring

/-- Fractional maximal series bound on the cube indicator $\chi_{Q_{k^0}}$: for $0 < \alpha < n$,
$0 < p \le 1$, $q^{-1} = p^{-1} - \alpha / n$, and $N = d_p + 1$, the exponent
$\tilde{q} = q \frac{n + N}{n}$ satisfies $\tilde{q} > 1$, the fractional maximal power series is
summable, and there exists $C > 0$ independent of $k_0$ and $m$ such that
$\sum_{j \in \mathbb{Z}^n} [M_{\alpha n / (n + N)}(\chi_{Q_{k^0}})(j)]^{q (n + N) / n}
\le C (\# Q_{k^0})^{q / p}$. -/
theorem tsum_fractionalMaximal_indCube_rpow_le {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    (1 < q * (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ),
        Summable (fun j : Fin n → ℤ ↦
          (discreteFractionalMaximal
            (α * (n : ℝ) / ((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)))
            (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
            (q * (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ)))) ∧
        ∑' j : Fin n → ℤ,
          (discreteFractionalMaximal
            (α * (n : ℝ) / ((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)))
            (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
            (q * (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ))) ≤
          C * ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p) := by
  let N : ℕ := discreteAtomOrder n p + 1
  have hn : 1 ≤ n := one_le_dim_of_alpha hα₀ hαn
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα₀.trans hαn
  have hnN_pos : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by positivity
  have hq_pos : 0 < q :=
    rpow_pos_of_sobolev hα₀ hαn hp₀ (hp₁.trans_lt ((one_lt_div hα₀).mpr hαn)) hpq
  have hfloor_lt : (n : ℝ) * (p⁻¹ - 1) < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * (p⁻¹ - 1))
    rw [← discreteAtomOrder_def] at hlt; exact_mod_cast hlt
  have hn_div_p_lt : (n : ℝ) / p < (n : ℝ) + (N : ℝ) := by
    rw [div_eq_mul_inv]; linarith [show (n : ℝ) * (p⁻¹ - 1) = (n : ℝ) * p⁻¹ - (n : ℝ) by ring]
  let α_tilde : ℝ := α * (n : ℝ) / ((n : ℝ) + (N : ℝ))
  let p_tilde : ℝ := p * (((n : ℝ) + (N : ℝ)) / (n : ℝ))
  let q_tilde : ℝ := q * (((n : ℝ) + (N : ℝ)) / (n : ℝ))
  have hα_tilde_pos : 0 < α_tilde := by dsimp [α_tilde]; positivity
  have hα_tilde_lt : α_tilde < (n : ℝ) := by
    dsimp [α_tilde]; rw [div_lt_iff₀ hnN_pos]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos (discreteAtomOrder n p)
    nlinarith
  have hp_tilde_gt1 : 1 < p_tilde := by
    dsimp [p_tilde]; rw [mul_div_assoc', one_lt_div hn_pos]
    linarith [(div_lt_iff₀ hp₀).mp hn_div_p_lt]
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp_tilde_gt1
  have hp_tilde_lt : p_tilde < (n : ℝ) / α_tilde := by
    dsimp [p_tilde, α_tilde]; rw [mul_div_assoc', div_lt_div_iff₀ hn_pos hα_tilde_pos]
    rw [show p * ((n : ℝ) + (N : ℝ)) * (α * (n : ℝ) / ((n : ℝ) + (N : ℝ))) = p * α * (n : ℝ) by
      field_simp [hnN_pos.ne']]
    exact mul_lt_mul_of_pos_right ((mul_le_of_le_one_left hα₀.le hp₁).trans_lt hαn) hn_pos
  have hpq_tilde : q_tilde⁻¹ = p_tilde⁻¹ - α_tilde / (n : ℝ) := by
    dsimp [p_tilde, q_tilde, α_tilde]
    rw [show (q * (((n : ℝ) + (N : ℝ)) / (n : ℝ)))⁻¹ =
          ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * q⁻¹ by field_simp [hq_pos.ne', hn_pos.ne', hnN_pos.ne'],
      show (p * (((n : ℝ) + (N : ℝ)) / (n : ℝ)))⁻¹ =
          ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * p⁻¹ by field_simp [hp₀.ne', hn_pos.ne', hnN_pos.ne'],
      show α * (n : ℝ) / ((n : ℝ) + (N : ℝ)) / (n : ℝ) =
          ((n : ℝ) / ((n : ℝ) + (N : ℝ))) * (α / (n : ℝ)) by field_simp [hn_pos.ne', hnN_pos.ne'],
      hpq]
    ring
  have hq_tilde_pos : 0 < q_tilde := by dsimp [q_tilde]; positivity
  have hq_tilde_gt1 : 1 < q_tilde := by
    have hqi_lt1 : q_tilde⁻¹ < 1 := by
      rw [hpq_tilde]
      linarith [inv_lt_one_of_one_lt₀ hp_tilde_gt1, div_pos hα_tilde_pos hn_pos]
    have h1 := (one_lt_inv₀ (inv_pos.mpr hq_tilde_pos)).mpr hqi_lt1
    rwa [inv_inv] at h1
  refine ⟨hq_tilde_gt1, ?_⟩
  obtain ⟨C₀, hC₀_pos, hM_bound⟩ :=
    eLpNorm_discreteFractionalMaximal_le hn hα_tilde_pos hα_tilde_lt hp_tilde_gt1 hp_tilde_lt
      hpq_tilde
  refine ⟨C₀ ^ q_tilde, Real.rpow_pos_of_pos hC₀_pos q_tilde, fun k₀ m ↦ ?_⟩
  let χQ : (Fin n → ℤ) → ℂ := fun i ↦ if i ∈ discreteSymmCube k₀ m then 1 else 0
  have hχ_lp : eLpNorm χQ (ENNReal.ofReal p_tilde) Measure.count =
      ENNReal.ofReal (((discreteSymmCube k₀ m).card : ℝ) ^ (1 / p_tilde)) := by
    rw [eLpNorm_ofReal_count_eq_tsum hp_tilde_pos]
    have htsum_eq :
        ∑' i : Fin n → ℤ, ‖χQ i‖ₑ ^ p_tilde = ((discreteSymmCube k₀ m).card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := discreteSymmCube k₀ m) fun i hi ↦ by
        dsimp only [χQ]
        rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hi hmem)]
        simp [ENNReal.zero_rpow_of_pos hp_tilde_pos]]
      have h1 : ∀ i ∈ discreteSymmCube k₀ m, ‖χQ i‖ₑ ^ p_tilde = 1 := fun i hi ↦ by
        dsimp only [χQ]
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hi)]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [htsum_eq, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp_tilde_pos.le)]
  have hM_enn : ∑' j : Fin n → ℤ,
        ENNReal.ofReal (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde ≤
      ENNReal.ofReal (C₀ ^ q_tilde * ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p)) := by
    have h1 := hM_bound χQ
    rw [eLpNorm_ofReal_count_eq_tsum hq_tilde_pos, hχ_lp, ← ENNReal.ofReal_mul hC₀_pos.le] at h1
    have hrpow := ENNReal.rpow_le_rpow h1 hq_tilde_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_tilde_pos.ne', ENNReal.rpow_one,
      ofReal_rpow_eq (by positivity) hq_tilde_pos.le] at hrpow
    have henorm : (∑' j : Fin n → ℤ,
          ENNReal.ofReal (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde) =
        ∑' j : Fin n → ℤ, ‖discreteFractionalMaximal α_tilde χQ j‖ₑ ^ q_tilde :=
      tsum_congr fun j ↦ by
        rw [Real.eNorm_of_nonneg (discreteFractionalMaximal_nonneg α_tilde χQ j)]
    rw [henorm]
    refine hrpow.trans_eq ?_
    congr 1
    rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2; dsimp [p_tilde, q_tilde]; field_simp [hp₀.ne', hn_pos.ne', hnN_pos.ne']
  obtain ⟨hsumm, hofReal_sum⟩ := summable_rpow_of_tsum_ofReal_lt_top hq_tilde_pos
    (fun j ↦ discreteFractionalMaximal_nonneg α_tilde χQ j)
    (hM_enn.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hsumm, ?_⟩
  rw [← hofReal_sum] at hM_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hM_enn

/-- Far-field domination of $\sum_{j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}} \|(I_\alpha a)(j)\|^q$
by the fractional maximal series on $\chi_{Q_{k^0}}$. -/
theorem tsum_farField_rieszPotential_atom_le_fractionalMaximal {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a →
        Summable (fun j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m} ↦
          ‖discreteRieszPotential α a j.1‖ ^ q) ∧
        ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
          ‖discreteRieszPotential α a j.1‖ ^ q ≤
          C / ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p) *
            ∑' j : Fin n → ℤ,
              (discreteFractionalMaximal
                (α * (n : ℝ) / ((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)))
                (fun i ↦ if i ∈ discreteSymmCube k₀ m then (1 : ℂ) else 0) j) ^
                (q * (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ))) := by
  let N : ℕ := discreteAtomOrder n p + 1
  have hq_pos : 0 < q :=
    rpow_pos_of_sobolev hα₀ hαn hp₀ (hp₁.trans_lt ((one_lt_div hα₀).mpr hαn)) hpq
  obtain ⟨C₁, hC₁_pos, hpt⟩ := norm_rieszPotential_atom_farField_le_fractionalMaximal hα₀ hαn p
  obtain ⟨_, C₂, _, hM⟩ := tsum_fractionalMaximal_indCube_rpow_le hα₀ hαn hp₀ hp₁ hpq
  refine ⟨C₁ ^ q, Real.rpow_pos_of_pos hC₁_pos q, fun k₀ m a ha ↦ ?_⟩
  obtain ⟨hsumm_M, _⟩ := hM k₀ m
  let α_tilde : ℝ := α * (n : ℝ) / ((n : ℝ) + (N : ℝ))
  let χQ : (Fin n → ℤ) → ℂ := fun i ↦ if i ∈ discreteSymmCube k₀ m then 1 else 0
  let q_tilde : ℝ := q * (((n : ℝ) + (N : ℝ)) / (n : ℝ))
  have hcard_pos : (0 : ℝ) < ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos
  have hpt_q : ∀ j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
      ‖discreteRieszPotential α a j.1‖ ^ q ≤
        (C₁ ^ q / ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p)) *
          (discreteFractionalMaximal α_tilde χQ j.1) ^ q_tilde := fun j ↦ by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hpt k₀ m a ha j.2) hq_pos.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (discreteFractionalMaximal_nonneg α_tilde χQ j.1) _),
      Real.div_rpow hC₁_pos.le (Real.rpow_nonneg hcard_pos.le _),
      ← Real.rpow_mul hcard_pos.le, one_div_mul_eq_div,
      ← Real.rpow_mul (discreteFractionalMaximal_nonneg α_tilde χQ j.1)]
    dsimp [α_tilde, χQ, q_tilde, N]
    rw [mul_comm (((n : ℝ) + ((discreteAtomOrder n p + 1 : ℕ) : ℝ)) / (n : ℝ)) q]
  have hsumm_sub : Summable fun j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m} ↦
      (C₁ ^ q / ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p)) *
        (discreteFractionalMaximal α_tilde χQ j.1) ^ q_tilde :=
    (hsumm_M.subtype _).mul_left _
  have hsumm_far : Summable fun j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m} ↦
      ‖discreteRieszPotential α a j.1‖ ^ q :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt_q hsumm_sub
  have hsub_le_all : ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
        (discreteFractionalMaximal α_tilde χQ j.1) ^ q_tilde ≤
      ∑' j : Fin n → ℤ, (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde := by
    have hsplit : (∑ j ∈ atomDilatedCube k₀ m,
          (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde) +
        ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
          (discreteFractionalMaximal α_tilde χQ j.1) ^ q_tilde =
        ∑' j : Fin n → ℤ, (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde :=
      hsumm_M.sum_add_tsum_compl (s := atomDilatedCube k₀ m)
    have hnn : 0 ≤ ∑ j ∈ atomDilatedCube k₀ m,
        (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (discreteFractionalMaximal_nonneg _ _ _) _
    linarith
  refine ⟨hsumm_far, ?_⟩
  calc
    ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m}, ‖discreteRieszPotential α a j.1‖ ^ q
      ≤ (C₁ ^ q / ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p)) *
          ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
            (discreteFractionalMaximal α_tilde χQ j.1) ^ q_tilde :=
        (hsumm_far.tsum_le_tsum hpt_q hsumm_sub).trans_eq tsum_mul_left
    _ ≤ (C₁ ^ q / ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p)) *
          ∑' j : Fin n → ℤ, (discreteFractionalMaximal α_tilde χQ j) ^ q_tilde :=
        mul_le_mul_of_nonneg_left hsub_le_all (by positivity)

/-- Uniform far-field bound for the discrete Riesz potential over all $(p, \infty, d_p)$-atoms:
for $0 < \alpha < n$, $0 < p \le 1$, and $q^{-1} = p^{-1} - \alpha / n$, there exists $C > 0$
independent of $k_0$, $m$, and $a$ such that
$\sum_{j \notin 4\lfloor\sqrt{n}\rfloor Q_{k^0}} \|(I_\alpha a)(j)\|^q \le C$. -/
theorem sum_farField_rieszPotential_atom_le {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a →
        Summable (fun j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m} ↦
          ‖discreteRieszPotential α a j.1‖ ^ q) ∧
        ∑' j : {j : Fin n → ℤ // j ∉ atomDilatedCube k₀ m},
          ‖discreteRieszPotential α a j.1‖ ^ q ≤ C := by
  obtain ⟨C₁, hC₁_pos, hfar⟩ :=
    tsum_farField_rieszPotential_atom_le_fractionalMaximal hα₀ hαn hp₀ hp₁ hpq
  obtain ⟨_, C₂, hC₂_pos, hM⟩ := tsum_fractionalMaximal_indCube_rpow_le hα₀ hαn hp₀ hp₁ hpq
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun k₀ m a ha ↦ ?_⟩
  obtain ⟨hsumm_far, hle1⟩ := hfar k₀ m a ha
  obtain ⟨_, hle2⟩ := hM k₀ m
  have hcard_pos : 0 < ((discreteSymmCube k₀ m).card : ℝ) ^ (q / p) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos) _
  refine ⟨hsumm_far, (hle1.trans (mul_le_mul_of_nonneg_left hle2
    (div_nonneg hC₁_pos.le hcard_pos.le))).trans_eq (by field_simp [hcard_pos.ne'])⟩

/-- Summability of $j \mapsto \|(I_\alpha a)(j)\|^q$ over $\mathbb{Z}^n$ for every discrete
$(p, \infty, d_p)$-atom $a$. -/
theorem summable_norm_rieszPotential_atom_rpow {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscreteAtom p k₀ m a) :
    Summable fun j : Fin n → ℤ ↦ ‖discreteRieszPotential α a j‖ ^ q := by
  obtain ⟨C_far, _, hfar⟩ := sum_farField_rieszPotential_atom_le hα₀ hαn hp₀ hp₁ hpq
  obtain ⟨hsumm_far, hle_far⟩ := hfar k₀ m a ha
  let S := atomDilatedCube k₀ m
  let f : (Fin n → ℤ) → ℝ := fun j ↦ ‖discreteRieszPotential α a j‖ ^ q
  have hf_nn : ∀ j, 0 ≤ f j := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  change Summable f
  refine summable_of_sum_le (c := (∑ j ∈ S, f j) + C_far) hf_nn fun t ↦ ?_
  rw [← Finset.sdiff_union_inter t S, Finset.sum_union (Finset.disjoint_sdiff_inter t S), add_comm]
  have h1 : ∑ j ∈ t ∩ S, f j ≤ ∑ j ∈ S, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ hf_nn j
  let emb : ↥(t \ S) ↪ {j : Fin n → ℤ // j ∉ S} :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have h2 : ∑ j ∈ t \ S, f j ≤ C_far := by
    rw [← Finset.sum_attach (t \ S) f]
    have hmap : ∑ x ∈ (t \ S).attach, f x.1 =
        ∑ y ∈ (t \ S).attach.map emb, f y.1 := by rw [Finset.sum_map]; rfl
    rw [hmap]
    exact (hsumm_far.sum_le_tsum _ fun y _ ↦ hf_nn y.1).trans hle_far
  exact add_le_add h1 h2

/-- Uniform $\ell^q(\mathbb{Z}^n)$ estimate for the discrete Riesz potential over all discrete
$(p, \infty, d_p)$-atoms: for $0 < \alpha < n$, $0 < p \le 1$, and $q^{-1} = p^{-1} - \alpha / n$,
there exists $C > 0$ depending only on $n$, $\alpha$, $p$, and $q$ such that
$\|I_\alpha a\|_{\ell^q(\mathbb{Z}^n)} \le C$ for every $(p, \infty, d_p)$-atom $a$. -/
theorem eLpNorm_discreteRieszPotential_atom_le {n : ℕ} {α p q : ℝ}
    (hα₀ : 0 < α) (hαn : α < (n : ℝ)) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpq : q⁻¹ = p⁻¹ - α / (n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a →
        eLpNorm (discreteRieszPotential α a) (ENNReal.ofReal q) Measure.count ≤
          ENNReal.ofReal C := by
  have hq_pos : 0 < q :=
    rpow_pos_of_sobolev hα₀ hαn hp₀ (hp₁.trans_lt ((one_lt_div hα₀).mpr hαn)) hpq
  obtain ⟨C_near, hC_near_pos, hnear⟩ :=
    sum_nearField_rieszPotential_atom_le hα₀ hαn hp₀ hp₁ hpq
  obtain ⟨C_far, hC_far_pos, hfar⟩ :=
    sum_farField_rieszPotential_atom_le hα₀ hαn hp₀ hp₁ hpq
  let C : ℝ := (C_near + C_far) ^ (1 / q)
  refine ⟨C, Real.rpow_pos_of_pos (add_pos hC_near_pos hC_far_pos) (1 / q),
    fun k₀ m a ha ↦ ?_⟩
  have hsumm := summable_norm_rieszPotential_atom_rpow hα₀ hαn hp₀ hp₁ hpq ha
  have htsum_le : ∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q ≤ C_near + C_far := by
    rw [tsum_norm_rieszPotential_rpow_eq_near_add_far α q k₀ m a hsumm]
    exact add_le_add (hnear k₀ m a ha) (hfar k₀ m a ha).2
  rw [eLpNorm_ofReal_count_eq_tsum hq_pos]
  have henn : ∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ₑ ^ q =
      ENNReal.ofReal (∑' j : Fin n → ℤ, ‖discreteRieszPotential α a j‖ ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsumm]
    exact tsum_congr fun j ↦ by rw [← ofReal_rpow_eq (norm_nonneg _) hq_pos.le, ofReal_norm]
  rw [henn, ofReal_rpow_eq (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (one_div_nonneg.mpr hq_pos.le)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      htsum_le (one_div_nonneg.mpr hq_pos.le))

/-- Intended-domain non-vacuity check in dimension $n = 2$ with higher-order vanishing moments
($p = 2/3$, $d_p = 1$, $\alpha = 1$, $q = 1$): there exists a nonzero $(2/3, \infty, 1)$-atom $a$
on $\mathbb{Z}^2$ whose discrete Riesz potential $I_1 a$ has finite $\ell^1(\mathbb{Z}^2)$ norm. -/
theorem exists_nonzero_atom_two_eLpNorm_discreteRieszPotential_le :
    ∃ (a : (Fin 2 → ℤ) → ℂ), a ≠ 0 ∧ IsDiscreteAtom (2 / 3 : ℝ) (0 : Fin 2 → ℤ) 1 a ∧
      eLpNorm (discreteRieszPotential 1 a) (ENNReal.ofReal 1) Measure.count < ⊤ := by
  obtain ⟨a, ha_ne, ha_atom⟩ := exists_nonzero_isDiscreteAtom_two
  obtain ⟨C, _, hbound⟩ := eLpNorm_discreteRieszPotential_atom_le (n := 2) (α := 1) (p := 2 / 3)
    (q := 1) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨a, ha_ne, ha_atom,
    (hbound (0 : Fin 2 → ℤ) 1 a ha_atom).trans_lt ENNReal.ofReal_lt_top⟩

end FarFieldAndUniformBound

end Papers.arxiv_2407_15262
