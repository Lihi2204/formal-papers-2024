module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Nonstandard arguments for
   results about infinite systems of equations in infinitely many variables", arXiv:2405.04552,
   https://arxiv.org/abs/2405.04552. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04552.InfiniteLinear
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.ConjExponents

import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
import PaperLib.ModelTheory.Saturation.TopologicalMonad
import PaperLib.ModelTheory.Saturation.SIntegrability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# General Weighted $\ell^q$ Systems and $\varepsilon$-Approximation

This module formalizes Section 3 of David A. Ross, *"Nonstandard arguments for results about
infinite systems of equations in infinitely many variables"*
(`main.tex`, `arXiv:2405.04552`, lines 196–244), in Lean with
standard axioms.

It proves that $\ell^p$-membership of a tail truncation $\mathbf{x}^N$ already implies
$\ell^p$-membership of $\mathbf{x}$, establishes Ross's coordinatewise-bounded
$\varepsilon$-approximation equivalence for infinite linear systems in $\ell^q$ via a saturated
ultrapower and standard parts, and provides an explicit non-vacuity witness on an infinite index
set with non-constant coordinate bounds.

## Main declarations

- `Papers.arxiv_2405_04552.memℓp_of_memℓp_tailSeq`: if a tail truncation $\mathbf{x}^N$
  belongs to $\ell^p(\mathbb{N}, \mathbb{R})$, then $\mathbf{x} \in \ell^p(\mathbb{N},
  \mathbb{R})$.
- `Papers.arxiv_2405_04552.epsilon_approx_lp_iff`: equivalence between exact coordinatewise
  bounded solvability in $\ell^q$ for an infinite linear system with $\ell^p$ coefficient rows and
  uniformly tail-controlled finite $\varepsilon$-approximations, proved via a saturated ultrapower.
- `Papers.arxiv_2405_04552.nonvacuity_epsilon_approx_lp_iff`: intended-domain non-vacuity
  witness on $I = \mathbb{N}$ with $p = q = 2$, $M_n = 2^{-n} + \frac{1}{2}$,
  $a_{in} = 2^{-(i+n)}$, $b_i = \frac{4}{3} 2^{-i}$, and nonzero solution $x_n = 2^{-n}$.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2405.04552`, Section 3,
  lines 196–244).
- Automatic $\ell^q$-membership from tail membership (`main.tex:208–209, 231`):
  `Papers.arxiv_2405_04552.memℓp_of_memℓp_tailSeq`.
- `\label{DAR:thm:epsilon}` (`main.tex:200–244`):
  `Papers.arxiv_2405_04552.epsilon_approx_lp_iff`,
  `Papers.arxiv_2405_04552.nonvacuity_epsilon_approx_lp_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04552

open scoped ENNReal Topology

section TailMembership

/-- If a tail truncation `tailSeq x N` belongs to $\ell^p(\mathbb{N}, \mathbb{R})$ for some
cutoff $N \in \mathbb{N}$, then the full sequence `x` belongs to $\ell^p(\mathbb{N},
\mathbb{R})$. -/
theorem memℓp_of_memℓp_tailSeq {p : ℝ≥0∞} {x : ℕ → ℝ} {N : ℕ}
    (hx : Memℓp (tailSeq x N) p) : Memℓp x p := by
  have hhead : Memℓp (fun n : ℕ ↦ if n ≤ N then x n else 0) p := by
    refine (memℓp_zero ((Set.finite_Iic N).subset fun n hn ↦ ?_)).of_exponent_ge zero_le
    by_contra hnot
    exact hn (ite_eq_right hnot)
  have heq : (fun n : ℕ ↦ if n ≤ N then x n else 0) + tailSeq x N = x := by
    ext n
    rw [Pi.add_apply, tailSeq_apply]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn, ite_eq_right (not_lt.mpr hn), add_zero]
    · rw [ite_eq_right hn, ite_eq_left (lt_of_not_ge hn), zero_add]
  exact heq ▸ hhead.add hx

end TailMembership

section EpsilonApproximation

/-- Coordinatewise-bounded $\varepsilon$-approximation equivalence for infinite linear systems in
$\ell^q(\mathbb{N}, \mathbb{R})$: for conjugate exponents $p, q > 1$, positive coordinate bounds
$M_n > 0$, $\ell^p$ coefficient rows $\mathbf{a}_i$, and targets $b_i \in \mathbb{R}$ ($i \in I$),
the full system has a solution $\mathbf{x} \in \ell^q$ satisfying $|x_n| \le M_n$ if and only if
there exists a positive sequence $e_N \to 0$ such that every finite subsystem admits an
$\varepsilon$-approximate $\ell^q$ solution $\mathbf{x}$ with $\|\mathbf{x}^N\|_q \le e_N$ and
$|x_n| \le M_n$. -/
theorem epsilon_approx_lp_iff
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (M : ℕ → ℝ) (hM : ∀ n : ℕ, 0 < M n)
    {I : Type*} (a : I → lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (b : I → ℝ) :
    (∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
      (∀ i : I, ∑' n : ℕ, a i n * x n = b i) ∧ (∀ n : ℕ, |x n| ≤ M n)) ↔
    (∃ e : ℕ → ℝ, (∀ N : ℕ, 0 < e N) ∧ Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ (I' : Finset I) {ε : ℝ}, 0 < ε →
        ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
          (∀ N : ℕ, ‖tailLp x N‖ ≤ e N) ∧
          (∀ n : ℕ, |x n| ≤ M n) ∧
          (∀ i ∈ I', |∑' n : ℕ, a i n * x n - b i| < ε)) := by
  classical
  constructor
  · rintro ⟨x, hx_sol, hx_bound⟩
    let e : ℕ → ℝ := fun N ↦ ‖tailLp x N‖ + 1 / ((N + 1 : ℕ) : ℝ)
    refine ⟨e, fun N ↦ ?_, ?_, fun I' ε hε ↦ ⟨x, fun N ↦ ?_, hx_bound, fun i _ ↦ ?_⟩⟩
    · have hnorm : 0 ≤ ‖tailLp x N‖ := lp.norm_nonneg' _
      have hpos : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      exact add_pos_of_nonneg_of_pos hnorm hpos
    · have htend1 : Filter.Tendsto (fun N : ℕ ↦ ‖tailLp x N‖) Filter.atTop (nhds 0) :=
        tendsto_norm_tailLp hpq.symm.lt.le x
      have htend2 :
          Filter.Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        simpa [Nat.cast_succ] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0))
      simpa [e] using htend1.add htend2
    · have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      exact le_add_of_nonneg_right hpos
    · rw [hx_sol i, sub_self, abs_zero]
      exact hε
  · rintro ⟨e, he_pos, he_tend, happrox⟩
    let Lq : Type := lp (fun _ : ℕ ↦ ℝ) (.ofReal q)
    have h1q : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
    have hq_pos : 0 < q := hpq.symm.pos
    have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    obtain ⟨J, U, hU⟩ := Ultrafilter.exists_isSaturatedUltrapower Lq
    let A : Option (I × ℕ) → Set Lq := fun
      | none => {x : Lq | (∀ N : ℕ, ‖tailLp x N‖ ≤ e N) ∧ (∀ n : ℕ, |x n| ≤ M n)}
      | some (i, k) =>
        {x : Lq | (∀ N : ℕ, ‖tailLp x N‖ ≤ e N) ∧ (∀ n : ℕ, |x n| ≤ M n) ∧
          |∑' n : ℕ, a i n * x n - b i| < 1 / ((k + 1 : ℕ) : ℝ)}
    have hFIP : ∀ s : Finset (Option (I × ℕ)), (⋂ o ∈ s, A o).Nonempty := by
      intro s
      let I' : Finset I :=
        (s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)).image Prod.fst
      let deg : Option (I × ℕ) → ℕ := fun
        | none => 0
        | some (_, k) => k
      let K : ℕ := s.sup deg
      let ε : ℝ := 1 / ((K + 2 : ℕ) : ℝ)
      have hε : 0 < ε := by positivity
      obtain ⟨x, hx_tail, hx_bound, hx_approx⟩ := happrox I' hε
      refine ⟨x, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
      cases o with
      | none => exact ⟨hx_tail, hx_bound⟩
      | some ik =>
        refine ⟨hx_tail, hx_bound, ?_⟩
        have hik_mem : ik ∈ s.preimage some (fun _ _ _ _ h ↦ Option.some.inj h) :=
          Finset.mem_preimage.mpr ho
        have hi_mem : ik.1 ∈ I' := Finset.mem_image.mpr ⟨ik, hik_mem, rfl⟩
        have hk_le : ik.2 ≤ K := by
          simpa [deg] using Finset.le_sup (f := deg) ho
        have hε_le : ε ≤ 1 / ((ik.2 + 1 : ℕ) : ℝ) := by
          dsimp only [ε]
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by omega : ik.2 + 1 ≤ K + 2)
        exact (hx_approx ik.1 hi_mem).trans_le hε_le
    obtain ⟨gx, hgx⟩ := hU.iInter_starSet_nonempty (A := A) hFIP
    obtain ⟨X, hXeq, hX⟩ :=
      (Ultrafilter.mem_starSet_iff_exists_rep U).mp (Set.mem_iInter.mp hgx none)
    have hX_tail : ∀ᶠ j in U, ∀ N : ℕ, ‖tailLp (X j) N‖ ≤ e N := hX.mono fun _ h ↦ h.1
    have hX_bound : ∀ᶠ j in U, ∀ n : ℕ, |X j n| ≤ M n := hX.mono fun _ h ↦ h.2
    have hX_approx :
        ∀ (i : I) (k : ℕ), ∀ᶠ j in U,
          |∑' n : ℕ, a i n * X j n - b i| < 1 / ((k + 1 : ℕ) : ℝ) := by
      intro i k
      have hi : (X : Filter.Germ (U : Filter J) Lq) ∈ U.starSet (A (some (i, k))) :=
        hXeq ▸ Set.mem_iInter.mp hgx (some (i, k))
      exact ((Ultrafilter.coe_mem_starSet U X).mp hi).mono fun _ hj ↦ hj.2.2
    let w : ℕ → ℝ := fun n ↦ U.st (Filter.Germ.ofFun (fun j : J ↦ X j n / M n))
    let y : ℕ → ℝ := fun n ↦ M n * w n
    have hw_abs_germ : ∀ n : ℕ,
        |Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j n / M n)| ≤
          ((1 : ℝ) : Filter.Germ (U : Filter J) ℝ) := by
      intro n
      have habs :
          |Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j n / M n)| =
            Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ |X j n / M n|) :=
        Filter.Germ.abs_def _
      rw [habs]
      refine (Filter.Germ.coe_le (f := fun j : J ↦ |X j n / M n|) (g := fun _ : J ↦ 1)).mpr ?_
      refine hX_bound.mono fun j hj ↦ ?_
      dsimp only
      rw [abs_div, abs_of_pos (hM n)]
      exact (div_le_one (hM n)).mpr (hj n)
    have hw_ns : ∀ n : ℕ,
        Filter.Germ.ofFun (l := (U : Filter J)) (fun j : J ↦ X j n / M n) ∈
          U.nearstandard ℝ :=
      fun n ↦ PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U (hw_abs_germ n)
    have hw_bound : ∀ n : ℕ, |w n| ≤ 1 := fun n ↦
      PaperLib.Ultrafilter.abs_st_le_of_abs_le U (hw_abs_germ n)
    have hy_bound : ∀ n : ℕ, |y n| ≤ M n := fun n ↦ by
      dsimp only [y]
      rw [abs_mul, abs_of_pos (hM n)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_bound n) (hM n).le
    have hy_tend : ∀ n : ℕ, Filter.Tendsto (fun j : J ↦ X j n) U (nhds (y n)) := by
      intro n
      have hw_tend : Filter.Tendsto (fun j : J ↦ X j n / M n) U (nhds (w n)) :=
        (U.coe_mem_monadSet_iff_tendsto_nhds (fun j : J ↦ X j n / M n)).mp
          (U.st_mem_monadSet (hw_ns n))
      refine (tendsto_const_nhds.mul hw_tend).congr fun j ↦ ?_
      exact mul_div_cancel₀ (X j n) (hM n).ne'
    have hy_tail_sum_le : ∀ (N : ℕ) (s : Finset ℕ),
        ∑ n ∈ s, |tailSeq y N n| ^ q ≤ (e N) ^ q := by
      intro N s
      have htend_tail :
          Filter.Tendsto (id fun j : J ↦ (tailLp (X j) N : ℕ → ℝ)) U
            (nhds (tailSeq y N)) := by
        rw [tendsto_pi_nhds]
        intro n
        dsimp only [id_eq]
        simp_rw [tailLp_apply, tailSeq_apply]
        split_ifs
        · exact hy_tend n
        · exact tendsto_const_nhds
      have hs := lp.sum_rpow_le_of_tendsto (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top
        (hX_tail.mono fun j hj ↦ hj N) htend_tail s
      simpa [htoReal, Real.norm_eq_abs] using hs
    have hy_tail0_mem : Memℓp (tailSeq y 0) (.ofReal q) := by
      refine memℓp_gen' (C := (e 0) ^ q) fun s ↦ ?_
      simpa [htoReal, Real.norm_eq_abs] using hy_tail_sum_le 0 s
    have hy_mem : Memℓp y (.ofReal q) := memℓp_of_memℓp_tailSeq hy_tail0_mem
    let yLp : Lq := ⟨y, hy_mem⟩
    refine ⟨yLp, fun i ↦ ?_, hy_bound⟩
    have hbound_eps : ∀ (N : ℕ) {ε : ℝ}, 0 < ε →
        |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| ≤ ε + ‖a i‖ * e N := by
      intro N ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hk' : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
        simpa [Nat.cast_succ] using hk
      let g : J → ℝ := fun j ↦ |b i - ∑ n ∈ Finset.range (N + 1), a i n * X j n|
      have hg_tend : Filter.Tendsto g U
          (nhds |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n|) := by
        have hsum :
            Filter.Tendsto (fun j : J ↦ ∑ n ∈ Finset.range (N + 1), a i n * X j n) U
              (nhds (∑ n ∈ Finset.range (N + 1), a i n * yLp n)) :=
          tendsto_finsetSum _ fun n _ ↦ tendsto_const_nhds.mul (hy_tend n)
        exact (tendsto_const_nhds.sub hsum).abs
      have hg_monad : Filter.Germ.ofFun (l := (U : Filter J)) g ∈
          U.monadSet |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| :=
        (U.coe_mem_monadSet_iff_tendsto_nhds g).mpr hg_tend
      have hg_st : U.st (Filter.Germ.ofFun (l := (U : Filter J)) g) =
          |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| :=
        U.st_of_mem_monadSet hg_monad
      have hg_ns : Filter.Germ.ofFun (l := (U : Filter J)) g ∈ U.nearstandard ℝ :=
        U.mem_nearstandard_of_mem_monadSet hg_monad
      have hg_ev : ∀ᶠ j in U, g j ≤ ε + ‖a i‖ * e N := by
        refine (hX_tail.and (hX_approx i k)).mono fun j ⟨hj_tail, hj_app⟩ ↦ ?_
        have hsplit := tsum_mul_eq_sum_range_add_tsum_tailLp_right hpq (a i) (X j) N
        have hsub :
            b i - ∑ n ∈ Finset.range (N + 1), a i n * X j n =
              (b i - ∑' n : ℕ, a i n * X j n) + ∑' n : ℕ, a i n * tailLp (X j) N n := by
          linarith [hsplit]
        calc
          g j = |b i - ∑ n ∈ Finset.range (N + 1), a i n * X j n| := rfl
          _ ≤ |b i - ∑' n : ℕ, a i n * X j n| + |∑' n : ℕ, a i n * tailLp (X j) N n| := by
            rw [hsub]; exact abs_add_le _ _
          _ = |∑' n : ℕ, a i n * X j n - b i| + |∑' n : ℕ, a i n * tailLp (X j) N n| := by
            rw [abs_sub_comm]
          _ ≤ ε + ‖a i‖ * ‖tailLp (X j) N‖ :=
            add_le_add (hj_app.trans hk').le
              (abs_tsum_mul_le_norm_mul_norm hpq (a i) (tailLp (X j) N))
          _ ≤ ε + ‖a i‖ * e N :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hj_tail N) (lp.norm_nonneg' _))
      have hg_le :
          Filter.Germ.ofFun (l := (U : Filter J)) g ≤
            ((ε + ‖a i‖ * e N : ℝ) : Filter.Germ (U : Filter J) ℝ) :=
        Filter.Germ.coe_le.mpr hg_ev
      simpa [hg_st] using PaperLib.Ultrafilter.st_le_of_le_const U hg_le hg_ns
    have hbound : ∀ N : ℕ,
        |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n| ≤ ‖a i‖ * e N := by
      intro N
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      simpa [add_comm] using hbound_eps N hε
    have htend_lhs :
        Filter.Tendsto (fun N : ℕ ↦ |b i - ∑ n ∈ Finset.range (N + 1), a i n * yLp n|)
          Filter.atTop (nhds |b i - ∑' n : ℕ, a i n * yLp n|) := by
      have hsum_y :
          Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a i n * yLp n)
            Filter.atTop (nhds (∑' n : ℕ, a i n * yLp n)) :=
        (summable_mul_of_holderConjugate hpq (a i) yLp).hasSum.tendsto_sum_nat.comp
          (Filter.tendsto_add_atTop_nat 1)
      exact (tendsto_const_nhds.sub hsum_y).abs
    have htend_rhs : Filter.Tendsto (fun N : ℕ ↦ ‖a i‖ * e N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ‖a i‖)).mul he_tend
    have hle0 : |b i - ∑' n : ℕ, a i n * yLp n| ≤ 0 :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hbound)
    have hzero : b i - ∑' n : ℕ, a i n * yLp n = 0 :=
      abs_nonpos_iff.mp hle0
    linarith

end EpsilonApproximation

section Nonvacuity

/-- Non-vacuity witness for `epsilon_approx_lp_iff` on the infinite index type $I = \mathbb{N}$
with conjugate exponents $p = q = 2$, coordinate bounds $M_n = 2^{-n} + \frac{1}{2} > 0$,
coefficient rows $a_{in} = 2^{-(i+n)}$, nonhomogeneous targets $b_i = \frac{4}{3} 2^{-i}$, and
nonzero solution $x_n = 2^{-n}$ satisfying both sides of the equivalence simultaneously. -/
theorem nonvacuity_epsilon_approx_lp_iff :
    ∃ (p q : ℝ) (_ : p.HolderConjugate q)
      (M : ℕ → ℝ) (_ : ∀ n : ℕ, 0 < M n)
      (I : Type) (_ : Infinite I)
      (a : I → lp (fun _ : ℕ ↦ ℝ) (.ofReal p)) (b : I → ℝ),
      (∃ i : I, b i ≠ 0) ∧
      (∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
        x ≠ 0 ∧ (∀ i : I, ∑' n : ℕ, a i n * x n = b i) ∧ (∀ n : ℕ, |x n| ≤ M n)) ∧
      (∃ e : ℕ → ℝ, (∀ N : ℕ, 0 < e N) ∧ Filter.Tendsto e Filter.atTop (nhds 0) ∧
        ∀ (I' : Finset I) {ε : ℝ}, 0 < ε →
          ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal q),
            (∀ N : ℕ, ‖tailLp x N‖ ≤ e N) ∧
            (∀ n : ℕ, |x n| ≤ M n) ∧
            (∀ i ∈ I', |∑' n : ℕ, a i n * x n - b i| < ε)) := by
  have h2_toReal : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  have h2_pos : (0 : ℝ) < (ENNReal.ofReal 2).toReal := by rw [h2_toReal]; norm_num
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) (4 / 3 : ℝ) := by
    have h :=
      hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    norm_num at h
    exact h
  have hhalf : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have ha_mem : ∀ i : ℕ, Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (i + n)) (.ofReal 2) := by
    intro i
    refine (memℓp_gen_iff h2_pos).mpr ?_
    have hpow :
        (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ (i + n)‖ ^ (ENNReal.ofReal 2).toReal) =
          fun n : ℕ ↦ (1 / 4 : ℝ) ^ i * (1 / 4 : ℝ) ^ n := by
      ext n
      rw [h2_toReal, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, pow_add,
        mul_pow, hhalf i, hhalf n]
    rw [hpow]
    exact hgeom.summable.mul_left _
  have hx_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (.ofReal 2) := by
    simpa using ha_mem 0
  let M : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n + 1 / 2
  have hM : ∀ n : ℕ, 0 < M n := fun n ↦ by positivity
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) (.ofReal 2) :=
    fun i ↦ ⟨fun n ↦ (1 / 2 : ℝ) ^ (i + n), ha_mem i⟩
  let b : ℕ → ℝ := fun i ↦ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ i
  let x₀ : lp (fun _ : ℕ ↦ ℝ) (.ofReal 2) := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hx_mem⟩
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hzero := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) (.ofReal 2) ↦ z 0) h0
    simp [x₀] at hzero
  have hx₀_sol : ∀ i : ℕ, ∑' n : ℕ, a i n * x₀ n = b i := by
    intro i
    have hprod :
        (fun n : ℕ ↦ a i n * x₀ n) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ i * (1 / 4 : ℝ) ^ n := by
      ext n
      simp only [a, x₀]
      rw [pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hprod, tsum_mul_left, hgeom.tsum_eq, mul_comm]
  have hx₀_bound : ∀ n : ℕ, |x₀ n| ≤ M n := by
    intro n
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    change |(1 / 2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n + 1 / 2
    rw [abs_of_nonneg hnonneg]
    linarith
  have htwo :
      ∃ e : ℕ → ℝ, (∀ N : ℕ, 0 < e N) ∧ Filter.Tendsto e Filter.atTop (nhds 0) ∧
        ∀ (I' : Finset ℕ) {ε : ℝ}, 0 < ε →
          ∃ x : lp (fun _ : ℕ ↦ ℝ) (.ofReal 2),
            (∀ N : ℕ, ‖tailLp x N‖ ≤ e N) ∧
            (∀ n : ℕ, |x n| ≤ M n) ∧
            (∀ i ∈ I', |∑' n : ℕ, a i n * x n - b i| < ε) :=
    (epsilon_approx_lp_iff Real.HolderConjugate.two_two M hM a b).mp
      ⟨x₀, hx₀_sol, hx₀_bound⟩
  refine ⟨2, 2, Real.HolderConjugate.two_two, M, hM, ℕ, inferInstance, a, b,
    ⟨0, by simp [b]⟩, ⟨x₀, hx₀_ne, hx₀_sol, hx₀_bound⟩, htwo⟩

end Nonvacuity

end Papers.arxiv_2405_04552
