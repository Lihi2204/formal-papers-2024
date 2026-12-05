module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Gothwal, "More on the (uniform)
   Mazur intersection property", arXiv:2404.11970, https://arxiv.org/abs/2404.11970, DOI:
   https://doi.org/10.4064/sm231207-19-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2404_11970.SliceModulus

import PaperLib.Analysis.NormedSpace.LpDirectSum.Dual
import PaperLib.Analysis.NormedSpace.LpDirectSum.UniformConvex
import PaperLib.Analysis.NormedSpace.MazurIntersection.Characterizations
import PaperLib.Analysis.NormedSpace.MazurIntersection.ModulusConvexity
import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Stability of the UMIP Under $\ell^p$-Sums (`arXiv:2404.11970`, Section 6)

This module formalizes Section 6 (Stability of the UMIP under $\ell_p$ sum) of Deepak Gothwal,
*More on the (Uniform) Mazur Intersection Property* (`arXiv:2404.11970`).

## Main declarations

* `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_lp_iff` and
  `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_lp_nat_iff`: Day–Gothwal
  characterization of UMIP for dependent $\ell^p$-direct sums `lp X p` (`1 < p < ∞`) over arbitrary
  nonempty index types and over `ℕ`.
* `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_lp_const_iff` and
  `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_lp_nat_const_iff`:
  constant-fiber characterization showing $\ell_p(X)$ has UMIP if and only if $X$ has UMIP.
* `Papers.arxiv_2404_11970.lp_nat_euclideanSpace_fin_two_umip_witness`: concrete
  infinite-dimensional witness showing `lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2` has UMIP and
  strictly positive slice-distance modulus on `(0, 1)`.

## Source correspondence

- `main.tex`, Section 6, `\label{thm10}` (lines 841–843):
  `hasUniformMazurIntersectionProperty_lp_iff`,
  `hasUniformMazurIntersectionProperty_lp_nat_iff`.
- Corollary (lines 980–982): `hasUniformMazurIntersectionProperty_lp_const_iff`,
  `hasUniformMazurIntersectionProperty_lp_nat_const_iff`.

## Formalization Notes

None for Section 6. The converse direction of `\label{thm10}` invokes the coordinatewise
uniform slice bound at radius `t / 8` and uses a dual-norm rescaling (`h_i = (‖f_i‖ / ‖g_i‖) • g_i`
when `g_i ≠ 0`, `f_i` when `g_i = 0`) together with `ob2` on `lp ℝ q`.
-/

public section

noncomputable section

open Metric Set Bornology NormedSpace
open scoped ENNReal

namespace Papers.arxiv_2404_11970

section PrivateHelpers

private lemma exists_strongDual_norm_eq_one_lp (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ∃ f : StrongDual ℝ E, ‖f‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f, hf⟩ := unitSupportSet_nonempty hx
  exact ⟨f, (mem_unitSupportSet_iff.mp hf).1⟩

private lemma sliceDistModulus_bddBelow_lp (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) :
    BddBelow {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = sliceDistModulusAt f t} :=
  ⟨0, fun _ ⟨f, _, hr⟩ ↦ hr ▸ sliceDistModulusAt_nonneg f t⟩

private lemma sliceDistModulusAt_bddAbove_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t} :=
  ⟨2, fun _ ⟨_, hx, hr⟩ ↦ hr ▸ sliceDistModulusAtVec_le_two f hx.le t⟩

private lemma one_sub_le_sliceDistModulusAt_of_subset_lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {x : E} (hx1 : ‖x‖ = 1) {α t : ℝ}
    (ht1 : t ≤ 1) (hslice : weakStarUnitBallSlice E x α ⊆ ball f t) :
    1 - α ≤ sliceDistModulusAt f t := by
  have hle : 1 - α ≤ sliceDistModulusAtVec f x t := by
    rw [sliceDistModulusAtVec_def]
    refine le_csInf ⟨1, ⟨0, by simp, by simpa [hf] using ht1, by simp⟩⟩ ?_
    rintro _ ⟨g, hg, _, rfl⟩
    by_contra! hlt
    have hg_ball := hslice (mem_weakStarUnitBallSlice_iff.mpr ⟨hg, by linarith⟩)
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hg_ball; linarith
  refine hle.trans ?_
  rw [sliceDistModulusAt_def]
  exact le_csSup (sliceDistModulusAt_bddAbove_lp f t) ⟨x, hx1, rfl⟩

private lemma lp_nontrivial_of_nonempty {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, Nontrivial (X i)] (p : ℝ≥0∞) :
    Nontrivial (lp X p) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨v, hv⟩ := exists_ne (0 : X i₀)
  refine ⟨⟨lp.single p i₀ v, 0, fun heq ↦ hv ?_⟩⟩
  simpa using congrArg (fun u : lp X p ↦ u i₀) heq

private lemma lp_norm_eq_of_coord_norm_eq {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_pos : 0 < p.toReal) (u : lp E p) (v : lp F p)
    (hcoord : ∀ i, ‖u i‖ = ‖v i‖) : ‖u‖ = ‖v‖ := by
  have hsum : ‖u‖ ^ p.toReal = ‖v‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp_pos u, lp.norm_rpow_eq_tsum hp_pos v]
    exact tsum_congr fun i ↦ by rw [hcoord i]
  exact Real.rpow_left_injOn hp_pos.ne' (norm_nonneg u) (norm_nonneg v) hsum

private lemma lp_update_coord {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_pos : 0 < p.toReal) (u₀ : lp E p) (k : ι) (v : E k)
    (hv : ‖v‖ = ‖u₀ k‖) :
    ∃ u : lp E p, u k = v ∧ (∀ i ≠ k, u i = u₀ i) ∧ ‖u‖ = ‖u₀‖ := by
  classical
  let u : lp E p := u₀ + lp.single p k (v - u₀ k)
  have huk : u k = v := by
    dsimp only [u]; rw [lp.coeFn_add, Pi.add_apply, lp.single_apply_self]; abel
  have hune : ∀ i ≠ k, u i = u₀ i := fun i hik ↦ by
    dsimp only [u]; rw [lp.coeFn_add, Pi.add_apply, lp.single_apply_ne p k _ hik, add_zero]
  refine ⟨u, huk, hune, lp_norm_eq_of_coord_norm_eq hp_pos u u₀ fun i ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; rw [huk, hv]
  · rw [hune i hik]

private lemma rpow_mul_rpow_div_eq {a p q : ℝ} (ha : 0 < a) (hpq : p.HolderConjugate q) :
    a * a ^ (q / p) = a ^ q := by
  calc a * a ^ (q / p) = a ^ (1 : ℝ) * a ^ (q / p) := by rw [Real.rpow_one]
    _ = a ^ (1 + q / p) := (Real.rpow_add ha _ _).symm
    _ = a ^ q := by rw [add_comm, hpq.symm.div_conj_eq_sub_one, sub_add_cancel]

private lemma tsum_dual_apply_le {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {p q : ℝ≥0∞} (hpq : p.toReal.HolderConjugate q.toReal)
    (g : lp (fun i ↦ StrongDual ℝ (X i)) q) (z : lp X p) :
    (Summable fun i ↦ g i (z i)) ∧ ∑' i, g i (z i) ≤ ‖g‖ * ‖z‖ := by
  have hsum_norm : Summable fun i ↦ ‖g i‖ * ‖z i‖ := by
    simpa [Real.norm_eq_abs] using lp.summable_mul hpq.symm (lp.toNorm g) (lp.toNorm z)
  have hsum_g : Summable fun i ↦ g i (z i) :=
    hsum_norm.of_norm_bounded fun i ↦ (by simpa [Real.norm_eq_abs] using (g i).le_opNorm (z i))
  refine ⟨hsum_g, ?_⟩
  calc ∑' i, g i (z i) ≤ ∑' i, ‖g i‖ * ‖z i‖ :=
        hsum_g.tsum_le_tsum (fun i ↦ (le_abs_self _).trans ((g i).le_opNorm (z i))) hsum_norm
    _ ≤ ‖lp.toNorm g‖ * ‖lp.toNorm z‖ := by
        simpa [Real.norm_eq_abs] using
          lp.tsum_mul_le_mul_norm' hpq.symm (lp.toNorm g) (lp.toNorm z)
    _ = ‖g‖ * ‖z‖ := by rw [lp.norm_toNorm, lp.norm_toNorm]

private lemma lp_umip_qcd_transfer {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hqcd : IsUniformlyQuasicontinuousDuality (lp X p)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ι, ∀ fk : StrongDual ℝ (X k), ‖fk‖ = 1 →
      ∃ zk : X k, ‖zk‖ = 1 ∧ ∀ yk : X k, ‖yk‖ = 1 → ‖zk - yk‖ < δ →
        ∀ hk ∈ unitSupportSet (X k) yk, ‖fk - hk‖ < ε := by
  classical
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_pos := hpq.pos; have hq_pos := hpq.symm.pos
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_ne0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  rw [isUniformlyQuasicontinuousDuality_def] at hqcd
  obtain ⟨δ, hδ, hlp⟩ := hqcd (ε / 2) (half_pos hε0)
  refine ⟨δ, hδ, fun k fk hfk ↦ ?_⟩
  let e := lp.sumDualEquiv ℝ X q p hp_top
  let f_lp : lp (fun i ↦ StrongDual ℝ (X i)) q := lp.single q k fk
  let F : StrongDual ℝ (lp X p) := e f_lp
  have hF_norm : ‖F‖ = 1 := by
    change ‖e (lp.single q k fk)‖ = 1
    rw [e.norm_map, lp.norm_single (E := fun i ↦ StrongDual ℝ (X i))
      (zero_lt_one.trans hq1) k fk, hfk]
  obtain ⟨x, hx_norm, hx_qcd⟩ := hlp F hF_norm
  obtain ⟨G₀, hG₀_mem⟩ := unitSupportSet_nonempty hx_norm
  have hFG₀ : ‖F - G₀‖ < ε / 2 := hx_qcd x hx_norm (by simpa using hδ) G₀ hG₀_mem
  rw [mem_unitSupportSet_iff] at hG₀_mem
  let g₀ : lp (fun i ↦ StrongDual ℝ (X i)) q := e.symm G₀
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [show g₀ = e.symm G₀ from rfl, e.symm.norm_map, hG₀_mem.1]
  have hdist_k (g : lp (fun i ↦ StrongDual ℝ (X i)) q) (G : StrongDual ℝ (lp X p))
      (hG : e g = G) : ‖fk - g k‖ ≤ ‖F - G‖ := by
    have h1 : ‖(f_lp - g) k‖ ≤ ‖f_lp - g‖ := lp.norm_apply_le_norm hq_ne0 (f_lp - g) k
    have h2 : (f_lp - g) k = fk - g k := by
      rw [lp.coeFn_sub, Pi.sub_apply, show f_lp = lp.single q k fk from rfl, lp.single_apply_self]
    have h3 : ‖f_lp - g‖ = ‖F - G‖ := by rw [← e.norm_map (f_lp - g), map_sub, hG]
    rwa [h2, h3] at h1
  have hxg₀ : RCLike.re (∑' i, g₀ i (x i)) = 1 := by
    have hsum : (∑' i, g₀ i (x i)) = G₀ x := by
      rw [← lp.sumDualEquiv_apply hp_top g₀ x]
      exact congrArg (fun φ : StrongDual ℝ (lp X p) ↦ φ x) (e.apply_symm_apply G₀)
    simpa only [RCLike.re_to_real] using hsum.trans hG₀_mem.2
  have hhold := lp.apply_eq_norm_mul_and_norm_rpow_eq_of_unit_pairing hp_top hq_top hx_norm hg₀_norm
    hxg₀
  have hfk_g₀k : ‖fk - g₀ k‖ < ε / 2 := (hdist_k g₀ G₀ (e.apply_symm_apply G₀)).trans_lt hFG₀
  have h1_g₀k : 1 - ‖g₀ k‖ < ε / 2 := by
    have := norm_sub_norm_le fk (g₀ k); rw [hfk] at this; linarith
  have hg₀k_pos : 0 < ‖g₀ k‖ := by linarith
  have hg₀k_le1 : ‖g₀ k‖ ≤ 1 := by simpa [hg₀_norm] using lp.norm_apply_le_norm hq_ne0 g₀ k
  have hxk_pos : 0 < ‖x k‖ := by
    by_contra! hle
    have hxk0 : ‖x k‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hpow := (hhold k).2
    rw [hxk0, Real.zero_rpow hp_pos.ne'] at hpow
    exact (Real.rpow_pos_of_pos hg₀k_pos q.toReal).ne' hpow.symm
  let zk : X k := ‖x k‖⁻¹ • x k
  have hzk_norm : ‖zk‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxk_pos.le), inv_mul_cancel₀ hxk_pos.ne']
  refine ⟨zk, hzk_norm, fun yk hyk_norm hzy hk hhk ↦ ?_⟩
  rw [mem_unitSupportSet_iff] at hhk
  obtain ⟨u, hu_k, hu_ne, hu_norm_eq⟩ := lp_update_coord hp_pos x k (‖x k‖ • yk)
    (by rw [norm_smul, Real.norm_of_nonneg hxk_pos.le, hyk_norm, mul_one])
  have hxu_lt : ‖x - u‖ < δ := by
    have hsub : x - u = lp.single p k (‖x k‖ • (zk - yk)) := by
      ext i; by_cases hik : i = k
      · subst hik; rw [lp.coeFn_sub, Pi.sub_apply, hu_k, lp.single_apply_self, smul_sub,
          show ‖x i‖ • zk = x i from by simp [zk, smul_smul, mul_inv_cancel₀ hxk_pos.ne']]
      · rw [lp.coeFn_sub, Pi.sub_apply, hu_ne i hik, sub_self, lp.single_apply_ne p k _ hik]
    rw [hsub, lp.norm_single (zero_lt_one.trans hp1), norm_smul, Real.norm_of_nonneg hxk_pos.le]
    have hxk_le1 : ‖x k‖ ≤ 1 := by simpa [hx_norm] using lp.norm_apply_le_norm hp_ne0 x k
    calc ‖x k‖ * ‖zk - yk‖ ≤ 1 * ‖zk - yk‖ := mul_le_mul_of_nonneg_right hxk_le1 (norm_nonneg _)
      _ < δ := by rwa [one_mul]
  obtain ⟨g', hg'_k, hg'_ne, hg'_norm_eq⟩ := lp_update_coord hq_pos g₀ k (‖g₀ k‖ • hk)
    (by rw [norm_smul, Real.norm_of_nonneg hg₀k_pos.le, hhk.1, mul_one])
  let G' : StrongDual ℝ (lp X p) := e g'
  have hG'_mem : G' ∈ unitSupportSet (lp X p) u := by
    refine mem_unitSupportSet_iff.mpr
      ⟨by rw [show G' = e g' from rfl, e.norm_map, hg'_norm_eq, hg₀_norm], ?_⟩
    rw [show G' = e g' from rfl, lp.sumDualEquiv_apply hp_top g' u]
    have htsum_eq : ∑' i, g' i (u i) = ∑' i, g₀ i (x i) := by
      refine tsum_congr fun i ↦ ?_
      by_cases hik : i = k
      · subst hik; rw [hg'_k, hu_k, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hhk.2, mul_one]
        simpa using (hhold i).1.symm
      · rw [hg'_ne i hik, hu_ne i hik]
    rw [htsum_eq]; simpa only [RCLike.re_to_real] using hxg₀
  have hFG' : ‖F - G'‖ < ε / 2 := hx_qcd u (hu_norm_eq.trans hx_norm) hxu_lt G' hG'_mem
  have hfk_mul : ‖fk - ‖g₀ k‖ • hk‖ < ε / 2 := by
    rw [← hg'_k]; exact (hdist_k g' G' rfl).trans_lt hFG'
  have hmul_hk : ‖‖g₀ k‖ • hk - hk‖ < ε / 2 := by
    have heq : ‖g₀ k‖ • hk - hk = (‖g₀ k‖ - 1) • hk := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, hhk.1, mul_one, abs_of_nonpos (by linarith)]; linarith
  calc ‖fk - hk‖ = ‖(fk - ‖g₀ k‖ • hk) + (‖g₀ k‖ • hk - hk)‖ := by congr 1; abel
    _ ≤ ‖fk - ‖g₀ k‖ • hk‖ + ‖‖g₀ k‖ • hk - hk‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfk_mul hmul_hk
    _ = ε := add_halves ε

private lemma lp_slice_equal_norm_bound {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) {t β₀ : ℝ} (ht0 : 0 < t) (hβ₀ : 0 < β₀)
    {f h : lp (fun i ↦ StrongDual ℝ (X i)) q} (hf : ‖f‖ = 1)
    (hnorm_eq : ∀ i, ‖h i‖ = ‖f i‖) (hfh : t / 2 ≤ ‖f - h‖)
    {x : ∀ i, X i} (hx_norm : ∀ i, f i ≠ 0 → ‖x i‖ = 1)
    (hx_mod : ∀ i, f i ≠ 0 → ∀ u : StrongDual ℝ (X i), ‖u‖ ≤ 1 →
      t / 8 ≤ ‖‖f i‖⁻¹ • f i - u‖ → β₀ < 1 - u (x i))
    {z : lp X p} (hz_zero : ∀ i, f i = 0 → z i = 0)
    (hz_nz : ∀ i, f i ≠ 0 → z i = (‖f i‖ ^ (q.toReal / p.toReal)) • x i) :
    ∑' i, h i (z i) ≤ 1 - β₀ * (3 * t / 16) ^ q.toReal := by
  classical
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hq_pos := hpq.symm.pos; have hq_gt1 := hpq.symm.lt
  have hq_sum_f : Summable fun i ↦ ‖f i‖ ^ q.toReal := (lp.hasSum_norm hq_pos f).summable
  have hq_sum_fh : Summable fun i ↦ ‖f i - h i‖ ^ q.toReal :=
    (lp.hasSum_norm hq_pos (f - h)).summable
  let pA (i : ι) : Prop := (t / 8) * ‖f i‖ < ‖f i - h i‖
  let fA : ι → ℝ := fun i ↦ if pA i then ‖f i - h i‖ ^ q.toReal else 0
  let fB : ι → ℝ := fun i ↦ if pA i then 0 else ‖f i - h i‖ ^ q.toReal
  let bA : ι → ℝ := fun i ↦ if pA i then ‖f i‖ ^ q.toReal else 0
  have hfA_sum : Summable fA := hq_sum_fh.of_nonneg_of_le
    (fun i ↦ by dsimp [fA]; split_ifs <;> positivity)
    (fun i ↦ by dsimp [fA]; split_ifs <;> [exact le_rfl; positivity])
  have hfB_sum : Summable fB := hq_sum_fh.of_nonneg_of_le
    (fun i ↦ by dsimp [fB]; split_ifs <;> positivity)
    (fun i ↦ by dsimp [fB]; split_ifs <;> [positivity; exact le_rfl])
  have hbA_sum : Summable bA := hq_sum_f.of_nonneg_of_le
    (fun i ↦ by dsimp [bA]; split_ifs <;> positivity)
    (fun i ↦ by dsimp [bA]; split_ifs <;> [exact le_rfl; positivity])
  have hsplit_fh : ∑' i, fA i + ∑' i, fB i = ‖f - h‖ ^ q.toReal := by
    rw [← hfA_sum.tsum_add hfB_sum, lp.norm_rpow_eq_tsum hq_pos (f - h)]
    exact tsum_congr fun i ↦ by dsimp [fA, fB]; split_ifs <;> simp
  have hfB_le : ∑' i, fB i ≤ (t / 8) ^ q.toReal := by
    have hpt : ∀ i, fB i ≤ (t / 8) ^ q.toReal * ‖f i‖ ^ q.toReal := fun i ↦ by
      dsimp [fB]; split_ifs with hp
      · positivity
      · dsimp [pA] at hp; push Not at hp
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hp hq_pos.le
    calc ∑' i, fB i ≤ ∑' i, (t / 8) ^ q.toReal * ‖f i‖ ^ q.toReal :=
          hfB_sum.tsum_le_tsum hpt (hq_sum_f.mul_left _)
      _ = (t / 8) ^ q.toReal := by
          rw [tsum_mul_left, ← lp.norm_rpow_eq_tsum hq_pos f, hf, Real.one_rpow, mul_one]
  have hfA_ge : (3 * t / 8) ^ q.toReal ≤ ∑' i, fA i := by
    have hpow_fh : (t / 2) ^ q.toReal ≤ ‖f - h‖ ^ q.toReal :=
      Real.rpow_le_rpow (by positivity) hfh hq_pos.le
    have hr1 : (3 / 4 : ℝ) ^ q.toReal ≤ 3 / 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq_gt1.le
    have hr2 : (1 / 4 : ℝ) ^ q.toReal ≤ 1 / 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq_gt1.le
    have hmul := mul_le_mul_of_nonneg_left
      (show (3 / 4 : ℝ) ^ q.toReal ≤ 1 - (1 / 4 : ℝ) ^ q.toReal by linarith)
      (Real.rpow_nonneg (by positivity : 0 ≤ t / 2) q.toReal)
    rw [← Real.mul_rpow (by positivity) (by norm_num), mul_sub, mul_one,
      ← Real.mul_rpow (by positivity) (by norm_num), show (t / 2) * (3 / 4) = 3 * t / 8 by ring,
      show (t / 2) * (1 / 4) = t / 8 by ring] at hmul
    linarith
  have hbA_ge : (3 * t / 16) ^ q.toReal ≤ ∑' i, bA i := by
    have hpt : ∀ i, fA i ≤ 2 ^ q.toReal * bA i := fun i ↦ by
      dsimp [fA, bA]; split_ifs
      · rw [← Real.mul_rpow zero_le_two (norm_nonneg _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
        calc ‖f i - h i‖ ≤ ‖f i‖ + ‖h i‖ := norm_sub_le _ _
          _ = 2 * ‖f i‖ := by rw [hnorm_eq i]; ring
      · positivity
    have hsum_le : ∑' i, fA i ≤ 2 ^ q.toReal * ∑' i, bA i := by
      simpa [tsum_mul_left] using hfA_sum.tsum_le_tsum hpt (hbA_sum.mul_left _)
    have h2pos : 0 < (2 : ℝ) ^ q.toReal := Real.rpow_pos_of_pos zero_lt_two q.toReal
    calc (3 * t / 16) ^ q.toReal = (3 * t / 8) ^ q.toReal / 2 ^ q.toReal := by
          rw [← Real.div_rpow (by positivity) zero_le_two]; congr 1; ring
      _ ≤ (∑' i, fA i) / 2 ^ q.toReal := div_le_div_of_nonneg_right hfA_ge h2pos.le
      _ ≤ ∑' i, bA i := (div_le_iff₀ h2pos).mpr (by linarith)
  have hpoint : ∀ i, h i (z i) ≤ ‖f i‖ ^ q.toReal - β₀ * bA i := fun i ↦ by
    by_cases hfi : f i = 0
    · have hfi0 : ‖f i‖ = 0 := by rw [hfi, norm_zero]
      have hhi0 : h i = 0 := norm_eq_zero.mp (by rw [hnorm_eq i, hfi0])
      have hpA_false : ¬ pA i := by
        dsimp [pA]; rw [hfi, hhi0, sub_zero, norm_zero, mul_zero]; exact lt_irrefl 0
      dsimp [bA]
      rw [hz_zero i hfi, map_zero, ite_eq_right (fun h ↦ absurd h hpA_false), hfi0,
        Real.zero_rpow hq_pos.ne']; norm_num
    · have hfi_pos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
      have hpow_mul : ‖f i‖ ^ (q.toReal / p.toReal) * ‖f i‖ = ‖f i‖ ^ q.toReal := by
        rw [mul_comm]; exact rpow_mul_rpow_div_eq hfi_pos hpq
      have hcoeff_nn : 0 ≤ ‖f i‖ ^ (q.toReal / p.toReal) := by positivity
      rw [hz_nz i hfi, map_smul, smul_eq_mul]; dsimp [bA]; split_ifs with hp
      · have hsep : t / 8 ≤ ‖‖f i‖⁻¹ • f i - ‖f i‖⁻¹ • h i‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le),
            inv_mul_eq_div, le_div_iff₀ hfi_pos]; exact hp.le
        have hu1 : ‖‖f i‖⁻¹ • h i‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le), hnorm_eq i,
            inv_mul_cancel₀ hfi_pos.ne']
        have hlt := hx_mod i hfi (‖f i‖⁻¹ • h i) hu1 hsep
        rw [smul_apply, smul_eq_mul] at hlt
        have hhx : h i (x i) ≤ ‖f i‖ * (1 - β₀) := by
          have h2 := mul_le_mul_of_nonneg_left (show ‖f i‖⁻¹ * h i (x i) ≤ 1 - β₀ by linarith)
            hfi_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hfi_pos.ne', one_mul] at h2
        calc ‖f i‖ ^ (q.toReal / p.toReal) * h i (x i)
            ≤ ‖f i‖ ^ (q.toReal / p.toReal) * (‖f i‖ * (1 - β₀)) :=
              mul_le_mul_of_nonneg_left hhx hcoeff_nn
          _ = ‖f i‖ ^ q.toReal - β₀ * ‖f i‖ ^ q.toReal := by rw [← mul_assoc, hpow_mul]; ring
      · have hhx : h i (x i) ≤ ‖f i‖ :=
          (le_abs_self _).trans (((h i).le_opNorm _).trans_eq
            (by rw [hnorm_eq i, hx_norm i hfi, mul_one]))
        calc ‖f i‖ ^ (q.toReal / p.toReal) * h i (x i)
            ≤ ‖f i‖ ^ (q.toReal / p.toReal) * ‖f i‖ := mul_le_mul_of_nonneg_left hhx hcoeff_nn
          _ = ‖f i‖ ^ q.toReal - β₀ * 0 := by rw [hpow_mul, mul_zero, sub_zero]
  calc ∑' i, h i (z i) ≤ ∑' i, (‖f i‖ ^ q.toReal - β₀ * bA i) :=
        (tsum_dual_apply_le hpq h z).1.tsum_le_tsum hpoint (hq_sum_f.sub (hbA_sum.mul_left β₀))
    _ = 1 - β₀ * ∑' i, bA i := by
        rw [hq_sum_f.tsum_sub (hbA_sum.mul_left β₀), tsum_mul_left,
          ← lp.norm_rpow_eq_tsum hq_pos f, hf, Real.one_rpow]
    _ ≤ 1 - β₀ * (3 * t / 16) ^ q.toReal := by gcongr

private lemma lp_toNorm_sub_lt_of_tsum_gt {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hq1 : 1 < q)
    {f g : lp (fun i ↦ StrongDual ℝ (X i)) q} (hf : ‖f‖ = 1) (hg : ‖g‖ ≤ 1)
    {z : lp X p} (hz : ‖z‖ = 1) {x : ∀ i, X i} (hx_norm : ∀ i, f i ≠ 0 → ‖x i‖ = 1)
    (hz_nz : ∀ i, f i ≠ 0 → z i = (‖f i‖ ^ (q.toReal / p.toReal)) • x i)
    {α : ℝ}
    (hgt : 1 - 2 * TauCeti.modulusOfConvexity (lp (fun _ : ι ↦ ℝ) q) α < ∑' i, g i (z i)) :
    ‖lp.toNorm f - lp.toNorm g‖ < α := by
  have : UniformConvexSpace (lp (fun _ : ι ↦ ℝ) q) := lp.uniformConvexSpace_rclike hq1 hq_top
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hq_pos := hpq.symm.pos
  have hFu : ∑' i, lp.toNorm f i * lp.toNorm z i = 1 := by
    have hpt : ∀ i, lp.toNorm f i * lp.toNorm z i = ‖f i‖ ^ q.toReal := fun i ↦ by
      have h1 : lp.toNorm f i = ‖f i‖ := rfl; have h2 : lp.toNorm z i = ‖z i‖ := rfl
      rw [h1, h2]
      by_cases hfi : f i = 0
      · rw [hfi, norm_zero, zero_mul, Real.zero_rpow hq_pos.ne']
      · have hfi_pos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
        rw [hz_nz i hfi, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hfi_pos.le _),
          hx_norm i hfi, mul_one]
        exact rpow_mul_rpow_div_eq hfi_pos hpq
    rw [tsum_congr hpt, ← lp.norm_rpow_eq_tsum hq_pos f, hf, Real.one_rpow]
  have hsum_F : Summable fun i ↦ lp.toNorm f i * lp.toNorm z i := by
    simpa [Real.norm_eq_abs] using lp.summable_mul hpq.symm (lp.toNorm f) (lp.toNorm z)
  have hsum_G : Summable fun i ↦ lp.toNorm g i * lp.toNorm z i := by
    simpa [Real.norm_eq_abs] using lp.summable_mul hpq.symm (lp.toNorm g) (lp.toNorm z)
  have hGu : ∑' i, g i (z i) ≤ ∑' i, lp.toNorm g i * lp.toNorm z i :=
    (tsum_dual_apply_le hpq g z).1.tsum_le_tsum
      (fun i ↦ (le_abs_self _).trans ((g i).le_opNorm (z i))) hsum_G
  have hsum_FG : ∑' i, lp.toNorm f i * lp.toNorm z i + ∑' i, lp.toNorm g i * lp.toNorm z i ≤
      ‖lp.toNorm f + lp.toNorm g‖ := by
    have hadd : ∀ i, lp.toNorm f i * lp.toNorm z i + lp.toNorm g i * lp.toNorm z i =
        ‖(lp.toNorm f + lp.toNorm g) i‖ * ‖lp.toNorm z i‖ := fun i ↦ by
      have h1 : (lp.toNorm f + lp.toNorm g) i = lp.toNorm f i + lp.toNorm g i := rfl
      have hna : ‖(lp.toNorm f + lp.toNorm g) i‖ = lp.toNorm f i + lp.toNorm g i := by
        rw [h1]; exact Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hnz : ‖lp.toNorm z i‖ = lp.toNorm z i := Real.norm_of_nonneg (norm_nonneg _)
      rw [hna, hnz, add_mul]
    rw [← hsum_F.tsum_add hsum_G, tsum_congr hadd]
    calc ∑' i, ‖(lp.toNorm f + lp.toNorm g) i‖ * ‖lp.toNorm z i‖
        ≤ ‖lp.toNorm f + lp.toNorm g‖ * ‖lp.toNorm z‖ :=
          lp.tsum_mul_le_mul_norm' hpq.symm (lp.toNorm f + lp.toNorm g) (lp.toNorm z)
      _ = ‖lp.toNorm f + lp.toNorm g‖ := by rw [lp.norm_toNorm, hz, mul_one]
  by_contra! hge
  have hmod := TauCeti.modulusOfConvexity_le (lp (fun _ : ι ↦ ℝ) q)
    (by rw [lp.norm_toNorm, hf]) (by rw [lp.norm_toNorm]; exact hg) hge
  linarith

private lemma norm_sub_rescale_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) {v : V} (hv : v ≠ 0) : ‖v - (a / ‖v‖) • v‖ = |a - ‖v‖| := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have heq : v - (a / ‖v‖) • v = ((‖v‖ - a) / ‖v‖) • v := by
    rw [sub_div, div_self hv_pos.ne', sub_smul, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hv_pos,
    div_mul_cancel₀ _ hv_pos.ne', abs_sub_comm]

private lemma lp_rescale_exists {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {q : ℝ≥0∞}
    (f g : lp (fun i ↦ StrongDual ℝ (X i)) q) :
    ∃ h : lp (fun i ↦ StrongDual ℝ (X i)) q,
      (∀ i, ‖h i‖ = ‖f i‖) ∧ ∀ i, ‖g i - h i‖ = |‖f i‖ - ‖g i‖| := by
  have hex : ∀ i, ∃ u : StrongDual ℝ (X i), ‖u‖ = ‖f i‖ ∧ ‖g i - u‖ = |‖f i‖ - ‖g i‖| := by
    intro i; by_cases hgi : g i = 0
    · exact ⟨f i, rfl, by rw [hgi, zero_sub, norm_neg, norm_zero, sub_zero,
        abs_of_nonneg (norm_nonneg _)]⟩
    · have hgi_pos : 0 < ‖g i‖ := norm_pos_iff.mpr hgi
      refine ⟨(‖f i‖ / ‖g i‖) • g i, ?_, norm_sub_rescale_eq ‖f i‖ hgi⟩
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hgi_pos.le),
        div_mul_cancel₀ _ hgi_pos.ne']
  choose h_fun hh_norm hdiff using hex
  obtain ⟨h, hh_eq⟩ : ∃ h : lp (fun i ↦ StrongDual ℝ (X i)) q, ∀ i, h i = h_fun i :=
    ⟨⟨h_fun, (lp.memℓp f).mono' fun i ↦ (hh_norm i).le⟩, fun _ ↦ rfl⟩
  exact ⟨h, fun i ↦ (congrArg norm (hh_eq i)).trans (hh_norm i),
    fun i ↦ by rw [hh_eq i, hdiff i]⟩

private lemma lp_rescale_to_norm_eq {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_pos : 0 < q.toReal)
    (f g : lp (fun i ↦ StrongDual ℝ (X i)) q) :
    ∃ h : lp (fun i ↦ StrongDual ℝ (X i)) q,
      (∀ i, ‖h i‖ = ‖f i‖) ∧ ‖g - h‖ = ‖lp.toNorm f - lp.toNorm g‖ := by
  obtain ⟨h, hh_norm, hdiff⟩ := lp_rescale_exists f g
  refine ⟨h, hh_norm,
    lp_norm_eq_of_coord_norm_eq hq_pos (g - h) (lp.toNorm f - lp.toNorm g) fun i ↦ ?_⟩
  have h1 : (g - h) i = g i - h i := rfl
  have h2 : (lp.toNorm f - lp.toNorm g) i = ‖f i‖ - ‖g i‖ := rfl
  rw [h1, h2, hdiff i, Real.norm_eq_abs]

private lemma lp_slice_general_bound {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, Nontrivial (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hinf : ∀ s : ℝ, 0 < s → s < 1 → 0 < ⨅ i, sliceDistModulus (X i) s)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : StrongDual ℝ (lp X p), ‖F‖ = 1 →
      ∃ z : lp X p, ‖z‖ = 1 ∧ ∀ G : StrongDual ℝ (lp X p), ‖G‖ ≤ 1 →
        t ≤ ‖F - G‖ → c ≤ 1 - G z := by
  classical
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_pos := hpq.pos; have hq_pos := hpq.symm.pos
  have : UniformConvexSpace (lp (fun _ : ι ↦ ℝ) q) := lp.uniformConvexSpace_rclike hq1 hq_top
  have : Nontrivial (lp (fun _ : ι ↦ ℝ) q) := lp_nontrivial_of_nonempty q
  let s : ℝ := t / 8
  let β₀ : ℝ := (⨅ i, sliceDistModulus (X i) s) / 2
  have hβ₀_pos : 0 < β₀ := half_pos (hinf s (by positivity) (by dsimp [s]; linarith))
  let C : ℝ := β₀ * (3 * t / 16) ^ q.toReal
  have hC_pos : 0 < C := mul_pos hβ₀_pos (Real.rpow_pos_of_pos (by positivity) q.toReal)
  let α : ℝ := min (t / 3) (C / 3)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_lt_half : α < t / 2 := (min_le_left _ _).trans_lt (by linarith)
  let δq : ℝ := TauCeti.modulusOfConvexity (lp (fun _ : ι ↦ ℝ) q) α
  have hδq_pos : 0 < δq := TauCeti.modulusOfConvexity_pos (lp (fun _ : ι ↦ ℝ) q) hα_pos
  have hgap_lt_C : 2 * δq + α < C := by
    have := modulusOfConvexity_le_half (E := lp (fun _ : ι ↦ ℝ) q) hα_pos.le
    have : α ≤ C / 3 := min_le_right _ _; linarith
  refine ⟨2 * δq, mul_pos two_pos hδq_pos, fun F hF_norm ↦ ?_⟩
  let e := lp.sumDualEquiv ℝ X q p hp_top
  let f : lp (fun i ↦ StrongDual ℝ (X i)) q := e.symm F
  have hf_norm : ‖f‖ = 1 := by rw [show f = e.symm F from rfl, e.symm.norm_map, hF_norm]
  have hchoice : ∀ i : ι, ∃ xi : X i, f i ≠ 0 →
      ‖xi‖ = 1 ∧ β₀ < sliceDistModulusAtVec (‖f i‖⁻¹ • f i) xi s := by
    intro i; by_cases hfi : f i = 0
    · exact ⟨0, fun h ↦ absurd hfi h⟩
    · have hfi_norm : ‖‖f i‖⁻¹ • f i‖ = 1 := by
        have hpos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hbdd : BddBelow (Set.range fun j ↦ sliceDistModulus (X j) s) :=
        ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ sliceDistModulus_nonneg (X j) s⟩
      have h1 : β₀ * 2 ≤ sliceDistModulus (X i) s := by simpa [β₀] using ciInf_le hbdd i
      have h2 : sliceDistModulus (X i) s ≤ sliceDistModulusAt (‖f i‖⁻¹ • f i) s := by
        rw [sliceDistModulus_def]
        exact csInf_le (sliceDistModulus_bddBelow_lp (X i) s) ⟨‖f i‖⁻¹ • f i, hfi_norm, rfl⟩
      obtain ⟨x₀, hx₀⟩ := exists_norm_eq (X i) zero_le_one
      have hlt_at : β₀ < sliceDistModulusAt (‖f i‖⁻¹ • f i) s := by linarith [hβ₀_pos]
      rw [sliceDistModulusAt_def] at hlt_at
      have hne : {r : ℝ | ∃ x : X i, ‖x‖ = 1 ∧
          r = sliceDistModulusAtVec (‖f i‖⁻¹ • f i) x s}.Nonempty :=
        ⟨sliceDistModulusAtVec (‖f i‖⁻¹ • f i) x₀ s, x₀, hx₀, rfl⟩
      obtain ⟨_, ⟨xi, hxi1, rfl⟩, hxi_gt⟩ := exists_lt_of_lt_csSup hne hlt_at
      exact ⟨xi, fun _ ↦ ⟨hxi1, hxi_gt⟩⟩
  choose x hx using hchoice
  have hz_ex : ∀ i, ∃ zi : X i, ‖zi‖ ^ p.toReal = ‖f i‖ ^ q.toReal ∧
      (f i = 0 → zi = 0) ∧ (f i ≠ 0 → zi = (‖f i‖ ^ (q.toReal / p.toReal)) • x i) := by
    intro i; by_cases hfi : f i = 0
    · exact ⟨0, by rw [hfi, norm_zero, norm_zero, Real.zero_rpow hp_pos.ne',
        Real.zero_rpow hq_pos.ne'], fun _ ↦ rfl, fun h ↦ absurd hfi h⟩
    · refine ⟨(‖f i‖ ^ (q.toReal / p.toReal)) • x i, ?_, fun h ↦ absurd h hfi, fun _ ↦ rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), (hx i hfi).1,
        mul_one, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp_pos.ne']
  choose z_fun hz_rpow hz_zero_fun hz_nz_fun using hz_ex
  obtain ⟨z, hz_eq⟩ : ∃ z : lp X p, ∀ i, z i = z_fun i :=
    ⟨⟨z_fun, (memℓp_gen_iff hp_pos).mpr
      (by simpa only [hz_rpow] using (lp.hasSum_norm hq_pos f).summable)⟩, fun _ ↦ rfl⟩
  have hz_zero : ∀ i, f i = 0 → z i = 0 := fun i hfi ↦ (hz_eq i).trans (hz_zero_fun i hfi)
  have hz_nz : ∀ i, f i ≠ 0 → z i = (‖f i‖ ^ (q.toReal / p.toReal)) • x i :=
    fun i hfi ↦ (hz_eq i).trans (hz_nz_fun i hfi)
  have hz_norm : ‖z‖ = 1 := by
    have hsum : ‖z‖ ^ p.toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum hp_pos z,
        tsum_congr (fun i ↦ by rw [hz_eq i, hz_rpow i] : ∀ i, ‖z i‖ ^ p.toReal = ‖f i‖ ^ q.toReal),
        ← lp.norm_rpow_eq_tsum hq_pos f, hf_norm, Real.one_rpow]
    calc ‖z‖ = (‖z‖ ^ p.toReal) ^ (p.toReal)⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg z) hp_pos.ne').symm
      _ = 1 := by rw [hsum, Real.one_rpow]
  refine ⟨z, hz_norm, fun G hG_norm hFG_dist ↦ ?_⟩
  let g : lp (fun i ↦ StrongDual ℝ (X i)) q := e.symm G
  have hg_norm : ‖g‖ ≤ 1 := by rw [show g = e.symm G from rfl, e.symm.norm_map]; exact hG_norm
  have hfg_dist : t ≤ ‖f - g‖ := by
    rw [show f = e.symm F from rfl, show g = e.symm G from rfl, ← map_sub, e.symm.norm_map]
    exact hFG_dist
  have hGz_eq : G z = ∑' i, g i (z i) := by
    rw [← lp.sumDualEquiv_apply hp_top g z]
    exact (congrArg (fun φ : StrongDual ℝ (lp X p) ↦ φ z) (e.apply_symm_apply G)).symm
  by_contra! hlt
  have hgz_gt : 1 - 2 * δq < ∑' i, g i (z i) := by rw [← hGz_eq]; linarith
  have hFG_sc_lt : ‖lp.toNorm f - lp.toNorm g‖ < α :=
    lp_toNorm_sub_lt_of_tsum_gt hp_top hq_top hq1 hf_norm hg_norm hz_norm
      (fun i hfi ↦ (hx i hfi).1) hz_nz hgz_gt
  obtain ⟨h, hh_norm, hgh_eq⟩ := lp_rescale_to_norm_eq hq_pos f g
  have hgh_lt : ‖g - h‖ < α := hgh_eq.trans_lt hFG_sc_lt
  have hhz_gt : 1 - C < ∑' i, h i (z i) := by
    have hdiff : ∑' i, g i (z i) - ∑' i, h i (z i) ≤ ‖g - h‖ := by
      have hsub : ∑' i, g i (z i) - ∑' i, h i (z i) = ∑' i, (g - h) i (z i) := by
        rw [← (tsum_dual_apply_le hpq g z).1.tsum_sub (tsum_dual_apply_le hpq h z).1]
        exact tsum_congr fun _ ↦ rfl
      rw [hsub]; simpa only [hz_norm, mul_one] using (tsum_dual_apply_le hpq (g - h) z).2
    linarith
  have hfh_lt : ‖f - h‖ < t / 2 := by
    by_contra! hge
    have hx_mod : ∀ i, f i ≠ 0 → ∀ u : StrongDual ℝ (X i), ‖u‖ ≤ 1 →
        s ≤ ‖‖f i‖⁻¹ • f i - u‖ → β₀ < 1 - u (x i) := by
      intro i hfi u hu1 hsep; have hvec_gt := (hx i hfi).2
      have hbdd : BddBelow {r : ℝ | ∃ u' : StrongDual ℝ (X i),
          ‖u'‖ ≤ 1 ∧ s ≤ ‖‖f i‖⁻¹ • f i - u'‖ ∧ r = 1 - u' (x i)} := by
        by_contra hnot
        rw [sliceDistModulusAtVec_def, Real.sInf_of_not_bddBelow hnot] at hvec_gt
        exact absurd hvec_gt (not_lt.mpr hβ₀_pos.le)
      have hle := csInf_le hbdd ⟨u, hu1, hsep, rfl⟩
      rw [← sliceDistModulusAtVec_def] at hle; exact hvec_gt.trans_le hle
    have hle := lp_slice_equal_norm_bound hp_top hq_top ht0 hβ₀_pos hf_norm hh_norm hge
      (fun i hfi ↦ (hx i hfi).1) hx_mod hz_zero hz_nz
    dsimp only [C] at hhz_gt; linarith
  have htri : ‖f - g‖ ≤ ‖f - h‖ + ‖g - h‖ := by
    calc ‖f - g‖ = ‖(f - h) + (h - g)‖ := by congr 1; abel
      _ ≤ ‖f - h‖ + ‖h - g‖ := norm_add_le _ _
      _ = ‖f - h‖ + ‖g - h‖ := by rw [norm_sub_rev h g]
  linarith

end PrivateHelpers

/-! ### Main Stability Theorems -/

section LpStability

/-- **Day–Gothwal UMIP stability for $\ell^p$-direct sums.** Let `1 < p < ∞`, let `ι` be nonempty,
and let `(X i)_{i ∈ ι}` be a family of nontrivial real Banach spaces. Then `lp X p` has the uniform
Mazur intersection property if and only if each `X i` has the uniform Mazur intersection property
and `0 < ⨅ i, sliceDistModulus (X i) t` for every `0 < t < 1`. -/
theorem hasUniformMazurIntersectionProperty_lp_iff
    {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, Nontrivial (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    HasUniformMazurIntersectionProperty (lp X p) ↔
      (∀ i, HasUniformMazurIntersectionProperty (X i)) ∧
        ∀ t : ℝ, 0 < t → t < 1 → 0 < ⨅ i, sliceDistModulus (X i) t := by
  have : Nontrivial (lp X p) := lp_nontrivial_of_nonempty p
  constructor
  · intro hUMIP
    have hqcd := isUniformlyQuasicontinuousDuality_of_hasUniformMazurIntersectionProperty hUMIP
    refine ⟨fun i ↦ ?_, fun t ht0 ht1 ↦ ?_⟩
    · rw [hasUniformMazurIntersectionProperty_iff_isUniformlyQuasicontinuousDuality,
        isUniformlyQuasicontinuousDuality_def]
      intro ε hε
      obtain ⟨δ, hδ, hfib⟩ := lp_umip_qcd_transfer hp1 hp_top hqcd (lt_min hε (by norm_num))
        ((min_le_right ε (1 / 2)).trans_lt (by norm_num))
      refine ⟨δ, hδ, fun fk hfk ↦ ?_⟩
      obtain ⟨zk, hzk, hball⟩ := hfib i fk hfk
      exact ⟨zk, hzk, fun yk hyk hzy hk hhk ↦
        (hball yk hyk hzy hk hhk).trans_le (min_le_left ε (1 / 2))⟩
    · obtain ⟨δ, hδ, hfib⟩ := lp_umip_qcd_transfer hp1 hp_top hqcd (by positivity : 0 < t / 4)
        (by linarith)
      set k : ℝ := min (1 / 2) (min δ (t / 4))
      have hk_pos : 0 < k := lt_min (by norm_num) (lt_min hδ (by positivity))
      have hk1 : k < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hk_δ : k ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
      have hk_t : k ≤ t / 4 := (min_le_right _ _).trans (min_le_right _ _)
      refine lt_of_lt_of_le (by positivity : 0 < k ^ 2 / 2) (le_csInf (Set.range_nonempty _) ?_)
      rintro _ ⟨i, rfl⟩; dsimp only
      obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one_lp (X i); rw [sliceDistModulus_def]
      refine le_csInf ⟨sliceDistModulusAt f₀ t, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸ ?_
      obtain ⟨x, hx1, hfx⟩ := hfib i f hf
      have hslice : weakStarUnitBallSlice (X i) x (1 - k ^ 2 / 2) ⊆ ball f t := by
        intro h hh; rw [mem_weakStarUnitBallSlice_iff] at hh
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        obtain ⟨y, g, hg_mem, hy1, hyx, hhg⟩ :=
          exists_unitSupportSet_norm_sub_lt_of_norm_le_one hh.1 hx1.le hk_pos hk1 hh.2
        have hfg : ‖f - g‖ < t / 4 := hfx y hy1 (by rw [norm_sub_rev]; linarith) g hg_mem
        have htri : ‖f - h‖ ≤ ‖f - g‖ + ‖h - g‖ := by
          rw [← norm_sub_rev g h]; exact norm_sub_le_norm_sub_add_norm_sub f g h
        linarith
      simpa using one_sub_le_sliceDistModulusAt_of_subset_lp hf hx1 ht1.le hslice
  · rintro ⟨_, hinf⟩
    rw [hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos]
    intro t ht0 ht1
    obtain ⟨c, hc_pos, hc⟩ := lp_slice_general_bound hp1 hp_top hinf ht0 ht1
    obtain ⟨F₀, hF₀⟩ := exists_strongDual_norm_eq_one_lp (lp X p); rw [sliceDistModulus_def]
    refine lt_of_lt_of_le hc_pos (le_csInf ⟨sliceDistModulusAt F₀ t, F₀, hF₀, rfl⟩ ?_)
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨z, hz1, hz_bound⟩ := hc F hF
    have hvec : c ≤ sliceDistModulusAtVec F z t := by
      rw [sliceDistModulusAtVec_def]
      refine le_csInf ⟨1, ⟨0, by simp, by simpa [hF] using ht1.le, by simp⟩⟩
        fun _ ⟨G, hG, hFG, hr⟩ ↦ hr ▸ hz_bound G hG hFG
    refine hvec.trans ?_
    rw [sliceDistModulusAt_def]
    exact le_csSup (sliceDistModulusAt_bddAbove_lp F t) ⟨z, hz1, rfl⟩

/-- For `1 < p < ∞` and a sequence `(X i)_{i ∈ ℕ}` of nontrivial real Banach spaces, `lp X p` has
the uniform Mazur intersection property if and only if every `X i` has the uniform Mazur
intersection property and `0 < ⨅ i, sliceDistModulus (X i) t` for every `0 < t < 1`. -/
theorem hasUniformMazurIntersectionProperty_lp_nat_iff
    {X : ℕ → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, Nontrivial (X i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    HasUniformMazurIntersectionProperty (lp X p) ↔
      (∀ i, HasUniformMazurIntersectionProperty (X i)) ∧
        ∀ t : ℝ, 0 < t → t < 1 → 0 < ⨅ i, sliceDistModulus (X i) t :=
  hasUniformMazurIntersectionProperty_lp_iff hp1 hp_top

/-- **Constant-fiber UMIP stability.** For `1 < p < ∞`, nonempty `ι`, and a real Banach space `E`,
`lp (fun _ : ι ↦ E) p` has the uniform Mazur intersection property if and only if `E` does. -/
theorem hasUniformMazurIntersectionProperty_lp_const_iff
    {ι E : Type*} [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    HasUniformMazurIntersectionProperty (lp (fun _ : ι ↦ E) p) ↔
      HasUniformMazurIntersectionProperty E := by
  by_cases hnt : Nontrivial E
  · rw [hasUniformMazurIntersectionProperty_lp_iff hp1 hp_top]
    simp only [ciInf_const]
    conv_rhs => rw [hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ ?_, h⟩⟩
    exact hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos.mpr h
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (lp (fun _ : ι ↦ E) p) :=
      ⟨fun a b ↦ lp.ext (funext fun i ↦ Subsingleton.elim (a i) (b i))⟩
    simp [hasUniformMazurIntersectionProperty_of_subsingleton]

/-- For `1 < p < ∞` and a real Banach space `E`, the sequence space `lp (fun _ : ℕ ↦ E) p` has the
uniform Mazur intersection property if and only if `E` has the uniform Mazur intersection
property. -/
theorem hasUniformMazurIntersectionProperty_lp_nat_const_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    HasUniformMazurIntersectionProperty (lp (fun _ : ℕ ↦ E) p) ↔
      HasUniformMazurIntersectionProperty E :=
  hasUniformMazurIntersectionProperty_lp_const_iff hp1 hp_top

end LpStability

/-! ### Infinite-Dimensional Non-Vacuity Witness -/

section InfiniteWitness

/-- **Infinite-dimensional $\ell^2$-direct-sum witness.** The Banach space
`lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2` has infinite dimension (`ℵ₀ ≤ Module.rank ℝ ...`),
satisfies the uniform Mazur intersection property, and has `0 < sliceDistModulus _ t` for all
`0 < t < 1`. -/
theorem lp_nat_euclideanSpace_fin_two_umip_witness :
    let E := lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2
    Cardinal.aleph0 ≤ Module.rank ℝ E ∧
    HasUniformMazurIntersectionProperty E ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < sliceDistModulus E t) := by
  have h12 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    norm_num at this
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : ℕ → lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 :=
    fun n ↦ lp.single (2 : ℝ≥0∞) n v
  have hli : LinearIndependent ℝ b := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have heval := congrArg (fun u : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 ↦ u i) hg
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at heval
    have hsum : ∑ j ∈ s, g j • b j i = g i • v := by
      rw [Finset.sum_eq_single i]
      · simp [b]
      · intro j _ hji
        simp [b, hji.symm]
      · intro hni; exact absurd hi hni
    rw [hsum] at heval
    exact (smul_eq_zero.mp heval).resolve_right hv_ne
  have hrank : Cardinal.aleph0 ≤
      Module.rank ℝ (lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2) := by
    simpa using hli.cardinal_lift_le_rank
  have hUMIP :
      HasUniformMazurIntersectionProperty (lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2) :=
    (hasUniformMazurIntersectionProperty_lp_nat_const_iff hp1 hp_top).mpr
      euclideanSpace_fin_two_joint_nonvacuity.2.2.2.2.1
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2) :=
    lp_nontrivial_of_nonempty 2
  exact ⟨hrank, hUMIP,
    (hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos).mp hUMIP⟩

end InfiniteWitness

end Papers.arxiv_2404_11970

end
