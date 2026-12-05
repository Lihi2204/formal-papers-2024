module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.GreenPolynomial
public import PaperLib.GroupTheory.FiniteAbelian.YehSubgroupCount
public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2403_09909.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
/-!
# Principal Specialization of Hall--Littlewood Polynomials and Diagram $p$-Groups
Principal specialization of Hall--Littlewood symmetric functions and diagram-indexed finite
abelian $p$-groups supporting Section 5 of Yifeng Huang, *Cokernels of
random matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909`), under standard
Lean axioms:
1. **Principal specialization**: `hallLittlewoodQ_eval_geom`,
   `principalPsumSpec_eq_tendsto_eval_geom`, `principalPsumSpec_stableHallLittlewoodQ`.
2. **Diagram-indexed $p$-groups and automorphisms**: `pGroupOfDiagram`, order, $p$-rank,
   $\mathbb{Z}_p$-rank, and `natCard_addEquiv_pGroupOfDiagram` ($|\mathrm{Aut}(G_\mu)| = a_\mu(p)$).
## Source correspondence
- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`), Section 5.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2403_09909
open Finset MvPolynomial Equiv Module YoungDiagram
open AddCommGroup (yehRankCount nsmulSubgroup nsmulKerSubgroup pRank)
open TauCeti (shapePartition hlB hlCentralizerA stableHallLittlewoodQ principalPsumSpec
  stableSymmetricSubmodule)
open scoped Pointwise
/-! ### 1. Principal Specialization of Hall--Littlewood Polynomials -/
section PrincipalSpecialization
private lemma exists_adjacent_descent_of_ne_one {n : ℕ} {σ : Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i j : Fin n, i < j ∧ (σ i : ℕ) = (σ j : ℕ) + 1 := by
  rcases n with _ | m
  · exact absurd (Subsingleton.elim σ 1) hσ
  · by_contra hno; push Not at hno
    have hmono : StrictMono σ.symm := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      by_contra hle; exact hno _ _ (lt_of_le_of_ne (not_lt.mp hle) fun h ↦
        (Fin.castSucc_lt_succ (i := k)).ne (σ.symm.injective h.symm)) (by simp)
    have hle1 : ∀ i : Fin (m + 1), (σ.symm i : ℕ) ≤ i := fun i ↦ by
      by_contra hgt
      have := sum_lt_sum (fun j _ ↦ Fin.le_def.mp (hmono.id_le j)) ⟨i, mem_univ i, not_le.mp hgt⟩
      simp only [id_eq] at this; rw [Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl] at this; omega
    have hid : σ.symm = 1 :=
      Perm.ext fun i ↦ Fin.ext <| le_antisymm (hle1 i) (Fin.le_def.mp (hmono.id_le i))
    exact hσ (Perm.ext fun i ↦ by simpa [hid] using σ.apply_symm_apply i)
private lemma eval_geom_skewSymmetrize_mul_hlKernel {R : Type*} [CommRing R] {n : ℕ} (t : R)
    (p : MvPolynomial (Fin n) R) : MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ))
        (TauCeti.skewSymmetrize (p * TauCeti.hlKernel n t)) =
      MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) p *
        MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (TauCeti.hlKernel n t) := by
  rw [TauCeti.skewSymmetrize_def, map_sum]
  refine (sum_eq_single (1 : Perm (Fin n)) (fun σ _ hσ ↦ ?_)
    (fun h ↦ absurd (mem_univ _) h)).trans (by simp)
  obtain ⟨i, j, hij, hval⟩ := exists_adjacent_descent_of_ne_one hσ
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_mul, map_mul, eval_rename, eval_rename,
    TauCeti.hlKernel_def, map_prod, prod_eq_zero (mem_univ i) (by
      rw [map_prod]; exact prod_eq_zero (mem_Ioi.mpr hij) (by simp [hval, pow_succ'])),
    mul_zero, mul_zero]
private lemma one_sub_pow_mul_hlMultiplicity {R : Type*} [CommRing R] {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (t : R) : (1 - t) ^ μ.colLen 0 * TauCeti.hlMultiplicity R n μ t =
      QAnalogue.qFactorial t (n - μ.colLen 0) * hlB μ t := by
  rw [TauCeti.hlMultiplicity_def, prod_range_succ', TauCeti.hlPartMult_eq_sub_colLen hμ 0,
    ite_eq_left rfl, TauCeti.hlB_def,
    show ∏ k ∈ range (μ.rowLen 0), QAnalogue.qFactorial t (TauCeti.hlPartMult n μ (k + 1)) =
      ∏ i ∈ Icc 1 (μ.rowLen 0), QAnalogue.qFactorial t (μ.colLen (i - 1) - μ.colLen i) from
    prod_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun i hi ↦ ⟨i - 1, mem_range.mpr (by have := mem_Icc.mp hi; omega),
        Nat.sub_add_cancel (mem_Icc.mp hi).1⟩)
      (fun k _ ↦ by rw [TauCeti.hlPartMult_eq_sub_colLen hμ (k + 1)]; simp)]
  ring
private lemma prod_Icc_one_split {M : Type*} [CommMonoid M] {m n : ℕ} (hmn : m ≤ n) (f : ℕ → M) :
    (∏ i ∈ Icc 1 m, f i) * (∏ i ∈ Icc (m + 1) n, f i) = ∏ i ∈ Icc 1 n, f i := by
  rw [← prod_union (disjoint_left.mpr fun i h1 h2 ↦ by
    have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)]
  exact prod_congr (by ext i; simp only [mem_union, mem_Icc]; omega) fun _ _ ↦ rfl
/-- **Finite principal specialization of $Q_\mu$ (Macdonald Ch. III §2 Ex. 1)**:
$b_\mu(t)\, P_\mu(1, t, \dots, t^{n-1}; t) = \mathbf{1}_{\ell(\mu) \le n}\, t^{n(\mu)} \prod_{i = n
- \ell(\mu) + 1}^{n} (1 - t^i)$ for $0 < t < 1$. -/
theorem hallLittlewoodQ_eval_geom (n : ℕ) (μ : YoungDiagram) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    hlB μ t * MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ))
        (TauCeti.hallLittlewoodP ℝ n μ t) = if μ.colLen 0 ≤ n then
        t ^ μ.rowWeight * ∏ i ∈ Finset.Icc (n - μ.colLen 0 + 1) n, (1 - t ^ i) else 0 := by
  by_cases hμ : μ.colLen 0 ≤ n
  · rw [ite_eq_left hμ]
    let ev : MvPolynomial (Fin n) ℝ →+* ℝ := MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ))
    let alt := TauCeti.alternant (Fin n) ℝ (fun j : Fin n ↦ n - 1 - j.1)
    have halt_ne : ev alt ≠ 0 := by
      dsimp only [ev, alt]; rw [TauCeti.alternant_staircase_eq_prod]
      simp_rw [map_prod, map_sub, eval_X]
      exact prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
        (pow_lt_pow_right_of_lt_one₀ ht0 ht1 (Fin.lt_def.mp (mem_Ioi.mp hj))).ne'
    have hker : ev (TauCeti.hlKernel n t) = QAnalogue.qFactorial t n * ev alt := by
      have h2 := eval_geom_skewSymmetrize_mul_hlKernel t (1 : MvPolynomial (Fin n) ℝ)
      rw [one_mul, map_one, one_mul] at h2
      simpa [ev, alt] using h2.symm.trans (congrArg ev (TauCeti.skewSymmetrize_hlKernel n t))
    have hdef := congrArg ev (TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP ℝ hμ t)
    have hsym : ev (TauCeti.hlSymmetrizer ℝ n μ t) =
        t ^ μ.rowWeight * ev (TauCeti.hlKernel n t) := by
      rw [TauCeti.hlSymmetrizer_def]
      refine (eval_geom_skewSymmetrize_mul_hlKernel t _).trans (congrArg (· * _) ?_)
      change MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ))
        (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ μ.rowLen i) = t ^ μ.rowWeight
      rw [map_prod]; simp_rw [map_pow, eval_X, ← pow_mul, prod_pow_eq_pow_sum,
        Fin.sum_univ_eq_sum_range (fun i ↦ i * μ.rowLen i) n,
        ← YoungDiagram.rowWeight_eq_sum_mul_rowLen hμ]
    simp only [map_mul, ev, eval_C] at hdef; rw [hsym, hker] at hdef
    have hcancel : TauCeti.hlMultiplicity ℝ n μ t * ev (TauCeti.hallLittlewoodP ℝ n μ t) =
        t ^ μ.rowWeight * QAnalogue.qFactorial t n :=
      mul_right_cancel₀ halt_ne (by linear_combination (hdef : TauCeti.hlMultiplicity ℝ n μ t *
        ev alt * ev (TauCeti.hallLittlewoodP ℝ n μ t) =
        t ^ μ.rowWeight * (QAnalogue.qFactorial t n * ev alt)))
    have hq1 : (∏ i ∈ Icc 1 (n - μ.colLen 0), (1 - t ^ i)) * (1 - t) ^ μ.colLen 0 =
        (1 - t) ^ n * QAnalogue.qFactorial t (n - μ.colLen 0) := by
      rw [← QAnalogue.qPochhammer_self_eq_prod_Icc,
        QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
        show (1 - t) ^ n = (1 - t) ^ (n - μ.colLen 0) * (1 - t) ^ μ.colLen 0 by
          rw [← pow_add, Nat.sub_add_cancel hμ]]; ring
    have hq2 : (∏ i ∈ Icc 1 (n - μ.colLen 0), (1 - t ^ i)) *
        (∏ i ∈ Icc (n - μ.colLen 0 + 1) n, (1 - t ^ i)) =
        (1 - t) ^ n * QAnalogue.qFactorial t n := by
      rw [prod_Icc_one_split (Nat.sub_le n (μ.colLen 0)), ← QAnalogue.qPochhammer_self_eq_prod_Icc,
        QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
    dsimp only [ev] at hcancel
    refine mul_left_cancel₀ (a := (1 - t) ^ n * (1 - t) ^ μ.colLen 0)
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht1.ne'))
        (pow_ne_zero _ (sub_ne_zero.mpr ht1.ne'))) (mul_left_cancel₀
      (a := ∏ i ∈ Icc 1 (n - μ.colLen 0), (1 - t ^ i)) (prod_pos fun i hi ↦
        sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by have := (mem_Icc.mp hi).1; omega))).ne' ?_)
    linear_combination (1 - t) ^ n * hlB μ t *
        (MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (TauCeti.hallLittlewoodP ℝ n μ t)) * hq1 +
      ((1 - t) ^ n) ^ 2 *
        (MvPolynomial.eval (fun i : Fin n ↦ t ^ (i : ℕ)) (TauCeti.hallLittlewoodP ℝ n μ t)) *
        (one_sub_pow_mul_hlMultiplicity hμ t).symm +
      ((1 - t) ^ n) ^ 2 * (1 - t) ^ μ.colLen 0 * hcancel -
      (1 - t) ^ n * (1 - t) ^ μ.colLen 0 * t ^ μ.rowWeight * hq2
  · rw [ite_eq_right hμ, TauCeti.hallLittlewoodP_eq_zero_of_lt_colLen ℝ (not_le.mp hμ) t,
      map_zero, mul_zero]
/-- **Limit characterization of `principalPsumSpec`**: evaluating the $N$-variable projection of $f
\in \Lambda_{\mathbb{R}}^d$ at $(p^{-1}, \dots, p^{-N})$ converges to `principalPsumSpec ℝ p f`. -/
theorem principalPsumSpec_eq_tendsto_eval_geom (p : ℕ) [Fact p.Prime] {d : ℕ}
    (f : stableSymmetricSubmodule ℝ d) : Filter.Tendsto
      (fun N : ℕ ↦ MvPolynomial.eval (fun i : Fin N ↦ ((p : ℝ)⁻¹) ^ ((i : ℕ) + 1))
        (TauCeti.stableSymmetricProj ℝ d N f : MvPolynomial (Fin N) ℝ))
      Filter.atTop (nhds (principalPsumSpec ℝ (p : ℝ) (DirectSum.of _ d f))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  let evN (N : ℕ) : MvPolynomial (Fin N) ℝ →+* ℝ :=
    MvPolynomial.eval (fun i : Fin N ↦ ((p : ℝ)⁻¹) ^ ((i : ℕ) + 1))
  have hpart (ρ : d.Partition) : Filter.Tendsto (fun N ↦ evN N (MvPolynomial.psumPart (Fin N) ℝ ρ))
      Filter.atTop (nhds ((ρ.parts.map fun m ↦ ((p : ℝ) ^ m - 1)⁻¹).prod)) := by
    suffices hms : ∀ (s : Multiset ℕ), (∀ m ∈ s, 0 < m) → Filter.Tendsto
        (fun N ↦ evN N (s.map (MvPolynomial.psum (Fin N) ℝ)).prod)
        Filter.atTop (nhds ((s.map fun m ↦ ((p : ℝ) ^ m - 1)⁻¹).prod)) from
      hms ρ.parts fun _ hm ↦ ρ.parts_pos hm
    intro s; induction s using Multiset.induction with
    | empty => intro _; simp [evN]
    | cons m s ih =>
      intro hpos; have hm : 0 < m := hpos m (Multiset.mem_cons_self m s)
      have hm_lim : Filter.Tendsto (fun N ↦ evN N (MvPolynomial.psum (Fin N) ℝ m)) Filter.atTop
          (nhds (((p : ℝ) ^ m - 1)⁻¹)) := by
        have hev (N : ℕ) : evN N (MvPolynomial.psum (Fin N) ℝ m) =
            ((p : ℝ) ^ m - 1)⁻¹ * (1 - (((p : ℝ)⁻¹) ^ m) ^ N) := by
          rw [MvPolynomial.psum, map_sum, show ∑ i : Fin N, evN N (X i ^ m) =
              ((p : ℝ)⁻¹) ^ m * QAnalogue.qInt (((p : ℝ)⁻¹) ^ m) N by
            simp only [evN, map_pow, eval_X, QAnalogue.qInt_def, mul_sum,
              Fin.sum_univ_eq_sum_range (fun i ↦ (((p : ℝ)⁻¹) ^ (i + 1)) ^ m) N]
            exact sum_congr rfl fun i _ ↦ by
              rw [pow_succ', mul_pow, ← pow_mul, ← pow_mul, mul_comm i m],
            eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (one_lt_pow₀ hp1 hm.ne').ne'), ← mul_assoc,
            show ((p : ℝ) ^ m - 1) * ((p : ℝ)⁻¹) ^ m = 1 - ((p : ℝ)⁻¹) ^ m by
              rw [sub_mul, one_mul, ← mul_pow,
                mul_inv_cancel₀ (zero_lt_one.trans hp1).ne', one_pow], QAnalogue.one_sub_mul_qInt]
        simp_rw [hev]
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
          (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hp1).le) m)
          (pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans hp1).le)
            (inv_lt_one_of_one_lt₀ hp1) hm.ne'))).const_mul (((p : ℝ) ^ m - 1)⁻¹)
      simpa only [Multiset.map_cons, Multiset.prod_cons, map_mul] using
        hm_lim.mul (ih fun k hk ↦ hpos k (Multiset.mem_cons_of_mem hk))
  let c : d.Partition → ℝ := fun ρ ↦ (TauCeti.stablePsumBasis ℝ d).repr f ρ
  have hf : f = ∑ ρ : d.Partition, c ρ • TauCeti.stablePsumPartBases ℝ ρ := by
    simpa [c] using ((TauCeti.stablePsumBasis ℝ d).sum_repr f).symm
  rw [show principalPsumSpec ℝ (p : ℝ) (DirectSum.of _ d f) =
      ∑ ρ : d.Partition, c ρ * (ρ.parts.map fun m ↦ ((p : ℝ) ^ m - 1)⁻¹).prod by
    conv_lhs => rw [hf]
    simp only [map_sum, DirectSum.of_smul, map_smul, TauCeti.principalPsumSpec_of_stablePsumPart,
      smul_eq_mul]]
  refine (tendsto_finsetSum univ fun ρ _ ↦ (hpart ρ).const_mul (c ρ)).congr fun N ↦ ?_
  conv_rhs => rw [hf]
  rw [map_sum, Submodule.coe_sum, map_sum]; exact sum_congr rfl fun ρ _ ↦ by
    rw [map_smul, Submodule.coe_smul, TauCeti.coe_stableSymmetricProj_stablePsumPart_bases,
      Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C]
/-- **Infinite principal specialization of dual Hall--Littlewood symmetric functions**:
for prime $p$ and $\mu \vdash d$, $Q_\mu(p^{-1}, p^{-2}, \dots; p^{-1}) = p^{-d - n(\mu)}$. -/
theorem principalPsumSpec_stableHallLittlewoodQ (p : ℕ) [Fact p.Prime] {d : ℕ} (μ : d.Partition) :
    principalPsumSpec ℝ (p : ℝ) (DirectSum.of _ d (stableHallLittlewoodQ ℝ μ (p : ℝ)⁻¹)) =
      ((p : ℝ)⁻¹) ^ (d + (ofPartition μ).rowWeight) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have ht0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hp1)
  have ht1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  set D := ofPartition μ; set L := D.colLen 0
  have hshift (k : ℕ) : Filter.Tendsto (fun N : ℕ ↦ N - L + 1 + k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + L, fun N hN ↦ by omega⟩
  have h1 (k : ℕ) : Filter.Tendsto (fun N : ℕ ↦ 1 - ((p : ℝ)⁻¹) ^ (N - L + 1 + k))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).comp (hshift k))
  have hprod : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ range L, (1 - ((p : ℝ)⁻¹) ^ (N - L + 1 + k)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_finsetProd (range L) fun k _ ↦ h1 k
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ((p : ℝ)⁻¹) ^ (d + D.rowWeight) *
      ∏ k ∈ range L, (1 - ((p : ℝ)⁻¹) ^ (N - L + 1 + k))) Filter.atTop
      (nhds (((p : ℝ)⁻¹) ^ (d + D.rowWeight))) := by
    simpa using hprod.const_mul (((p : ℝ)⁻¹) ^ (d + D.rowWeight))
  refine tendsto_nhds_unique (principalPsumSpec_eq_tendsto_eval_geom p
    (stableHallLittlewoodQ ℝ μ (p : ℝ)⁻¹)) (hlim.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop L] with N hN
  rw [TauCeti.stableHallLittlewoodQ_def, map_smul, Submodule.coe_smul,
    TauCeti.coe_stableSymmetricProj_stableHallLittlewoodP, Algebra.smul_def, map_mul,
    MvPolynomial.algebraMap_eq, eval_C]
  have hh := TauCeti.isHomogeneous_hallLittlewoodP ℝ N D (p : ℝ)⁻¹
  rw [YoungDiagram.card_ofPartition] at hh
  have hhom : MvPolynomial.eval (fun i : Fin N ↦ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (i : ℕ))
      (TauCeti.hallLittlewoodP ℝ N D (p : ℝ)⁻¹) =
      ((p : ℝ)⁻¹) ^ d * MvPolynomial.eval (fun i : Fin N ↦ ((p : ℝ)⁻¹) ^ (i : ℕ))
        (TauCeti.hallLittlewoodP ℝ N D (p : ℝ)⁻¹) := by
    rw [eval_eq, eval_eq, mul_sum]; refine sum_congr rfl fun e he ↦ ?_
    have hdeg : ∑ i ∈ e.support, e i = d := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
        hh (mem_support_iff.mp he)
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]; ring
  simp only [← pow_succ'] at hhom; rw [hhom, ← mul_assoc, mul_comm (hlB D (p : ℝ)⁻¹), mul_assoc,
    hallLittlewoodQ_eval_geom N D ht0 ht1, ite_eq_left hN, ← mul_assoc, ← pow_add]
  exact congrArg _ (prod_bij (fun k _ ↦ N - L + 1 + k) (fun k hk ↦ mem_Icc.mpr ⟨by omega,
      by have := mem_range.mp hk; omega⟩) (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ⟨i - (N - L + 1),
      mem_range.mpr (by have := mem_Icc.mp hi; omega), by have := mem_Icc.mp hi; omega⟩)
    fun _ _ ↦ rfl)
end PrincipalSpecialization
/-! ### 2. Diagram-Indexed Finite Abelian $p$-Groups and Automorphism Orders -/
section DiagramPGroup
/-- Canonical finite abelian $p$-group $G_\mu = \prod_{i < \ell(\mu)}
\mathbb{Z}/p^{\mu_i}\mathbb{Z}$. -/
abbrev pGroupOfDiagram (p : ℕ) (μ : YoungDiagram) : Type :=
  PaperLib.AddCommGroup.partitionAbelianPGroup p (shapePartition μ)
/-- `pGroupOfDiagram p μ` is finite whenever `p` is prime. -/
theorem finite_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    Finite (pGroupOfDiagram p μ) := by
  have : ∀ i : Fin ((shapePartition μ).parts.sort (· ≥ ·)).length,
      NeZero (p ^ (((shapePartition μ).parts.sort (· ≥ ·)).get i)) :=
    fun _ ↦ ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  infer_instance
/-- `pGroupOfDiagram p μ` has cardinality $p^{|\mu|}$. -/
theorem natCard_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    Nat.card (pGroupOfDiagram p μ) = p ^ μ.card :=
  PaperLib.AddCommGroup.natCard_partitionAbelianPGroup (Fact.out : p.Prime) (shapePartition μ)
/-- `pGroupOfDiagram p μ` is a finite abelian $p$-group. -/
theorem isAddPGroup_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    IsAddPGroup p (pGroupOfDiagram p μ) :=
  PaperLib.AddCommGroup.isAddPGroup_partitionAbelianPGroup (Fact.out : p.Prime) (shapePartition μ)
private lemma ofPartition_eq_of_heq {m n : ℕ} {a : m.Partition} {b : n.Partition}
    (h1 : m = n) (h2 : HEq a b) : ofPartition a = ofPartition b := by subst h1; rw [eq_of_heq h2]
/-- Casting a partition along `m = n` preserves its Young diagram. -/
theorem ofPartition_cast {m n : ℕ} (h : m = n) (a : m.Partition) :
    ofPartition (h ▸ a) = ofPartition a := by cases h; rfl
private lemma sigma_partition_eq_of_ofPartition_eq {m n : ℕ} {a : m.Partition} {b : n.Partition}
    (h : ofPartition a = ofPartition b) : (⟨m, a⟩ : (k : ℕ) × k.Partition) = ⟨n, b⟩ := by
  have hmn : m = n := by
    rw [← YoungDiagram.card_ofPartition a, ← YoungDiagram.card_ofPartition b, h]
  subst hmn; exact congrArg (Sigma.mk m) (YoungDiagram.ofPartition_injective h)
/-- Two diagram-indexed $p$-groups are additively isomorphic iff their Young diagrams coincide. -/
theorem nonempty_addEquiv_pGroupOfDiagram_iff (p : ℕ) [Fact p.Prime] {μ ν : YoungDiagram} :
    Nonempty (pGroupOfDiagram p μ ≃+ pGroupOfDiagram p ν) ↔ μ = ν := by
  rw [PaperLib.AddCommGroup.nonempty_addEquiv_partitionAbelianPGroup_iff (Fact.out : p.Prime)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  simpa only [TauCeti.ofPartition_shapePartition] using
    ofPartition_eq_of_heq (congrArg Sigma.fst h) (Sigma.mk.inj h).2
/-- Every finite additive abelian $p$-group is isomorphic to `pGroupOfDiagram p μ` for a unique
$\mu$. -/
theorem existsUnique_diagram_nonempty_addEquiv (p : ℕ) [Fact p.Prime] (A : Type*)
    [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃! μ : YoungDiagram, Nonempty (A ≃+ pGroupOfDiagram p μ) := by
  obtain ⟨⟨n, lam⟩, ⟨e1⟩, huniq⟩ :=
    PaperLib.AddCommGroup.existsUnique_partition_nonempty_addEquiv (Fact.out : p.Prime) A hA
  refine ⟨ofPartition lam, ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨e2⟩ := (PaperLib.AddCommGroup.nonempty_addEquiv_partitionAbelianPGroup_iff
      (Fact.out : p.Prime)).mpr
      (sigma_partition_eq_of_ofPartition_eq (TauCeti.ofPartition_shapePartition _).symm)
    exact ⟨e1.trans e2⟩
  · have hEq := huniq ⟨μ.card, shapePartition μ⟩ hμ
    simpa only [TauCeti.ofPartition_shapePartition] using
      ofPartition_eq_of_heq (congrArg Sigma.fst hEq) (Sigma.mk.inj hEq).2
/-- Canonical additive equivalence `pGroupOfDiagram p μ ≃+ ∀ i : Fin (μ.colLen 0), ZMod (p ^
μ.rowLen i)`. -/
def pGroupOfDiagramEquivPi (p : ℕ) (μ : YoungDiagram) :
    pGroupOfDiagram p μ ≃+ ∀ i : Fin (μ.colLen 0), ZMod (p ^ μ.rowLen i) :=
  have hsort : (shapePartition μ).parts.sort (· ≥ ·) = μ.rowLens :=
    TauCeti.shapePartition_parts_sort μ
  have hlen : ((shapePartition μ).parts.sort (· ≥ ·)).length = μ.colLen 0 := by
    rw [hsort, YoungDiagram.length_rowLens]
  have hget (i : Fin (μ.colLen 0)) :
      ((shapePartition μ).parts.sort (· ≥ ·)).get (Fin.cast hlen.symm i) = μ.rowLen i := by
    rw [show ((shapePartition μ).parts.sort (· ≥ ·)).get (Fin.cast hlen.symm i) =
        ((shapePartition μ).parts.sort (· ≥ ·)).getD i.1 0 by
      rw [List.getD_eq_getElem _ _ (by omega)]; rfl, hsort, YoungDiagram.getD_rowLens]
  { toFun := fun f i ↦ (ZMod.ringEquivCongr (congrArg (p ^ ·) (hget i))) (f (Fin.cast hlen.symm i))
    invFun := fun g j ↦ (ZMod.ringEquivCongr (congrArg (p ^ ·)
      (by simpa using hget (Fin.cast hlen j)))).symm (g (Fin.cast hlen j))
    left_inv := fun _ ↦ funext fun _ ↦ by simp,
    right_inv := fun _ ↦ funext fun _ ↦ by simp,
    map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
/-- Canonical $\mathbb{Z}_p$-module structure on `pGroupOfDiagram p μ` via `PadicInt.toZModPow`. -/
@[instance_reducible]
noncomputable def padicIntModulePGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    Module ℤ_[p] (pGroupOfDiagram p μ) :=
  @Pi.module _ (fun i : Fin ((shapePartition μ).parts.sort (· ≥ ·)).length ↦
      ZMod (p ^ (((shapePartition μ).parts.sort (· ≥ ·)).get i))) ℤ_[p] _ _
    (fun i ↦ Module.compHom _
      (PadicInt.toZModPow (p := p) (((shapePartition μ).parts.sort (· ≥ ·)).get i)))
/-- Every finite $\mathbb{Z}_p$-module is a finite additive abelian $p$-group. -/
theorem isAddPGroup_of_finite_module_padicInt (p : ℕ) [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Finite G] [Module ℤ_[p] G] : IsAddPGroup p G := by
  have hp : p.Prime := Fact.out; exact IsAddPGroup.of_card <|
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq d ↦ by
    by_contra hne; have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q d
    obtain ⟨u, hu'⟩ := PadicInt.isUnit_natCast_iff.mpr fun hdvd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm
    have h1 := congrArg ((u⁻¹ : ℤ_[p]ˣ) • ·)
      (by rw [Nat.cast_smul_eq_nsmul, ← hx, addOrderOf_nsmul_eq_zero] : (q : ℤ_[p]) • x = 0)
    rw [← hu', Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero] at h1
    rw [h1, addOrderOf_zero] at hx; exact hq.ne_one hx.symm
private lemma padicInt_smul_eq_toZModPow_nsmul {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] {r N : ℕ} (hr : r ≤ N) (hM : Nat.card M = p ^ r)
    (c : ℤ_[p]) (y : M) : c • y = (PadicInt.toZModPow N c).val • y := by
  obtain ⟨d, hd⟩ : (p : ℤ_[p]) ^ N ∣ ((PadicInt.toZModPow N c).val : ℤ_[p]) - c := by
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub]
    have : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩; simp
  have hkill (z : M) : p ^ N • z = 0 := by
    rw [show p ^ N = p ^ (N - r) * p ^ r by rw [← pow_add, Nat.sub_add_cancel hr],
      mul_nsmul', ← hM, card_nsmul_eq_zero', nsmul_zero]
  conv_lhs => rw [show c = ((PadicInt.toZModPow N c).val : ℤ_[p]) - (p : ℤ_[p]) ^ N * d by
    linear_combination -hd]
  rw [sub_smul, Nat.cast_smul_eq_nsmul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    hkill, sub_zero]
/-- Every additive homomorphism between finite $\mathbb{Z}_p$-modules is $\mathbb{Z}_p$-linear. -/
theorem addMonoidHom_map_padicInt_smul (p : ℕ) [Fact p.Prime] {G H : Type*}
    [AddCommGroup G] [Finite G] [Module ℤ_[p] G] [AddCommGroup H] [Finite H] [Module ℤ_[p] H]
    (f : G →+ H) (c : ℤ_[p]) (x : G) : f (c • x) = c • f x := by
  obtain ⟨k, hk⟩ := (IsAddPGroup.iff_card (p := p) (G := G)).mp
    (isAddPGroup_of_finite_module_padicInt p G)
  obtain ⟨m, hm⟩ := (IsAddPGroup.iff_card (p := p) (G := H)).mp
    (isAddPGroup_of_finite_module_padicInt p H)
  rw [padicInt_smul_eq_toZModPow_nsmul (le_max_left k m) hk c x,
    padicInt_smul_eq_toZModPow_nsmul (le_max_right k m) hm c (f x), map_nsmul]
/-- The $\mathbb{Z}_p$-rank `padicRank p G` of a finite $\mathbb{Z}_p$-module equals `pRank G p`. -/
theorem padicRank_eq_pRank (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] [Finite G]
    [Module ℤ_[p] G] : padicRank p G = pRank G p := by
  have hp : p.Prime := Fact.out
  have hsub : ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)).toAddSubgroup = nsmulSubgroup G p := by
    ext x; simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, AddCommGroup.mem_nsmulSubgroup_iff, Nat.cast_smul_eq_nsmul]
  have hcard_eq : Nat.card (ModPQuot p G) = Nat.card (AddSubgroup.torsionBy G (p : ℤ)) := by
    change Nat.card (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)).toAddSubgroup) = _
    rw [Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hsub).toEquiv]
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card (nsmulSubgroup G p))
      ((AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm.trans
        (by rw [mul_comm, AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p]))
  have : Finite (ModPQuot p G) := Quotient.finite _
  have : Module.Finite (ZMod p) (ModPQuot p G) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := ModPQuot p G), Nat.card_zmod,
    AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp] at hcard_eq
  rw [padicRank_def]; exact Nat.pow_right_injective hp.two_le hcard_eq
/-- The $p$-rank of `pGroupOfDiagram p μ` equals the number of rows $\ell(\mu) = \mu'_0$. -/
theorem AddCommGroup.pRank_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    pRank (pGroupOfDiagram p μ) p = μ.colLen 0 := by
  have hp : p.Prime := Fact.out; have : ∀ i : Fin (μ.colLen 0), NeZero (p ^ μ.rowLen i) := fun _ ↦
⟨pow_ne_zero _ hp.ne_zero⟩
  rw [AddCommGroup.pRank_congr (pGroupOfDiagramEquivPi p μ) p, AddCommGroup.pRank_pi]
  simp [AddCommGroup.pRank_zmod hp, fun i : Fin (μ.colLen 0) ↦
    dvd_pow_self p (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.2)).ne']
/-- The $\mathbb{Z}_p$-rank of `pGroupOfDiagram p μ` equals $\ell(\mu) = \mu'_0$. -/
theorem padicRank_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram)
    [Module ℤ_[p] (pGroupOfDiagram p μ)] : padicRank p (pGroupOfDiagram p μ) = μ.colLen 0 := by
  rw [padicRank_eq_pRank, AddCommGroup.pRank_pGroupOfDiagram]
private lemma yehRankCount_pi_rowLen (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) (c : ℕ) :
    yehRankCount (∀ i : Fin (μ.colLen 0), ZMod (p ^ μ.rowLen i)) p (c + 1) = μ.colLen c := by
  rw [AddCommGroup.yehRankCount_pi_zmod_prime_pow (Fact.out : p.Prime)
    (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i) (Nat.succ_pos c)]
  refine (card_bij (t := range (μ.colLen c)) (fun (i : Fin (μ.colLen 0)) _ ↦ (i : ℕ))
    (fun i hi ↦ mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_succ_le (mem_filter.mp hi).2))))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (mem_range.mp hj).trans_le (μ.colLen_anti 0 c c.zero_le)⟩,
      mem_filter.mpr ⟨mem_univ _, Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hj)))⟩, rfl⟩)).trans (card_range _)
/-- The $c$-th Yeh rank count of `pGroupOfDiagram p μ` equals `μ.colLen c`. -/
theorem yehRankCount_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) (c : ℕ) :
    yehRankCount (pGroupOfDiagram p μ) p (c + 1) = μ.colLen c :=
  (AddCommGroup.yehRankCount_congr (pGroupOfDiagramEquivPi p μ) p (c + 1)).trans
    (yehRankCount_pi_rowLen p μ c)
private lemma card_nsmulKerSubgroup_pow_eq (G : Type*) [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Nat.card (nsmulKerSubgroup G (p ^ a)) = p ^ ∑ c ∈ range a, yehRankCount G p (c + 1) := by
  induction a with
  | zero => simp [show nsmulKerSubgroup G 1 = ⊥ by ext x; simp]
  | succ a ih =>
    rw [AddCommGroup.card_nsmulKerSubgroup_pow_eq_mul_pow_yehRankCount G hp (Nat.succ_pos a),
      Nat.succ_sub_one, ih, sum_range_succ, pow_add]
/-- **Automorphism group order of $G_\mu$**: $|\mathrm{Aut}(G_\mu)| = a_\mu(p) = p^{|\mu| + 2
n(\mu)} b_\mu(p^{-1})$. -/
theorem natCard_addEquiv_pGroupOfDiagram (p : ℕ) [Fact p.Prime] (μ : YoungDiagram) :
    (Nat.card (pGroupOfDiagram p μ ≃+ pGroupOfDiagram p μ) : ℝ) = hlCentralizerA μ (p : ℝ) := by
  have hp : p.Prime := Fact.out; have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set m := μ.colLen 0; set h : Fin m → ℕ := fun i ↦ μ.rowLen i
  set H := ∀ i : Fin m, ZMod (p ^ h i)
  have : ∀ i : Fin m, NeZero (p ^ h i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  have heqAut : Nat.card (pGroupOfDiagram p μ ≃+ pGroupOfDiagram p μ) = Nat.card (H ≃+ H) := by
    let e := pGroupOfDiagramEquivPi p μ
    exact Nat.card_congr ⟨fun φ ↦ e.symm.trans (φ.trans e), fun ψ ↦ e.trans (ψ.trans e.symm),
      fun _ ↦ by ext x; simp, fun _ ↦ by ext x; simp⟩
  have hpos : ∀ i : Fin m, 1 ≤ h i := fun i ↦
    Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.2))
  rw [heqAut, AddCommGroup.card_addEquiv_pi_zmod_prime_pow hp (fun _ _ hij ↦ μ.rowLen_anti _ _ hij)
    hpos, Nat.cast_prod]
  have hterm (i : Fin m) : ((Nat.card (nsmulKerSubgroup H (p ^ (h i - 1))) *
        (p ^ yehRankCount H p (h i) - p ^ (i : ℕ)) : ℕ) : ℝ) =
      (p : ℝ) ^ (∑ c ∈ range (h i), μ.colLen c) *
        (1 - ((p : ℝ)⁻¹) ^ (μ.colLen (h i - 1) - i.1)) := by
    have hrk : yehRankCount H p (h i) = μ.colLen (h i - 1) := by
      have := yehRankCount_pi_rowLen p μ (h i - 1); rwa [Nat.sub_add_cancel (hpos i)] at this
    have hlt_col : i.1 < μ.colLen (h i - 1) := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt (hpos i) zero_lt_one))
    rw [card_nsmulKerSubgroup_pow_eq H hp (h i - 1), hrk, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.pow_le_pow_right hp.pos hlt_col.le), Nat.cast_pow, Nat.cast_pow,
      sum_congr rfl fun c _ ↦ yehRankCount_pi_rowLen p μ c,
      show ∑ c ∈ range (h i), μ.colLen c = (∑ c ∈ range (h i - 1), μ.colLen c) +
        μ.colLen (h i - 1) by conv_lhs => rw [← Nat.sub_add_cancel (hpos i), sum_range_succ],
      show (p : ℝ) ^ μ.colLen (h i - 1) - (p : ℝ) ^ i.1 = (p : ℝ) ^ μ.colLen (h i - 1) *
        (1 - ((p : ℝ)⁻¹) ^ (μ.colLen (h i - 1) - i.1)) by
        rw [mul_sub, mul_one, inv_pow, ← pow_sub₀ (p : ℝ) hp0 (Nat.sub_le _ _),
          Nat.sub_sub_self hlt_col.le], pow_add]; ring
  have hsum : ∑ i : Fin m, ∑ c ∈ range (h i), μ.colLen c = μ.card + 2 * μ.rowWeight := by
    have h1 : ∑ i : Fin m, ∑ c ∈ range (h i), μ.colLen c =
        ∑ c ∈ range (μ.rowLen 0), μ.colLen c ^ 2 := by
      have hfst : ∑ u ∈ μ.cells, μ.colLen u.2 =
          ∑ i ∈ range m, ∑ c ∈ range (μ.rowLen i), μ.colLen c := by
        rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ hu ↦
          mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem hu))]
        exact sum_congr rfl fun i _ ↦ by
          rw [← YoungDiagram.row, YoungDiagram.row_eq_prod, sum_product, sum_singleton]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ c ∈ range (μ.rowLen i), μ.colLen c), ← hfst,
        ← sum_fiberwise_of_maps_to (g := Prod.snd) (fun ⟨a, _⟩ hu ↦ mem_range.mpr
          ((YoungDiagram.mem_iff_lt_rowLen.mp hu).trans_le (μ.rowLen_anti 0 a a.zero_le)))]
      exact sum_congr rfl fun c _ ↦ by
        rw [← YoungDiagram.col, YoungDiagram.col_eq_prod, sum_product]; simp [sq]
    have hcard : ∑ c ∈ range (μ.rowLen 0), μ.colLen c = μ.card := by
      simpa [YoungDiagram.card_transpose] using
        (μ.transpose.card_eq_sum_range_rowLen (N := μ.rowLen 0) (by simp)).symm
    rw [h1, YoungDiagram.rowWeight_eq_sum_range_rowLen_zero μ, ← hcard, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rcases Nat.eq_zero_or_pos (μ.colLen c) with hc0 | hcp
    · simp [hc0]
    · zify [hcp]; ring
  rw [prod_congr rfl fun i _ ↦ hterm i, prod_mul_distrib, prod_pow_eq_pow_sum, hsum,
    TauCeti.hlCentralizerA_def, TauCeti.hlB_eq_prod_Icc]
  congr 1; rw [← prod_fiberwise_of_maps_to (g := h) (t := Icc 1 (μ.rowLen 0))
    (fun i _ ↦ mem_Icc.mpr ⟨hpos i, μ.rowLen_anti 0 i.1 (Nat.zero_le _)⟩)]
  refine prod_congr rfl fun k hk ↦ ?_; have hfilt : (univ.filter fun i : Fin m ↦ h i = k) =
      TauCeti.intSet m (μ.colLen k) (μ.colLen (k - 1)) := by
    simpa [h, (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hk).1)] using
      TauCeti.filter_rowLen_eq_intSet (n := m) μ k
  rw [hfilt]; refine prod_bij (fun (i : Fin m) _ ↦ μ.colLen (k - 1) - i.1)
    (fun i hi ↦ by have := TauCeti.mem_intSet.mp hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a ha b hb hab ↦ Fin.ext <| by
      have := TauCeti.mem_intSet.mp ha; have := TauCeti.mem_intSet.mp hb; omega) (fun r hr ↦ by
      have := mem_Icc.mp hr; have hcol : μ.colLen (k - 1) ≤ m := μ.colLen_anti 0 (k - 1) (by omega)
      exact ⟨⟨μ.colLen (k - 1) - r, by omega⟩,
        TauCeti.mem_intSet.mpr ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩)
    (fun i hi ↦ by rw [(mem_filter.mp ((Finset.ext_iff.mp hfilt i).mpr hi)).2])
end DiagramPGroup
end Papers.arxiv_2403_09909
