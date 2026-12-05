module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, Chen Zhang, "Three
   Simple Reduction Formulas for the Denumerant Functions", arXiv:2404.13989,
   https://arxiv.org/abs/2404.13989, DOI: https://doi.org/10.1007/s11139-024-00955-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Contour.ResidueAtInfty
public import PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes
public import PaperLib.NumberTheory.Denumerant.Residue
public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Residue Lemmas and Bernoulli–Barnes Kernel Evaluations

This module formalizes the complex-analytic and formal-Laurent preliminaries from Section 2 and
Section 5 of Liu–Xin–Zhang (`arXiv:2404.13989`):

- the constant-term / residue representations of `Nat.denumerant` (`\eqref{CTDenumer}`);
- holomorphic change of variables for residues (`\label{ResMeromor}`, Lemma 2.1);
- the zero-vs-nonzero pole residue identity (`\label{ResNonegit}`, Lemma 2.2);
- factorization of $\prod_{i} (1 - \lambda^{a_i})$ over roots of unity and vanishing of residues at
  roots of unity $\xi \ne 1$ under pairwise coprimality;
- the $\lambda = e^s$ evaluation at $\lambda = 1$ in terms of `Polynomial.bernoulliBarnes`
  (`\eqref{CTFGNeed}`);
- the residue-at-infinity vanishing lemma `\eqref{RRES=0}` used in Section 5.

## Source correspondence

- `main.tex` (`arXiv:2404.13989`), `\eqref{CTDenumer}`, Lemma
  `\label{ResMeromor}`, Lemma `\label{ResNonegit}`, `\eqref{CTFGNeed}`, and `\eqref{RRES=0}`.

## Formalization Notes

None.
-/

open Bornology Complex Filter Topology
open scoped Finset

namespace Papers.arxiv_2404_13989

public section

/-! ### Denumerant Constant-Term and Residue Identities -/

/-- Formal Laurent series constant-term formula (`\eqref{CTDenumer}`) for `Nat.denumerant`:
the degree-`0` coefficient of $X^{-n} / \prod_{i \in \iota} (1 - X^{a_i})$ over any field `K`
equals `Nat.denumerant`. -/
theorem ctDenumerant_ct {ι : Type*} [Fintype ι] (a : ι → ℕ+) (K : Type*) [Field K]
    (n : ℕ) :
    ((HahnSeries.single (-(n : ℤ)) (1 : K)) /
        ∏ i : ι, (1 - (HahnSeries.single (1 : ℤ) (1 : K)) ^ (a i : ℕ))).coeff 0 =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : K) := by
  rw [div_eq_mul_inv, ← Nat.coe_denumerantSeries_eq_inv_prod K (fun i ↦ (a i).pos)]
  exact Nat.coeff_zero_single_neg_mul_denumerantSeries K (fun i ↦ (a i : ℕ)) n

/-- Formal Laurent series residue formula (`\eqref{CTDenumer}`) for `Nat.denumerant`:
the coefficient of $X^{-1}$ in $X^{-n-1} / \prod_{i \in \iota} (1 - X^{a_i})$ over any field `K`
equals `Nat.denumerant`. -/
theorem ctDenumerant_laurent {ι : Type*} [Fintype ι] (a : ι → ℕ+) (K : Type*) [Field K]
    (n : ℕ) :
    ((HahnSeries.single (-(n : ℤ) - 1) (1 : K)) /
        ∏ i : ι, (1 - (HahnSeries.single (1 : ℤ) (1 : K)) ^ (a i : ℕ))).coeff (-1) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : K) :=
  Nat.coeff_neg_one_single_div_prod_one_sub K (fun i ↦ (a i).pos) n

/-- Complex analytic residue formula (`\eqref{CTDenumer}`) for `Nat.denumerant`:
for any `k : ℤ`, $\mathrm{Res}_{z=0} \bigl(z^{k-1} / \prod_i (1 - z^{a_i})\bigr)$ equals
`Nat.denumerant (fun i ↦ (a i : ℕ)) (-k)` (which vanishes when `0 < k`). -/
theorem ctDenumerant_residue {ι : Type*} [Fintype ι] (a : ι → ℕ+) (k : ℤ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ z ^ (k - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) 0 =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (-k) : ℂ) :=
  Nat.residue_zpow_sub_one_div_prod_one_sub_zero (fun i ↦ (a i).pos) k

/-! ### Lemma 2.1 and Lemma 2.2 -/

/-- **Lemma 2.1:** If `g : ℂ → ℂ` is analytic at `c` with `deriv g c ≠ 0`,
then for any `f : ℂ → ℂ`, $\mathrm{Res}_{\lambda = g(c)} f(\lambda) =
\mathrm{Res}_{s = c} f(g(s)) g'(s)$. -/
theorem lemma_resMeromor {f g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) (hg' : deriv g c ≠ 0) :
    TauCeti.Contour.residue f (g c) =
      TauCeti.Contour.residue (fun s : ℂ ↦ f (g s) * deriv g s) c :=
  (TauCeti.Contour.residue_comp_mul_deriv hg hg').symm

private lemma prod_sub_root_analyticAt {ι : Type*} [Fintype ι] (r : ι → ℕ+) (ξ : ι → ℂ)
    (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∏ i : ι, (w - ξ i) ^ (r i : ℕ)) z :=
  Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    (analyticAt_id.sub analyticAt_const).pow (r i : ℕ)

private lemma meromorphicAt_zpow_div_prod_sub {ι : Type*} [Fintype ι] (r : ι → ℕ+) (ξ : ι → ℂ)
    (b : ℤ) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ z ^ (b - 1) / ∏ i : ι, (z - ξ i) ^ (r i : ℕ)) s := by
  have heq : (fun z : ℂ ↦ z ^ (b - 1) / ∏ i : ι, (z - ξ i) ^ (r i : ℕ)) =
      (fun z : ℂ ↦ z ^ (b - 1)) * (fun z : ℂ ↦ ∏ i : ι, (z - ξ i) ^ (r i : ℕ))⁻¹ := by
    ext z
    simp [div_eq_mul_inv]
  rw [heq]
  exact ((MeromorphicAt.id s).zpow (b - 1)).mul (prod_sub_root_analyticAt r ξ s).meromorphicAt.inv

private lemma meromorphicAtInfty_zpow_div_prod_sub_eq_zero {ι : Type*} [Fintype ι] (r : ι → ℕ+)
    (ξ : ι → ℂ) {b : ℤ} (hb : b ≤ (∑ i : ι, (r i : ℤ)) - 1) :
    let f : ℂ → ℂ := fun z ↦ z ^ (b - 1) / ∏ i : ι, (z - ξ i) ^ (r i : ℕ)
    TauCeti.Contour.MeromorphicAtInfty f ∧ TauCeti.Contour.residueAtInfty f = 0 := by
  intro f
  set R : ℝ := max 1 (2 * ∑ i : ι, ‖ξ i‖)
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  have hdiff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖} := by
    intro z hz
    have hzR : R < ‖z‖ := hz
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzR
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hprod_ne : (∏ i : ι, (z - ξ i) ^ (r i : ℕ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
      have hξ_le : ‖ξ i‖ ≤ ∑ j : ι, ‖ξ j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (ξ j)) (Finset.mem_univ i)
      have h2ξ : 2 * ‖ξ i‖ < ‖z‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hξ_le (by norm_num))
          (lt_of_le_of_lt (le_max_right _ _) hzR)
      intro hsub
      have heq : z = ξ i := sub_eq_zero.mp hsub
      rw [heq] at h2ξ
      linarith [norm_nonneg (ξ i)]
    exact (((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz0)).div
      (prod_sub_root_analyticAt r ξ z).differentiableAt hprod_ne).differentiableWithinAt
  have hbdd : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖z ^ 2 * f z‖ ≤ M := by
    refine ⟨(2 : ℝ) ^ ∑ i : ι, (r i : ℕ), ?_⟩
    have hev : ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop R
    filter_upwards [hev] with z hzR
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzR
    have hzpos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
    have hden : (‖z‖ / 2) ^ ∑ i : ι, (r i : ℕ) ≤ ‖∏ i : ι, (z - ξ i) ^ (r i : ℕ)‖ := by
      rw [norm_prod]
      have hstep : ∀ i ∈ (Finset.univ : Finset ι),
          (‖z‖ / 2) ^ (r i : ℕ) ≤ ‖(z - ξ i) ^ (r i : ℕ)‖ := by
        intro i _
        rw [norm_pow]
        have hξ_le : ‖ξ i‖ ≤ ∑ j : ι, ‖ξ j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (ξ j)) (Finset.mem_univ i)
        have h2ξ : 2 * ‖ξ i‖ ≤ ‖z‖ :=
          le_trans (mul_le_mul_of_nonneg_left hξ_le (by norm_num))
            (le_trans (le_max_right _ _) hzR.le)
        have htri : ‖z‖ / 2 ≤ ‖z - ξ i‖ := by
          have := norm_sub_norm_le z (ξ i)
          linarith
        exact pow_le_pow_left₀ (by linarith) htri (r i : ℕ)
      calc (‖z‖ / 2) ^ ∑ i : ι, (r i : ℕ)
          = ∏ i : ι, (‖z‖ / 2) ^ (r i : ℕ) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ i : ι, ‖(z - ξ i) ^ (r i : ℕ)‖ :=
            Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (by positivity) _) hstep
    have hden_pos : 0 < (‖z‖ / 2) ^ ∑ i : ι, (r i : ℕ) := pow_pos (by linarith) _
    have hnum_pow : ‖z ^ 2 * z ^ (b - 1)‖ = ‖z‖ ^ (b + 1) := by
      rw [← zpow_natCast z 2, ← zpow_add₀ hz0, norm_zpow]
      congr 1
      omega
    have hsum_cast : (∑ i : ι, (r i : ℤ)) = ((∑ i : ι, (r i : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    have hnum_le : ‖z‖ ^ (b + 1) ≤ ‖z‖ ^ ((∑ i : ι, (r i : ℕ) : ℕ) : ℤ) :=
      zpow_le_zpow_right₀ hz1.le (by omega)
    rw [show z ^ 2 * f z = (z ^ 2 * z ^ (b - 1)) / ∏ i : ι, (z - ξ i) ^ (r i : ℕ) by
        dsimp only [f]; ring,
      norm_div, hnum_pow]
    calc ‖z‖ ^ (b + 1) / ‖∏ i : ι, (z - ξ i) ^ (r i : ℕ)‖
        ≤ ‖z‖ ^ ((∑ i : ι, (r i : ℕ) : ℕ) : ℤ) / (‖z‖ / 2) ^ ∑ i : ι, (r i : ℕ) :=
          div_le_div₀ (zpow_nonneg hzpos.le _) hnum_le hden_pos hden
      _ = (2 : ℝ) ^ ∑ i : ι, (r i : ℕ) := by
          rw [zpow_natCast, div_pow, div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (pow_ne_zero _ hzpos.ne')]
  exact TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le
    hR hdiff hbdd

/-- **Lemma 2.2:** For distinct nonzero poles `ξ : ι → ℂ`, positive pole
orders `r : ι → ℕ+`, and integer exponent `b ≤ ∑ i, r i - 1`, the residue at `0` of
$z^{b-1} / \prod_i (z - \xi_i)^{r_i}$ equals minus the sum of its residues at the poles $\xi_i$. -/
theorem lemma_resNonegit {ι : Type*} [Fintype ι] (r : ι → ℕ+) (ξ : ι → ℂ)
    (hξ0 : ∀ i, ξ i ≠ 0) (hξ_inj : Function.Injective ξ) {b : ℤ}
    (hb : b ≤ (∑ i : ι, (r i : ℤ)) - 1) :
    let f : ℂ → ℂ := fun z ↦ z ^ (b - 1) / ∏ i : ι, (z - ξ i) ^ (r i : ℕ)
    TauCeti.Contour.residue f 0 = -∑ i : ι, TauCeti.Contour.residue f (ξ i) := by
  classical
  intro f
  set S : Finset ℂ := insert 0 (Finset.univ.image ξ)
  have hdiff : DifferentiableOn ℂ f (S : Set ℂ)ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists] at hz
    have hprod_ne : (∏ i : ι, (z - ξ i) ^ (r i : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hz.2 i h.symm)
    exact (((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz.1)).div
      (prod_sub_root_analyticAt r ξ z).differentiableAt hprod_ne).differentiableWithinAt
  have hmero : ∀ s ∈ S, MeromorphicAt f s := fun s _ ↦ meromorphicAt_zpow_div_prod_sub r ξ b s
  have hinfty := meromorphicAtInfty_zpow_div_prod_sub_eq_zero r ξ hb
  have hsum := TauCeti.Contour.sum_residue_eq_neg_residueAtInfty hdiff hmero hinfty.1
  rw [hinfty.2, neg_zero] at hsum
  have h0_nmem : (0 : ℂ) ∉ Finset.univ.image ξ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ hξ0 i h
  rw [Finset.sum_insert h0_nmem, Finset.sum_image (fun i _ j _ h ↦ hξ_inj h)] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-! ### Root-of-Unity Factorization and Pole Vanishing -/

/-- The finite set of complex roots of unity $\zeta \ne 1$ appearing as roots of
$\prod_{i \in \iota} (1 - z^{a_i})$. -/
noncomputable def nontrivialUnityRoots {ι : Type*} [Fintype ι] (a : ι → ℕ+) : Finset ℂ :=
  Finset.univ.biUnion fun i : ι ↦ (Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1

/-- Membership characterization for `nontrivialUnityRoots a`. -/
theorem mem_nontrivialUnityRoots_iff {ι : Type*} [Fintype ι] (a : ι → ℕ+) {ζ : ℂ} :
    ζ ∈ nontrivialUnityRoots a ↔ ζ ≠ 1 ∧ ∃ i : ι, ζ ^ (a i : ℕ) = 1 := by
  simp only [nontrivialUnityRoots, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_erase,
    true_and]
  constructor
  · rintro ⟨i, hne, hmem⟩
    rw [Polynomial.mem_nthRootsFinset (a i).pos] at hmem
    exact ⟨hne, i, hmem⟩
  · rintro ⟨hne, i, hpow⟩
    exact ⟨i, hne, (Polynomial.mem_nthRootsFinset (a i).pos (1 : ℂ)).mpr hpow⟩

private lemma eq_one_of_pow_eq_one_of_coprime {ζ : ℂ} {m n : ℕ} (hm : ζ ^ m = 1)
    (hn : ζ ^ n = 1) (hcop : Nat.Coprime m n) : ζ = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [pow_zero] at hm
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp at hcop
      · rw [h0, zero_pow hn0.ne'] at hn
        exact zero_ne_one hn
    · rw [h0, zero_pow hm0.ne'] at hm
      exact zero_ne_one hm
  calc ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
    _ = ζ ^ ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) := by rw [← hbez]
    _ = (ζ ^ m) ^ Nat.gcdA m n * (ζ ^ n) ^ Nat.gcdB m n := by
        rw [zpow_add₀ hζ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hm, hn, one_zpow, one_zpow, mul_one]

/-- When `a` is pairwise coprime, each `ζ ∈ nontrivialUnityRoots a` is a root of `1 - z^(a i)`
for a unique index `i : ι`. -/
theorem unique_index_of_mem_nontrivialUnityRoots {ι : Type*} [Fintype ι] (a : ι → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) {ζ : ℂ}
    (hζ : ζ ∈ nontrivialUnityRoots a) :
    ∃! i : ι, ζ ^ (a i : ℕ) = 1 := by
  obtain ⟨hne, i₀, hi₀⟩ := (mem_nontrivialUnityRoots_iff a).mp hζ
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  by_contra hji
  exact hne (eq_one_of_pow_eq_one_of_coprime hj hi₀ (ha hji))

/-- Root-of-unity factorization of $\prod_{i \in \iota} (1 - z^{a_i})$ under pairwise coprimality:
$$\prod_{i \in \iota} (1 - z^{a_i}) = (-1)^{|\iota|} (z - 1)^{|\iota|}
\prod_{\zeta \in \mathrm{nontrivialUnityRoots}\ a} (z - \zeta),$$
and the total multiplicity $|\iota| + \#(\mathrm{nontrivialUnityRoots}\ a)$ equals $\sum_i a_i$. -/
theorem prod_one_sub_pow_factorization {ι : Type*} [Fintype ι] (a : ι → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) :
    (∀ z : ℂ, ∏ i : ι, (1 - z ^ (a i : ℕ)) =
      (-1 : ℂ) ^ Fintype.card ι * (z - 1) ^ Fintype.card ι *
        ∏ ζ ∈ nontrivialUnityRoots a, (z - ζ)) ∧
    Fintype.card ι + (nontrivialUnityRoots a).card = ∑ i : ι, (a i : ℕ) := by
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset ι)
        (fun i ↦ (Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ζ hζi hζj
    simp only [Finset.mem_erase, Polynomial.mem_nthRootsFinset (a i).pos,
      Polynomial.mem_nthRootsFinset (a j).pos] at hζi hζj
    exact hζi.1 (eq_one_of_pow_eq_one_of_coprime hζi.2 hζj.2 (ha hij))
  constructor
  · intro z
    have hfac : ∀ i : ι,
        1 - z ^ (a i : ℕ) =
          (-1 : ℂ) * ((z - 1) *
            ∏ ζ ∈ (Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1, (z - ζ)) := by
      intro i
      have hprim := Complex.isPrimitiveRoot_exp (a i : ℕ) (a i).ne_zero
      have hpoly := Polynomial.X_pow_sub_one_eq_prod (a i).pos hprim
      have heval := congr_arg (Polynomial.eval z) hpoly
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at heval
      have h1mem : (1 : ℂ) ∈ Polynomial.nthRootsFinset (a i : ℕ) 1 :=
        Polynomial.one_mem_nthRootsFinset (a i).pos
      rw [← Finset.mul_prod_erase _ _ h1mem] at heval
      rw [show 1 - z ^ (a i : ℕ) = -(z ^ (a i : ℕ) - 1) by ring, heval]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← mul_assoc]
    congr 1
    exact (Finset.prod_biUnion hdisj).symm
  · have hcard_each : ∀ i : ι,
        ((Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1).card + 1 = (a i : ℕ) := by
      intro i
      have hprim := Complex.isPrimitiveRoot_exp (a i : ℕ) (a i).ne_zero
      have h1mem : (1 : ℂ) ∈ Polynomial.nthRootsFinset (a i : ℕ) 1 :=
        Polynomial.one_mem_nthRootsFinset (a i).pos
      rw [Finset.card_erase_add_one h1mem, hprim.card_nthRootsFinset]
    rw [nontrivialUnityRoots, Finset.card_biUnion hdisj, add_comm]
    calc (∑ i : ι, ((Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1).card) +
          Fintype.card ι
        = ∑ i : ι, (((Polynomial.nthRootsFinset (a i : ℕ) (1 : ℂ)).erase 1).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ i : ι, (a i : ℕ) := Finset.sum_congr rfl fun i _ ↦ hcard_each i

/-- For pairwise coprime weights `a : ι → ℕ+` and any `ζ ∈ nontrivialUnityRoots a`, the function
$\lambda \mapsto \lambda^{m-1}(\lambda^{-q\prod a_i} - 1) / \prod_i (1 - \lambda^{a_i})$ is
complex analytic at `ζ`, so its residue at `ζ` vanishes. -/
theorem residue_nontrivialUnityRoot_eq_zero {ι : Type*} [Fintype ι] (a : ι → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ)) (m : ℤ) (q : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ nontrivialUnityRoots a) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦
          z ^ (m - 1) * (z ^ (-((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℤ)) - 1) /
            ∏ i : ι, (1 - z ^ (a i : ℕ)))
        ζ = 0 := by
  classical
  obtain ⟨i₀, hi₀, huniq⟩ := unique_index_of_mem_nontrivialUnityRoots a ha hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (a i₀).ne_zero] at hi₀
    exact zero_ne_one hi₀
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  have hP_eq : P = (a i₀ : ℕ) * ∏ i ∈ Finset.univ.erase i₀, (a i : ℕ) := by
    dsimp only [P]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (a i : ℕ)) (Finset.mem_univ i₀)]
  set Q : ℕ := q * ∏ i ∈ Finset.univ.erase i₀, (a i : ℕ)
  have hqP : q * P = (a i₀ : ℕ) * Q := by
    rw [hP_eq]
    ring
  set g : ℂ → ℂ := fun z ↦
    (z ^ (m - 1 - ((q * P : ℕ) : ℤ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t) /
      ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ))
  have hg_an : AnalyticAt ℂ g ζ := by
    have hnum : AnalyticAt ℂ
        (fun z : ℂ ↦
          z ^ (m - 1 - ((q * P : ℕ) : ℤ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t) ζ := by
      refine (DifferentiableOn.analyticAt ?_ (isOpen_ne.mem_nhds hζ0)).mul ?_
      · exact differentiableOn_zpow _ ({0} : Set ℂ)ᶜ (Or.inl (by simp))
      · exact Finset.analyticAt_fun_sum (Finset.range Q) fun t _ ↦
          (analyticAt_id.pow (a i₀ : ℕ)).pow t
    have hden_an : AnalyticAt ℂ
        (fun z : ℂ ↦ ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ))) ζ :=
      Finset.analyticAt_fun_prod (Finset.univ.erase i₀) fun i _ ↦
        analyticAt_const.sub (analyticAt_id.pow (a i : ℕ))
    have hden_ne : (∏ i ∈ Finset.univ.erase i₀, (1 - ζ ^ (a i : ℕ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
      intro h1
      exact (Finset.mem_erase.mp hi).1 (huniq i h1.symm)
    exact hnum.div hden_an hden_ne
  have hev_ne : ∀ᶠ z : ℂ in 𝓝[≠] ζ, z ≠ 0 ∧ 1 - z ^ (a i₀ : ℕ) ≠ 0 := by
    set B : Finset ℂ := insert 0 ((Polynomial.nthRootsFinset (a i₀ : ℕ) (1 : ℂ)).erase ζ)
    have hζ_nmem : ζ ∉ B := by
      simp [B, hζ0]
    have hopen : IsOpen ((B : Set ℂ)ᶜ) := B.finite_toSet.isClosed.isOpen_compl
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hopen.mem_nhds hζ_nmem] with z hzB hzne
    have hz0 : z ≠ 0 := fun h0 ↦ hzB (by simp [B, h0])
    have hz_nroot : z ^ (a i₀ : ℕ) ≠ 1 := by
      intro hpow
      have hmem := (Polynomial.mem_nthRootsFinset (a i₀).pos (1 : ℂ)).mpr hpow
      exact hzB (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne, hmem⟩))
    exact ⟨hz0, sub_ne_zero.mpr hz_nroot.symm⟩
  have hcongr :
      (fun z : ℂ ↦
        z ^ (m - 1) * (z ^ (-((q * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) =ᶠ[𝓝[≠] ζ]
      g := by
    filter_upwards [hev_ne] with z ⟨hz0, hsub_ne⟩
    have hnum_fac :
        z ^ (-((q * P : ℕ) : ℤ)) - 1 =
          z ^ (-((q * P : ℕ) : ℤ)) *
            ((1 - z ^ (a i₀ : ℕ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t) := by
      have hgeom : (1 - z ^ (a i₀ : ℕ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t =
          1 - (z ^ (a i₀ : ℕ)) ^ Q := by
        rw [mul_comm, geom_sum_mul_neg]
      rw [hgeom, ← pow_mul, ← hqP, mul_sub, mul_one, ← zpow_natCast z (q * P), ← zpow_add₀ hz0,
        neg_add_cancel, zpow_zero]
    have hprod_split :
        ∏ i : ι, (1 - z ^ (a i : ℕ)) =
          (1 - z ^ (a i₀ : ℕ)) * ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ)) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ 1 - z ^ (a i : ℕ)) (Finset.mem_univ i₀)).symm
    have hzpow_add :
        z ^ (m - 1) * z ^ (-((q * P : ℕ) : ℤ)) = z ^ (m - 1 - ((q * P : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hz0, ← sub_eq_add_neg]
    dsimp only [g]
    rw [hnum_fac, hprod_split]
    calc z ^ (m - 1) *
            (z ^ (-((q * P : ℕ) : ℤ)) *
              ((1 - z ^ (a i₀ : ℕ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t)) /
            ((1 - z ^ (a i₀ : ℕ)) * ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ)))
        = ((1 - z ^ (a i₀ : ℕ)) *
            (z ^ (m - 1) * z ^ (-((q * P : ℕ) : ℤ)) *
              ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t)) /
            ((1 - z ^ (a i₀ : ℕ)) * ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ))) := by
            ring
      _ = (z ^ (m - 1 - ((q * P : ℕ) : ℤ)) * ∑ t ∈ Finset.range Q, (z ^ (a i₀ : ℕ)) ^ t) /
            ∏ i ∈ Finset.univ.erase i₀, (1 - z ^ (a i : ℕ)) := by
            rw [mul_div_mul_left _ _ hsub_ne, hzpow_add]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg_an]

/-! ### Exponential Substitution Evaluation at $\lambda = 1$ (`\eqref{CTFGNeed}`) -/

private lemma analyticAt_dslope_exp_mul (c : ℂ) :
    AnalyticAt ℂ (dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0) 0 := by
  have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp (c * u)) 0 :=
    (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  exact hexp.dslope 0

private lemma taylorSeries_exp_mul (c : ℂ) :
    TauCeti.taylorSeries (fun u : ℂ ↦ Complex.exp (c * u)) 0 =
      PowerSeries.rescale c (PowerSeries.exp ℂ) := by
  have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp (c * u)) 0 :=
    (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  ext n
  have hcoeff := hexp.hasFPowerSeriesAt.coeff_taylorSeries n
  rw [FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul] at hcoeff
  have hid := congr_fun (TauCeti.iteratedDeriv_comp_mul_left n c Complex.exp) 0
  simp only [mul_zero, smul_eq_mul, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp,
    Complex.exp_zero, mul_one] at hid
  rw [hcoeff, iteratedDeriv_eq_iterate, hid, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, one_div, mul_comm]

private lemma coeff_taylorSeries_dslope_exp_mul (c : ℂ) (i : ℕ) :
    PowerSeries.coeff i (TauCeti.taylorSeries (dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0) 0) =
      c ^ (i + 1) / ((i + 1).factorial : ℂ) := by
  set E : ℂ → ℂ := dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0
  have hE : AnalyticAt ℂ E 0 := analyticAt_dslope_exp_mul c
  have hprod : (fun s : ℂ ↦ s * E s) = fun s : ℂ ↦ Complex.exp (c * s) - 1 := by
    ext s
    have hs := sub_smul_dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0 s
    simpa [E] using hs
  have hid : TauCeti.taylorSeries (fun s : ℂ ↦ s) 0 = PowerSeries.X := by
    simpa using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
  have hts :
      PowerSeries.X * TauCeti.taylorSeries E 0 =
        PowerSeries.rescale c (PowerSeries.exp ℂ) - 1 := by
    have hid_an : AnalyticAt ℂ (fun s : ℂ ↦ s) 0 := analyticAt_id
    rw [← hid, ← TauCeti.taylorSeries_mul hid_an hE]
    change TauCeti.taylorSeries (fun s : ℂ ↦ s * E s) 0 = _
    rw [hprod]
    have hadd : (fun s : ℂ ↦ Complex.exp (c * s) - 1) =
        (fun s : ℂ ↦ Complex.exp (c * s)) + fun _ : ℂ ↦ (-1 : ℂ) := by
      ext s
      simp [sub_eq_add_neg]
    have hexp : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (c * s)) 0 :=
      (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    rw [hadd, TauCeti.taylorSeries_add hexp analyticAt_const, taylorSeries_exp_mul,
      TauCeti.taylorSeries_const, map_neg, map_one, ← sub_eq_add_neg]
  have hci := congr_arg (PowerSeries.coeff (i + 1)) hts
  rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero i), sub_zero, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast, one_div] at hci
  rw [hci, div_eq_mul_inv]

/-- **Bernoulli–Barnes evaluation at $\lambda = 1$ (`\eqref{CTFGNeed}`):** Using Lemma 2.1 with
$\lambda = e^s$, minus the residue at $\lambda = 1$ of
$\lambda^{m-1}(\lambda^{-q\prod a_i} - 1) / \prod_i (1 - \lambda^{a_i})$ equals
$(-1)^k q \prod a_i \sum_{i=0}^{k-2} \frac{(-q \prod a_i)^i}{(i+1)!(k-i-2)!}
\mathcal{B}_{k-i-2}(m; a_1, \dots, a_k)$. -/
theorem neg_residue_one_eq_bernoulliBarnes_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ+) (m : ℤ) (q : ℕ) :
    -TauCeti.Contour.residue
        (fun z : ℂ ↦
          z ^ (m - 1) * (z ^ (-((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℤ)) - 1) /
            ∏ i : ι, (1 - z ^ (a i : ℕ)))
        1 =
      (((-1 : ℚ) ^ Fintype.card ι * ((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (Fintype.card ι - 1),
          (((-((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℚ)) ^ i /
            (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes
              (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
              (Fintype.card ι - i - 2)).eval (m : ℚ)) : ℚ) : ℂ) := by
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set k : ℕ := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  set c : ℂ := -((q * P : ℕ) : ℂ)
  set ω : ι → ℂˣ := fun i ↦ Units.mk0 ((a i : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (a i).ne_zero)
  set ωℚ : ι → ℚˣ := fun i ↦ Units.mk0 ((a i : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a i).ne_zero)
  set f : ℂ → ℂ :=
    fun z ↦ z ^ (m - 1) * (z ^ (-((q * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))
  have hres_change :
      TauCeti.Contour.residue f 1 =
        TauCeti.Contour.residue (fun s : ℂ ↦ f (Complex.exp s) * Complex.exp s) 0 := by
    have h1 : Complex.exp 0 = 1 := Complex.exp_zero
    have hexp_an : AnalyticAt ℂ Complex.exp 0 := Complex.differentiable_exp.analyticAt 0
    have hexp_deriv : deriv Complex.exp 0 ≠ 0 := by
      rw [Complex.deriv_exp, Complex.exp_zero]
      exact one_ne_zero
    have hlem := lemma_resMeromor (f := f) hexp_an hexp_deriv
    rw [h1] at hlem
    rw [hlem]
    refine TauCeti.Contour.residue_congr_nhdsNE (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Complex.deriv_exp]
  set E : ℂ → ℂ := dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0
  set K : ℂ → ℂ := fun s ↦ (-1 : ℂ) ^ k * E s * Bernoulli.bernoulliBarnesGenKernel ω (m : ℂ) s
  have hE_an : AnalyticAt ℂ E 0 := analyticAt_dslope_exp_mul c
  have hK_an : AnalyticAt ℂ K 0 :=
    (analyticAt_const.mul hE_an).mul (Bernoulli.analyticAt_bernoulliBarnesGenKernel_zero ω (m : ℂ))
  have hcongr_s :
      (fun s : ℂ ↦ f (Complex.exp s) * Complex.exp s) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun s : ℂ ↦ K s / (s - 0) ^ (k - 1) := by
    set R : ℝ := (2 * Real.pi) / (1 + ∑ i : ι, ((a i : ℕ) : ℝ))
    have hdenom_pos : 0 < 1 + ∑ i : ι, ((a i : ℕ) : ℝ) := by
      have hsum : 0 ≤ ∑ i : ι, ((a i : ℕ) : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
      linarith
    have hR : 0 < R := div_pos (by positivity [Real.pi_pos]) hdenom_pos
    change ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), _
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with s hs_ball hs_ne
    have hs_norm : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs_ball
    have hω_lt : ∀ i : ι, ‖(ω i : ℂ) * s‖ < 2 * Real.pi := by
      intro i
      have hai_le : ((a i : ℕ) : ℝ) < 1 + ∑ j : ι, ((a j : ℕ) : ℝ) := by
        have hle : ((a i : ℕ) : ℝ) ≤ ∑ j : ι, ((a j : ℕ) : ℝ) :=
          Finset.single_le_sum (f := fun j : ι ↦ ((a j : ℕ) : ℝ))
            (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        linarith
      rw [norm_mul, show ‖(ω i : ℂ)‖ = ((a i : ℕ) : ℝ) by simp [ω]]
      calc ((a i : ℕ) : ℝ) * ‖s‖
          ≤ ((a i : ℕ) : ℝ) * R := mul_le_mul_of_nonneg_left hs_norm.le (Nat.cast_nonneg _)
        _ < (1 + ∑ j : ι, ((a j : ℕ) : ℝ)) * R := by
            by_cases hs0 : R = 0
            · linarith
            · exact mul_lt_mul_of_pos_right hai_le hR
        _ = 2 * Real.pi := by
            dsimp only [R]
            exact mul_div_cancel₀ _ hdenom_pos.ne'
    have hω_ne : ∀ i : ι, Complex.exp ((ω i : ℂ) * s) - 1 ≠ 0 := fun i ↦
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi (mul_ne_zero (Units.ne_zero (ω i)) hs_ne)
        (hω_lt i)
    have hkern := Bernoulli.bernoulliBarnesGenKernel_of_ne_zero ω (m : ℂ) hs_ne hω_ne
    have hexp_m : (Complex.exp s) ^ (m - 1) * Complex.exp s = Complex.exp ((m : ℂ) * s) := by
      rw [← zpow_add_one₀ (Complex.exp_ne_zero s), sub_add_cancel, ← Complex.exp_int_mul]
    have hexp_qP : (Complex.exp s) ^ (-((q * P : ℕ) : ℤ)) - 1 = s * E s := by
      have hsE := sub_smul_dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0 s
      simp only [sub_zero, smul_eq_mul, mul_zero, Complex.exp_zero] at hsE
      rw [← Complex.exp_int_mul]
      simpa [c, E] using hsE.symm
    have hprod_den :
        ∏ i : ι, (1 - (Complex.exp s) ^ (a i : ℕ)) =
          (-1 : ℂ) ^ k * ∏ i : ι, (Complex.exp ((ω i : ℂ) * s) - 1) := by
      have heach : ∀ i : ι,
          1 - (Complex.exp s) ^ (a i : ℕ) = (-1 : ℂ) * (Complex.exp ((ω i : ℂ) * s) - 1) := by
        intro i
        rw [← Complex.exp_nat_mul]
        simp only [ω, Units.val_mk0]
        ring
      simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, k]
    have hsk : s ^ k = s * s ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      conv_lhs => rw [hk1, pow_succ']
    have hprod_exp_ne : (∏ i : ι, (Complex.exp ((ω i : ℂ) * s) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hω_ne i
    have hk_ne : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    dsimp only [f, K]
    have hs_pow : s ^ (k - 1) ≠ 0 := pow_ne_zero _ hs_ne
    have hneg_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [div_mul_eq_mul_div, mul_right_comm _ _ (Complex.exp s),
      hexp_m, hexp_qP, hprod_den, hkern, sub_zero, hsk]
    field_simp [hs_ne, hs_pow, hprod_exp_ne, hk_ne]
    rw [hneg_sq, mul_one]
  rw [hres_change, TauCeti.Contour.residue_congr_nhdsNE hcongr_s]
  rcases Nat.eq_or_lt_of_le hk_pos with hk1 | hk2
  · have hrange : Finset.range (k - 1) = ∅ := by simp [← hk1]
    have hvan : TauCeti.Contour.residue (fun s : ℂ ↦ K s / (s - 0) ^ (k - 1)) 0 = 0 := by
      have hcongr0 : (fun s : ℂ ↦ K s / (s - 0) ^ (k - 1)) = K := by
        ext s
        simp [← hk1]
      rw [hcongr0]
      exact TauCeti.Contour.residue_eq_zero_of_analyticAt hK_an
    rw [hvan, neg_zero]
    change _ = ((((-1 : ℚ) ^ k * ((q * P : ℕ) : ℚ) * ∑ i ∈ Finset.range (k - 1), _) : ℚ) : ℂ)
    simp [hrange]
  · have hk2' : 2 ≤ k := hk2
    have hkm : k - 1 = (k - 2) + 1 := by omega
    rw [hkm, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hK_an (k - 2)]
    have hKcoeff :
        iteratedDeriv (k - 2) K 0 / ((k - 2).factorial : ℂ) =
          PowerSeries.coeff (k - 2) (TauCeti.taylorSeries K 0) := by
      have hc := hK_an.hasFPowerSeriesAt.coeff_taylorSeries (k - 2)
      rw [FormalMultilinearSeries.coeff_ofScalars] at hc
      exact hc.symm
    rw [hKcoeff]
    have hts_K :
        TauCeti.taylorSeries K 0 =
          PowerSeries.C ((-1 : ℂ) ^ k) *
            (TauCeti.taylorSeries E 0 * PowerSeries.bernoulliBarnesSeries ω (m : ℂ)) := by
      have hK_eq : K =
          (fun _ : ℂ ↦ (-1 : ℂ) ^ k) * (E * Bernoulli.bernoulliBarnesGenKernel ω (m : ℂ)) := by
        ext s
        dsimp only [K]
        simp only [Pi.mul_apply]
        ring
      have hEB_an : AnalyticAt ℂ (E * Bernoulli.bernoulliBarnesGenKernel ω (m : ℂ)) 0 :=
        hE_an.mul (Bernoulli.analyticAt_bernoulliBarnesGenKernel_zero ω (m : ℂ))
      rw [hK_eq, TauCeti.taylorSeries_mul analyticAt_const hEB_an, TauCeti.taylorSeries_const,
        TauCeti.taylorSeries_mul hE_an
          (Bernoulli.analyticAt_bernoulliBarnesGenKernel_zero ω (m : ℂ)),
        Bernoulli.taylorSeries_bernoulliBarnesGenKernel_zero]
    rw [hts_K, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrange_eq : (k - 2).succ = k - 1 := by omega
    simp only [hrange_eq]
    have hterm : ∀ i ∈ Finset.range (k - 1),
        PowerSeries.coeff i (TauCeti.taylorSeries E 0) *
            PowerSeries.coeff (k - 2 - i) (PowerSeries.bernoulliBarnesSeries ω (m : ℂ)) =
          ((q * P : ℕ) : ℂ) * (-1 : ℂ) *
            ((((-((q * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((k - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes ωℚ (k - i - 2)).eval (m : ℚ) : ℚ) : ℂ) := by
      intro i hi
      have hi_le : i ≤ k - 2 := by
        rw [Finset.mem_range] at hi
        omega
      rw [coeff_taylorSeries_dslope_exp_mul, PowerSeries.coeff_bernoulliBarnesSeries,
        Algebra.smul_def, map_inv₀, map_natCast]
      have hbb_cast :
          (Polynomial.bernoulliBarnes ω (k - 2 - i)).eval (m : ℂ) =
            (((Polynomial.bernoulliBarnes ωℚ (k - i - 2)).eval (m : ℚ) : ℚ) : ℂ) := by
        have hsub_eq : k - 2 - i = k - i - 2 := by omega
        have hω_map : (fun j ↦ Units.map (algebraMap ℚ ℂ).toMonoidHom (ωℚ j)) = ω := by
          ext j
          simp [ω, ωℚ]
        have hmap := Polynomial.map_bernoulliBarnes (algebraMap ℚ ℂ) ωℚ (k - i - 2)
        rw [hω_map] at hmap
        rw [hsub_eq, ← hmap, show (m : ℂ) = algebraMap ℚ ℂ (m : ℚ) by simp, Polynomial.eval_map,
          Polynomial.eval₂_at_apply, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      rw [hbb_cast, show k - 2 - i = k - i - 2 by omega]
      have hpow : c ^ (i + 1) = ((q * P : ℕ) : ℂ) * (-1 : ℂ) * (-((q * P : ℕ) : ℂ)) ^ i := by
        dsimp only [c]
        rw [pow_succ']
        ring
      rw [hpow]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, show k - 1 = 1 + (k - 2) by omega]
    push_cast
    ring

/-! ### Vanishing at Infinity (`\eqref{RRES=0}`) -/

/-- **Equation `\eqref{RRES=0}`:** If `x ≤ q * ∏ i, a i`, then the residue at infinity of
$z^{x - 1 - q \prod a_i} / \prod_i (1 - z^{a_i})$ vanishes. -/
theorem residueAtInfty_div_prod_one_sub_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ+) {x : ℤ} {q : ℕ} (hx : x ≤ (q * ∏ i : ι, (a i : ℕ) : ℤ)) :
    let f : ℂ → ℂ :=
      fun z ↦ z ^ (x - 1 - ((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℤ)) / ∏ i : ι, (1 - z ^ (a i : ℕ))
    TauCeti.Contour.MeromorphicAtInfty f ∧ TauCeti.Contour.residueAtInfty f = 0 := by
  classical
  intro f
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set R : ℝ := 2
  have hR : 0 ≤ R := by norm_num
  have hdiff : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖} := by
    intro z hz
    have hz1 : 1 < ‖z‖ := by
      change R < ‖z‖ at hz
      linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hprod_ne : (∏ i : ι, (1 - z ^ (a i : ℕ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_
      intro h1
      have hnorm := congr_arg norm h1
      rw [norm_one, norm_pow] at hnorm
      have hpow_gt : 1 < ‖z‖ ^ (a i : ℕ) := one_lt_pow₀ hz1 (a i).ne_zero
      linarith
    have hden_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i : ι, (1 - w ^ (a i : ℕ))) z :=
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        analyticAt_const.sub (analyticAt_id.pow (a i : ℕ))).differentiableAt
    exact (((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz0)).div hden_diff
      hprod_ne).differentiableWithinAt
  have hbdd : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖z ^ 2 * f z‖ ≤ M := by
    refine ⟨(2 : ℝ) ^ (∑ i : ι, (a i : ℕ)), ?_⟩
    have hev : ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop R
    filter_upwards [hev] with z hz
    have hz2 : 2 < ‖z‖ := hz
    have hz1 : 1 < ‖z‖ := by linarith
    have hzpos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
    have hden : (‖z‖ / 2) ^ ∑ i : ι, (a i : ℕ) ≤ ‖∏ i : ι, (1 - z ^ (a i : ℕ))‖ := by
      rw [norm_prod]
      have hstep : ∀ i ∈ (Finset.univ : Finset ι),
          (‖z‖ / 2) ^ (a i : ℕ) ≤ ‖1 - z ^ (a i : ℕ)‖ := by
        intro i _
        have hpow_ge : ‖z‖ ^ (a i : ℕ) ≥ 2 * (‖z‖ / 2) ^ (a i : ℕ) := by
          have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ (a i : ℕ) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (a i : ℕ) := pow_le_pow_right₀ (by norm_num) (a i).pos
          rw [div_pow]
          calc 2 * (‖z‖ ^ (a i : ℕ) / 2 ^ (a i : ℕ))
              = (2 / 2 ^ (a i : ℕ)) * ‖z‖ ^ (a i : ℕ) := by ring
            _ ≤ 1 * ‖z‖ ^ (a i : ℕ) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hzpos.le _)
                rw [div_le_one (pow_pos (by norm_num) _)]
                exact h2a
            _ = ‖z‖ ^ (a i : ℕ) := one_mul _
        have hhalf_ge_one : 1 ≤ (‖z‖ / 2) ^ (a i : ℕ) :=
          one_le_pow₀ (by linarith)
        have htri : ‖z‖ ^ (a i : ℕ) - 1 ≤ ‖1 - z ^ (a i : ℕ)‖ := by
          have := norm_sub_norm_le (z ^ (a i : ℕ)) 1
          rw [norm_sub_rev, norm_one, norm_pow] at this
          exact this
        linarith
      calc (‖z‖ / 2) ^ ∑ i : ι, (a i : ℕ)
          = ∏ i : ι, (‖z‖ / 2) ^ (a i : ℕ) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ i : ι, ‖1 - z ^ (a i : ℕ)‖ :=
            Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (by positivity) _) hstep
    have hden_pos : 0 < (‖z‖ / 2) ^ ∑ i : ι, (a i : ℕ) := pow_pos (by linarith) _
    have hnum_pow :
        ‖z ^ 2 * z ^ (x - 1 - ((q * P : ℕ) : ℤ))‖ = ‖z‖ ^ (x + 1 - ((q * P : ℕ) : ℤ)) := by
      rw [← zpow_natCast z 2, ← zpow_add₀ hz0, norm_zpow]
      congr 1
      omega
    have hsum_ge_one : 1 ≤ ∑ i : ι, (a i : ℕ) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (a i₀).pos
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j : ℕ)) (Finset.mem_univ i₀))
    have hexp_le : x + 1 - ((q * P : ℕ) : ℤ) ≤ ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) := by
      omega
    have hnum_le :
        ‖z‖ ^ (x + 1 - ((q * P : ℕ) : ℤ)) ≤ ‖z‖ ^ ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) :=
      zpow_le_zpow_right₀ hz1.le hexp_le
    rw [show z ^ 2 * f z =
        (z ^ 2 * z ^ (x - 1 - ((q * P : ℕ) : ℤ))) / ∏ i : ι, (1 - z ^ (a i : ℕ)) by
          dsimp only [f]; ring,
      norm_div, hnum_pow]
    calc ‖z‖ ^ (x + 1 - ((q * P : ℕ) : ℤ)) / ‖∏ i : ι, (1 - z ^ (a i : ℕ))‖
        ≤ ‖z‖ ^ ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) / (‖z‖ / 2) ^ ∑ i : ι, (a i : ℕ) :=
          div_le_div₀ (zpow_nonneg hzpos.le _) hnum_le hden_pos hden
      _ = (2 : ℝ) ^ ∑ i : ι, (a i : ℕ) := by
          rw [zpow_natCast, div_pow, div_div_eq_mul_div,
            mul_div_cancel_left₀ _ (pow_ne_zero _ hzpos.ne')]
  exact TauCeti.Contour.meromorphicAtInfty_and_residueAtInfty_eq_zero_of_norm_sq_mul_le
    hR hdiff hbdd

end

end Papers.arxiv_2404_13989
