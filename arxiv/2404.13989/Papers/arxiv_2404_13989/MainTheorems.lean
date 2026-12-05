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

public import PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes
public import PaperLib.NumberTheory.Denumerant.Residue
public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius

import PaperLib.Analysis.Contour.ResidueAtInfty
import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2404_13989.ResidueLemmas
import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Three Reduction Formulas for the Denumerant Function

This module formalizes Theorems 1.1, 1.2, and 1.3 of Liu–Xin–Zhang (`arXiv:2404.13989`):

- `mainThm1`: Ehrhart-type reduction for $p_A(n) - p_A(r)$ whenever
  $n = q \prod_i a_i + r$ (generalized beyond $r < \prod_i a_i$ and without distinctness when
  $a_i = 1$).
- `mainThm2`: Sertöz–Özlük-type evaluation of $p_A(\prod_i a_i - x)$ for
  $1 \le x \le \sum_i a_i - 1$ and injective pairwise coprime weights.
- `mainThm3`: Brown–Chou–Shiue-type reciprocity formula relating
  $p_A(\prod_i a_i - x) + (-1)^k p_A(x - \sum_i a_i)$ for $\sum_i a_i \le x \le \prod_i a_i$.

## Source correspondence

- `main.tex` (`arXiv:2404.13989`), Theorem `\label{MainThm1}`,
  Theorem `\label{MainThm2}`, and Theorem `\label{MainThm3}`.

## Formalization Notes

None.
-/

open Bornology Complex Filter Topology
open scoped Finset

namespace Papers.arxiv_2404_13989

public section

private lemma prod_one_sub_pow_meromorphicAt {ι : Type*} [Fintype ι] (a : ι → ℕ+) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ ∏ i : ι, (1 - z ^ (a i : ℕ))) s :=
  (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    analyticAt_const.sub (analyticAt_id.pow (a i : ℕ))).meromorphicAt

private lemma zpow_div_prod_one_sub_meromorphicAt {ι : Type*} [Fintype ι] (a : ι → ℕ+)
    (k : ℤ) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ z ^ k / ∏ i : ι, (1 - z ^ (a i : ℕ))) s := by
  have heq : (fun z : ℂ ↦ z ^ k / ∏ i : ι, (1 - z ^ (a i : ℕ))) =
      (fun z : ℂ ↦ z ^ k) * (fun z : ℂ ↦ ∏ i : ι, (1 - z ^ (a i : ℕ)))⁻¹ := by
    ext z
    simp [div_eq_mul_inv]
  rw [heq]
  exact ((MeromorphicAt.id s).zpow k).mul (prod_one_sub_pow_meromorphicAt a s).inv

private lemma residue_zero_eq_neg_residue_one_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ+) (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {m : ℤ} (hm : m ≤ (∑ i : ι, (a i : ℤ)) - 1) (q : ℕ) :
    let P : ℕ := ∏ i : ι, (a i : ℕ)
    let f : ℂ → ℂ := fun z ↦
      z ^ (m - 1) * (z ^ (-((q * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))
    TauCeti.Contour.residue f 0 = -TauCeti.Contour.residue f 1 := by
  classical
  intro P f
  set k : ℕ := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  set R : Finset ℂ := nontrivialUnityRoots a
  set S : Finset ℂ := insert (1 : ℂ) R with hS_def
  let ξ : ↥S → ℂ := Subtype.val
  let r : ↥S → ℕ+ := fun s ↦ if s.1 = 1 then ⟨k, hk_pos⟩ else 1
  have hξ_inj : Function.Injective ξ := Subtype.coe_injective
  have hξ0 : ∀ s : ↥S, ξ s ≠ 0 := by
    intro ⟨z, hz⟩
    dsimp only [ξ]
    rcases Finset.mem_insert.mp hz with rfl | hzR
    · exact one_ne_zero
    · obtain ⟨_, i, hi⟩ := (mem_nontrivialUnityRoots_iff a).mp hzR
      intro h0
      rw [h0, zero_pow (a i).ne_zero] at hi
      exact zero_ne_one hi
  have h1_nmem : (1 : ℂ) ∉ R := by
    intro h1
    exact ((mem_nontrivialUnityRoots_iff a).mp h1).1 rfl
  have hfac := prod_one_sub_pow_factorization a ha
  have hprod_eq :
      ∀ z : ℂ, ∏ i : ι, (1 - z ^ (a i : ℕ)) = (-1 : ℂ) ^ k * ∏ s : ↥S, (z - ξ s) ^ (r s : ℕ) := by
    intro z
    rw [hfac.1 z, mul_assoc]
    congr 1
    have hfin :
        (∏ s : ↥S, (z - ξ s) ^ (r s : ℕ)) = ∏ x ∈ S, (z - x) ^ (if x = 1 then k else 1) := by
      rw [← Finset.prod_attach S fun x ↦ (z - x) ^ (if x = 1 then k else 1)]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      dsimp only [ξ, r]
      by_cases hs1 : s.1 = 1
      · simp [hs1]
      · simp [hs1]
    rw [hfin, hS_def, Finset.prod_insert h1_nmem]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun ζ hζ ↦ ?_
    have hne : ζ ≠ 1 := ((mem_nontrivialUnityRoots_iff a).mp hζ).1
    simp [hne]
  have hsum_r : (∑ s : ↥S, (r s : ℤ)) = ∑ i : ι, (a i : ℤ) := by
    have hnat : (∑ s : ↥S, (r s : ℕ)) = ∑ i : ι, (a i : ℕ) := by
      have hfin : (∑ s : ↥S, (r s : ℕ)) = ∑ x ∈ S, (if x = 1 then k else 1) := by
        rw [← Finset.sum_attach S fun x ↦ if x = 1 then k else 1]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [r]
        by_cases hs1 : s.1 = 1
        · simp [hs1]
        · simp [hs1]
      rw [hfin, hS_def, Finset.sum_insert h1_nmem]
      simp only [↓reduceIte]
      have hR_sum : (∑ ζ ∈ R, (if ζ = 1 then k else 1)) = R.card := by
        calc (∑ ζ ∈ R, (if ζ = 1 then k else 1))
            = ∑ _ζ ∈ R, 1 := Finset.sum_congr rfl fun ζ hζ ↦ by
                simp [((mem_nontrivialUnityRoots_iff a).mp hζ).1]
          _ = R.card := by simp
      rw [hR_sum]
      exact hfac.2
    exact_mod_cast hnat
  set g₁ : ℂ → ℂ :=
    fun z ↦ z ^ (m - ((q * P : ℕ) : ℤ) - 1) / ∏ s : ↥S, (z - ξ s) ^ (r s : ℕ)
  set g₂ : ℂ → ℂ := fun z ↦ z ^ (m - 1) / ∏ s : ↥S, (z - ξ s) ^ (r s : ℕ)
  have hb₁ : m - ((q * P : ℕ) : ℤ) ≤ (∑ s : ↥S, (r s : ℤ)) - 1 := by omega
  have hb₂ : m ≤ (∑ s : ↥S, (r s : ℤ)) - 1 := by omega
  have hres₁ := lemma_resNonegit r ξ hξ0 hξ_inj hb₁
  have hres₂ := lemma_resNonegit r ξ hξ0 hξ_inj hb₂
  have hf_eq_nhds : ∀ z₀ : ℂ, (∀ᶠ z in 𝓝[≠] z₀, z ≠ 0) →
      f =ᶠ[𝓝[≠] z₀] fun z ↦ (-1 : ℂ) ^ k * (g₁ z - g₂ z) := by
    intro z₀ hz₀
    filter_upwards [hz₀] with z hz
    dsimp only [f, g₁, g₂]
    have hpow_sub :
        z ^ (m - 1) * (z ^ (-((q * P : ℕ) : ℤ)) - 1) =
          z ^ (m - ((q * P : ℕ) : ℤ) - 1) - z ^ (m - 1) := by
      rw [mul_sub, mul_one, ← zpow_add₀ hz]
      congr 2
      ring
    have hk_inv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      have hsq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      exact inv_eq_of_mul_eq_one_left hsq
    rw [hpow_sub, hprod_eq z, ← sub_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((-1 : ℂ) ^ k),
      hk_inv]
    ring
  have hg₁_mero : ∀ z₀ : ℂ, MeromorphicAt g₁ z₀ := by
    intro z₀
    have heq : g₁ = (fun z : ℂ ↦ z ^ (m - ((q * P : ℕ) : ℤ) - 1)) *
        (fun z : ℂ ↦ ∏ s : ↥S, (z - ξ s) ^ (r s : ℕ))⁻¹ := by
      ext z
      simp [g₁, div_eq_mul_inv]
    rw [heq]
    exact ((MeromorphicAt.id z₀).zpow _).mul
      ((Finset.analyticAt_fun_prod Finset.univ fun s _ ↦
        (analyticAt_id.sub analyticAt_const).pow (r s : ℕ)).meromorphicAt.inv)
  have hg₂_mero : ∀ z₀ : ℂ, MeromorphicAt g₂ z₀ := by
    intro z₀
    have heq : g₂ = (fun z : ℂ ↦ z ^ (m - 1)) *
        (fun z : ℂ ↦ ∏ s : ↥S, (z - ξ s) ^ (r s : ℕ))⁻¹ := by
      ext z
      simp [g₂, div_eq_mul_inv]
    rw [heq]
    exact ((MeromorphicAt.id z₀).zpow _).mul
      ((Finset.analyticAt_fun_prod Finset.univ fun s _ ↦
        (analyticAt_id.sub analyticAt_const).pow (r s : ℕ)).meromorphicAt.inv)
  have hres_at : ∀ z₀ : ℂ, (∀ᶠ z in 𝓝[≠] z₀, z ≠ 0) →
      TauCeti.Contour.residue f z₀ =
        (-1 : ℂ) ^ k * (TauCeti.Contour.residue g₁ z₀ - TauCeti.Contour.residue g₂ z₀) := by
    intro z₀ hz₀
    rw [TauCeti.Contour.residue_congr_nhdsNE (hf_eq_nhds z₀ hz₀),
      TauCeti.Contour.residue_const_mul]
    change (-1 : ℂ) ^ k * TauCeti.Contour.residue (g₁ - g₂) z₀ = _
    rw [TauCeti.Contour.residue_sub (hg₁_mero z₀) (hg₂_mero z₀)]
  have h0_nhds : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have hξ_nhds : ∀ s : ↥S, ∀ᶠ z : ℂ in 𝓝[≠] (ξ s), z ≠ 0 := fun s ↦
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hξ0 s))
  have hsum_poles :
      TauCeti.Contour.residue f 0 = -∑ s : ↥S, TauCeti.Contour.residue f (ξ s) := by
    rw [hres_at 0 h0_nhds, hres₁, hres₂]
    simp_rw [hres_at (ξ _) (hξ_nhds _)]
    change (-1 : ℂ) ^ k *
        ((-∑ i : ↥S, TauCeti.Contour.residue g₁ (ξ i)) -
          (-∑ i : ↥S, TauCeti.Contour.residue g₂ (ξ i))) =
      -∑ x : ↥S, (-1 : ℂ) ^ k *
        (TauCeti.Contour.residue g₁ (ξ x) - TauCeti.Contour.residue g₂ (ξ x))
    have hdiff_sum :
        (-∑ i : ↥S, TauCeti.Contour.residue g₁ (ξ i)) -
            (-∑ i : ↥S, TauCeti.Contour.residue g₂ (ξ i)) =
          -∑ i : ↥S, (TauCeti.Contour.residue g₁ (ξ i) - TauCeti.Contour.residue g₂ (ξ i)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff_sum, mul_neg, Finset.mul_sum]
  have hsplit_S :
      ∑ s : ↥S, TauCeti.Contour.residue f (ξ s) =
        TauCeti.Contour.residue f 1 + ∑ ζ ∈ R, TauCeti.Contour.residue f ζ := by
    have hattach :
        ∑ s : ↥S, TauCeti.Contour.residue f (ξ s) =
          ∑ x ∈ S, TauCeti.Contour.residue f x := by
      rw [← Finset.sum_attach S fun x ↦ TauCeti.Contour.residue f x]
      rfl
    rw [hattach, hS_def, Finset.sum_insert h1_nmem]
  have hR_zero : ∑ ζ ∈ R, TauCeti.Contour.residue f ζ = 0 :=
    Finset.sum_eq_zero fun ζ hζ ↦ residue_nontrivialUnityRoot_eq_zero a ha m q hζ
  rw [hsum_poles, hsplit_S, hR_zero, add_zero]

/-- **Theorem 1.1:** Let $A = \{a_1, \dots, a_k\}$ be pairwise coprime
positive integers (`Nonempty ι`), and let $n = q \prod_{i} a_i + r$. Then
$$p_A(n) = p_A(r) + (-1)^k (n - r) \sum_{i=0}^{k-2} \frac{(r - n)^i}{(i+1)!(k-i-2)!}
\mathcal{B}_{k-i-2}(-r; a_1, \dots, a_k).$$
(This generalizes the paper statement to arbitrary $r : \mathbb{N}$, without requiring
$r < \prod_i a_i$ or distinctness of unit weights.) -/
theorem mainThm1 {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * ∏ i : ι, (a i : ℕ) + r) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        (-1 : ℚ) ^ Fintype.card ι * ((n : ℚ) - (r : ℚ)) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            ((((r : ℚ) - (n : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (-(r : ℚ))) := by
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set f : ℂ → ℂ :=
    fun z ↦ z ^ (-(r : ℤ) - 1) * (z ^ (-((q * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))
  have hsum_pos : (0 : ℤ) ≤ (∑ i : ι, (a i : ℤ)) - 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : (1 : ℤ) ≤ ∑ i : ι, (a i : ℤ) := by
      have ha1 : (1 : ℤ) ≤ (a i₀ : ℤ) := by exact_mod_cast (a i₀).pos
      exact le_trans ha1
        (Finset.single_le_sum (f := fun j : ι ↦ (a j : ℤ))
          (fun j _ ↦ by positivity) (Finset.mem_univ i₀))
    omega
  have hm : -(r : ℤ) ≤ (∑ i : ι, (a i : ℤ)) - 1 := by omega
  have hres_zero_one := residue_zero_eq_neg_residue_one_of_le a ha hm q
  have hcongr0 :
      f =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ ↦ z ^ (-(n : ℤ) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) -
          (fun z : ℂ ↦ z ^ (-(r : ℤ) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    dsimp only [f, Pi.sub_apply]
    rw [mul_sub, mul_one, sub_div]
    congr 2
    rw [← zpow_add₀ hz, hn]
    congr 1
    push_cast
    ring
  have hres0 :
      TauCeti.Contour.residue f 0 =
        (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℂ) -
          (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℂ) := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr0,
      TauCeti.Contour.residue_sub
        (zpow_div_prod_one_sub_meromorphicAt a (-(n : ℤ) - 1) 0)
        (zpow_div_prod_one_sub_meromorphicAt a (-(r : ℤ) - 1) 0)]
    have hn_res := ctDenumerant_residue a (-(n : ℤ))
    have hr_res := ctDenumerant_residue a (-(r : ℤ))
    rw [neg_neg] at hn_res hr_res
    rw [hn_res, hr_res]
  have hres1 := neg_residue_one_eq_bernoulliBarnes_sum a (-(r : ℤ)) q
  have hC :
      ((Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) : ℂ) -
          ((Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) : ℂ) =
        (((-1 : ℚ) ^ Fintype.card ι * ((q * P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((q * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (-(r : ℚ))) : ℚ) : ℂ) := by
    have hcomb := hres0.symm.trans (hres_zero_one.trans hres1)
    simpa [P] using hcomb
  have hQ :
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) -
          (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) =
        (-1 : ℚ) ^ Fintype.card ι * ((q * P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((q * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (-(r : ℚ))) := by
    exact_mod_cast hC
  have hnr : ((n : ℚ) - (r : ℚ)) = ((q * P : ℕ) : ℚ) := by
    rw [hn]
    push_cast
    ring
  have hrn : ((r : ℚ) - (n : ℚ)) = -((q * P : ℕ) : ℚ) := by
    rw [hn]
    push_cast
    ring
  rw [hnr, hrn]
  exact eq_add_of_sub_eq' hQ

private lemma sum_le_prod_of_two_le (T : Finset ℕ) (hT : T.Nonempty) (h2 : ∀ m ∈ T, 2 ≤ m) :
    (∑ m ∈ T, m) ≤ ∏ m ∈ T, m ∧ 2 ≤ ∏ m ∈ T, m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [h2 x (Finset.mem_singleton_self x)]
    · have ih' := ih hs fun m hm ↦ h2 m (Finset.mem_insert_of_mem hm)
      have hx2 : 2 ≤ x := h2 x (Finset.mem_insert_self x s)
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      refine ⟨?_, ?_⟩
      · nlinarith [ih'.1, ih'.2]
      · nlinarith [ih'.2]

private lemma sum_sub_one_le_prod_finset (S : Finset ℕ) (hpos : ∀ m ∈ S, 1 ≤ m) :
    (∑ m ∈ S, m) - 1 ≤ ∏ m ∈ S, m := by
  classical
  by_cases h1 : 1 ∈ S
  · set T : Finset ℕ := S.erase 1
    have hST : insert 1 T = S := Finset.insert_erase h1
    have h1T : 1 ∉ T := Finset.notMem_erase 1 S
    have hT2 : ∀ m ∈ T, 2 ≤ m := by
      intro m hm
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm
      have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
      have := hpos m hmS
      omega
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have hS1 : S = {1} := by simpa [hTe] using hST.symm
      simp [hS1]
    · have hle := (sum_le_prod_of_two_le T hTne hT2).1
      rw [← hST, Finset.sum_insert h1T, Finset.prod_insert h1T, one_mul]
      omega
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS2 : ∀ m ∈ S, 2 ≤ m := by
        intro m hm
        have hm1 : m ≠ 1 := fun h ↦ h1 (h ▸ hm)
        have := hpos m hm
        omega
      have hle := (sum_le_prod_of_two_le S hSne hS2).1
      omega

/-- Auxiliary bound used in Theorem 1.2: for any injective family
`a : ι → ℕ+`, $\sum_i a_i - 1 \le \prod_i a_i$. -/
theorem sum_sub_one_le_prod_of_injective {ι : Type*} [Fintype ι] (a : ι → ℕ+)
    (ha_inj : Function.Injective a) :
    (∑ i : ι, (a i : ℕ)) - 1 ≤ ∏ i : ι, (a i : ℕ) := by
  classical
  set S : Finset ℕ := Finset.univ.image fun i : ι ↦ (a i : ℕ)
  have hinj : Function.Injective fun i : ι ↦ (a i : ℕ) := fun i j hij ↦
    ha_inj (PNat.coe_injective hij)
  have hsum : (∑ i : ι, (a i : ℕ)) = ∑ m ∈ S, m :=
    (Finset.sum_image (f := fun m : ℕ ↦ m) fun i _ j _ h ↦ hinj h).symm
  have hprod : (∏ i : ι, (a i : ℕ)) = ∏ m ∈ S, m :=
    (Finset.prod_image (f := fun m : ℕ ↦ m) fun i _ j _ h ↦ hinj h).symm
  rw [hsum, hprod]
  refine sum_sub_one_le_prod_finset S fun m hm ↦ ?_
  rw [Finset.mem_image] at hm
  obtain ⟨i, _, rfl⟩ := hm
  exact (a i).pos

/-- **Theorem 1.2:** Let $A = \{a_1, \dots, a_k\}$ be a set of pairwise
relatively prime positive integers (`ha_inj`, `ha`), and let $1 \le x \le \sum_i a_i - 1$. Then
$$p_A\Bigl(\prod_{i} a_i - x\Bigr) = (-1)^k \Bigl(\prod_i a_i\Bigr) \sum_{i=0}^{k-2}
\frac{(-\prod_i a_i)^i}{(i+1)!(k-i-2)!} \mathcal{B}_{k-i-2}(x; a_1, \dots, a_k).$$ -/
theorem mainThm2 {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℕ+)
    (ha_inj : Function.Injective a)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ (∑ i : ι, (a i : ℕ)) - 1) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (((∏ i : ι, (a i : ℕ)) - x : ℕ) : ℤ) : ℚ) =
      (-1 : ℚ) ^ Fintype.card ι * ((∏ i : ι, (a i : ℕ) : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (Fintype.card ι - 1),
          (((-((∏ i : ι, (a i : ℕ) : ℕ) : ℚ)) ^ i /
            (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes
              (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
              (Fintype.card ι - i - 2)).eval (x : ℚ)) := by
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set f : ℂ → ℂ :=
    fun z ↦ z ^ ((x : ℤ) - 1) * (z ^ (-((1 * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))
  have hm : (x : ℤ) ≤ (∑ i : ι, (a i : ℤ)) - 1 := by
    have hsum_pos : 1 ≤ ∑ i : ι, (a i : ℕ) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (a i₀).pos
        (Finset.single_le_sum (f := fun j : ι ↦ (a j : ℕ))
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hsum_cast : (∑ i : ι, (a i : ℤ)) = ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    omega
  have hres_zero_one := residue_zero_eq_neg_residue_one_of_le a ha hm 1
  have hcongr0 :
      f =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ ↦ z ^ (((x : ℤ) - (P : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) -
          (fun z : ℂ ↦ z ^ ((x : ℤ) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    dsimp only [f, Pi.sub_apply]
    rw [mul_sub, mul_one, sub_div]
    congr 2
    rw [← zpow_add₀ hz]
    congr 1
    simp only [one_mul]
    ring
  have hxP : x ≤ P := le_trans hx2 (sum_sub_one_le_prod_of_injective a ha_inj)
  have hres0 :
      TauCeti.Contour.residue f 0 =
        (Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℂ) := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr0,
      TauCeti.Contour.residue_sub
        (zpow_div_prod_one_sub_meromorphicAt a (((x : ℤ) - (P : ℤ)) - 1) 0)
        (zpow_div_prod_one_sub_meromorphicAt a ((x : ℤ) - 1) 0)]
    have h1 := ctDenumerant_residue a ((x : ℤ) - (P : ℤ))
    have h2 := ctDenumerant_residue a (x : ℤ)
    have hxP_eq : -((x : ℤ) - (P : ℤ)) = ((P - x : ℕ) : ℤ) := by omega
    have hx_neg : -(x : ℤ) < 0 := by omega
    rw [hxP_eq] at h1
    rw [Nat.denumerant_of_neg _ hx_neg, Nat.cast_zero] at h2
    rw [h1, h2, sub_zero]
  have hres1 := neg_residue_one_eq_bernoulliBarnes_sum a (x : ℤ) 1
  have hC :
      ((Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℚ) : ℂ) =
        (((-1 : ℚ) ^ Fintype.card ι * ((1 * P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((1 * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (x : ℚ)) : ℚ) : ℂ) := by
    have hcomb := hres0.symm.trans (hres_zero_one.trans hres1)
    simpa [P] using hcomb
  have hQ :
      (Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℚ) =
        (-1 : ℚ) ^ Fintype.card ι * ((1 * P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((1 * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (x : ℚ)) := by
    exact_mod_cast hC
  simpa [P] using hQ

/-- **Theorem 1.3:** Let $A = \{a_1, \dots, a_k\}$ be pairwise relatively
prime positive integers (`Nonempty ι`), and let $\sum_i a_i \le x \le \prod_i a_i$. Then
$$p_A\Bigl(\prod_i a_i - x\Bigr) + (-1)^k p_A\Bigl(x - \sum_i a_i\Bigr) =
(-1)^k \Bigl(\prod_i a_i\Bigr) \sum_{i=0}^{k-2}
\frac{(-\prod_i a_i)^i}{(i+1)!(k-i-2)!} \mathcal{B}_{k-i-2}(x; a_1, \dots, a_k).$$ -/
theorem mainThm3 {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℕ+)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    {x : ℕ} (hx1 : ∑ i : ι, (a i : ℕ) ≤ x) (hx2 : x ≤ ∏ i : ι, (a i : ℕ)) :
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (((∏ i : ι, (a i : ℕ)) - x : ℕ) : ℤ) : ℚ) +
        (-1 : ℚ) ^ Fintype.card ι *
          (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℚ) =
      (-1 : ℚ) ^ Fintype.card ι * ((∏ i : ι, (a i : ℕ) : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (Fintype.card ι - 1),
          (((-((∏ i : ι, (a i : ℕ) : ℕ) : ℚ)) ^ i /
            (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes
              (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
              (Fintype.card ι - i - 2)).eval (x : ℚ)) := by
  classical
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set k : ℕ := Fintype.card ι
  set G : ℂ → ℂ :=
    fun z ↦ z ^ ((x : ℤ) - 1) * (z ^ (-((1 * P : ℕ) : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))
  set G₀ : ℂ → ℂ :=
    fun z ↦ z ^ ((x : ℤ) - 1 - ((1 * P : ℕ) : ℤ)) / ∏ i : ι, (1 - z ^ (a i : ℕ))
  set G₁ : ℂ → ℂ :=
    fun z ↦ -(z ^ ((x : ℤ) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ)))
  set S : Finset ℂ := insert 0 (insert 1 (nontrivialUnityRoots a)) with hS_def
  have hfac := (prod_one_sub_pow_factorization a ha).1
  have hdiff : DifferentiableOn ℂ G (S : Set ℂ)ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Finset.mem_coe, hS_def, Finset.mem_insert, not_or] at hz
    have hz0 : z ≠ 0 := hz.1
    have hz1 : z ≠ 1 := hz.2.1
    have hzR : z ∉ nontrivialUnityRoots a := hz.2.2
    have hprod_ne : (∏ i : ι, (1 - z ^ (a i : ℕ))) ≠ 0 := by
      rw [hfac z]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (sub_ne_zero.mpr hz1))) ?_
      refine Finset.prod_ne_zero_iff.mpr fun ζ hζ ↦ sub_ne_zero.mpr ?_
      rintro rfl
      exact hzR hζ
    have hnum_diff :
        DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((x : ℤ) - 1) * (w ^ (-((1 * P : ℕ) : ℤ)) - 1)) z :=
      ((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz0)).mul
        (((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz0)).sub_const 1)
    have hden_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i : ι, (1 - w ^ (a i : ℕ))) z :=
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        analyticAt_const.sub (analyticAt_id.pow (a i : ℕ))).differentiableAt
    exact (hnum_diff.div hden_diff hprod_ne).differentiableWithinAt
  have hmero : ∀ s ∈ S, MeromorphicAt G s := by
    intro s _
    have heq : G =
        ((fun z : ℂ ↦ z ^ ((x : ℤ) - 1)) * ((fun z : ℂ ↦ z ^ (-((1 * P : ℕ) : ℤ))) - 1)) *
          (fun z : ℂ ↦ ∏ i : ι, (1 - z ^ (a i : ℕ)))⁻¹ := by
      ext z
      simp [G, div_eq_mul_inv]
    rw [heq]
    exact (((MeromorphicAt.id s).zpow _).mul
      (((MeromorphicAt.id s).zpow _).sub (MeromorphicAt.const 1 s))).mul
      (prod_one_sub_pow_meromorphicAt a s).inv
  have hG₀_infty :=
    residueAtInfty_div_prod_one_sub_eq_zero a (x := (x : ℤ)) (q := 1) (by omega)
  have hG₁_pullback :
      ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
        G₁ w⁻¹ / w ^ 2 =
          (-1 : ℂ) ^ (k + 1) *
            (w ^ ((∑ i : ι, (a i : ℤ)) - (x : ℤ) - 1) / ∏ i : ι, (1 - w ^ (a i : ℕ))) := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    have hprod_inv :
        ∏ i : ι, (1 - (w⁻¹) ^ (a i : ℕ)) =
          (-1 : ℂ) ^ k * (w ^ (∑ i : ι, (a i : ℕ)))⁻¹ * ∏ i : ι, (1 - w ^ (a i : ℕ)) := by
      have heach : ∀ i : ι,
          1 - (w⁻¹) ^ (a i : ℕ) = ((-1 : ℂ) * (w ^ (a i : ℕ))⁻¹) * (1 - w ^ (a i : ℕ)) := by
        intro i
        have hwi : w ^ (a i : ℕ) ≠ 0 := pow_ne_zero _ hw
        rw [inv_pow]
        field_simp [hwi]
        ring
      simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, k,
        Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    have hnum_inv : -((w⁻¹) ^ ((x : ℤ) - 1)) / w ^ 2 = -w ^ (1 - (x : ℤ) - 2) := by
      rw [inv_zpow, ← zpow_neg, ← zpow_natCast w 2, div_eq_mul_inv, ← zpow_neg,
        neg_mul, ← zpow_add₀ hw]
      congr 2
      ring
    have hsum_cast : (∑ i : ι, (a i : ℤ)) = ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    have hk_ne : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hw_sum_ne : w ^ (∑ i : ι, (a i : ℕ)) ≠ 0 := pow_ne_zero _ hw
    dsimp only [G₁]
    calc -((w⁻¹) ^ ((x : ℤ) - 1) / ∏ i : ι, (1 - (w⁻¹) ^ (a i : ℕ))) / w ^ 2
        = (-((w⁻¹) ^ ((x : ℤ) - 1)) / w ^ 2) / ∏ i : ι, (1 - (w⁻¹) ^ (a i : ℕ)) := by ring
      _ = -w ^ (1 - (x : ℤ) - 2) /
            ((-1 : ℂ) ^ k * (w ^ ∑ i : ι, (a i : ℕ))⁻¹ * ∏ i : ι, (1 - w ^ (a i : ℕ))) := by
            rw [hnum_inv, hprod_inv]
      _ = (-1 : ℂ) * ((-1 : ℂ) ^ k)⁻¹ *
            ((w ^ (1 - (x : ℤ) - 2) * w ^ ∑ i : ι, (a i : ℕ)) /
              ∏ i : ι, (1 - w ^ (a i : ℕ))) := by
            field_simp [hk_ne, hw_sum_ne]
      _ = (-1 : ℂ) ^ (k + 1) *
            (w ^ ((∑ i : ι, (a i : ℤ)) - (x : ℤ) - 1) / ∏ i : ι, (1 - w ^ (a i : ℕ))) := by
            have hinv_k : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
              have hsq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]
                norm_num
              exact inv_eq_of_mul_eq_one_left hsq
            rw [hinv_k, pow_succ', ← zpow_natCast w (∑ i : ι, (a i : ℕ)), ← zpow_add₀ hw,
              hsum_cast]
            congr 2
            ring
  have hG₁_infty : TauCeti.Contour.MeromorphicAtInfty G₁ := by
    rw [TauCeti.Contour.meromorphicAtInfty_iff]
    have hmero_rhs :
        MeromorphicAt
          (fun w : ℂ ↦
            (-1 : ℂ) ^ (k + 1) *
              (w ^ ((∑ i : ι, (a i : ℤ)) - (x : ℤ) - 1) / ∏ i : ι, (1 - w ^ (a i : ℕ))))
          0 :=
      (MeromorphicAt.const _ 0).mul (zpow_div_prod_one_sub_meromorphicAt a _ 0)
    have hw_sq :
        (fun w : ℂ ↦ G₁ w⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun w ↦
            w ^ 2 *
              ((-1 : ℂ) ^ (k + 1) *
                (w ^ ((∑ i : ι, (a i : ℤ)) - (x : ℤ) - 1) / ∏ i : ι, (1 - w ^ (a i : ℕ)))) := by
      filter_upwards [hG₁_pullback, self_mem_nhdsWithin] with w hw (hw0 : w ≠ 0)
      rw [← hw, mul_div_cancel₀ _ (pow_ne_zero 2 hw0)]
    exact (((MeromorphicAt.id 0).pow 2).mul hmero_rhs).congr hw_sq.symm
  have hG₁_res_infty :
      -TauCeti.Contour.residueAtInfty G₁ =
        (-1 : ℂ) ^ (k + 1) *
          (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℂ) := by
    rw [TauCeti.Contour.residueAtInfty_eq_neg_residue_div_sq, neg_neg,
      TauCeti.Contour.residue_congr_nhdsNE hG₁_pullback, TauCeti.Contour.residue_const_mul]
    have hres_sum := ctDenumerant_residue a ((∑ i : ι, (a i : ℤ)) - (x : ℤ))
    have hcast : (∑ i : ι, (a i : ℤ)) = ((∑ i : ι, (a i : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    have heq_neg :
        -((∑ i : ι, (a i : ℤ)) - (x : ℤ)) = ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) := by
      omega
    rw [heq_neg] at hres_sum
    rw [hres_sum]
  have hG_cobdd : G =ᶠ[cobounded ℂ] G₀ + G₁ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp only [G, G₀, G₁, Pi.add_apply]
    rw [mul_sub, mul_one, sub_div, sub_eq_add_neg, ← zpow_add₀ hz0]
    congr 2
  have hG_infty : TauCeti.Contour.MeromorphicAtInfty G :=
    (hG₀_infty.1.add hG₁_infty).congr_cobounded hG_cobdd.symm
  have hG_res_infty :
      -TauCeti.Contour.residueAtInfty G =
        (-1 : ℂ) ^ (k + 1) *
          (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℂ) := by
    rw [TauCeti.Contour.residueAtInfty_congr_cobounded hG_cobdd,
      TauCeti.Contour.residueAtInfty_add hG₀_infty.1 hG₁_infty, hG₀_infty.2, zero_add,
      hG₁_res_infty]
  have hglobal := TauCeti.Contour.sum_residue_eq_neg_residueAtInfty hdiff hmero hG_infty
  have h0_nmem : (0 : ℂ) ∉ insert (1 : ℂ) (nontrivialUnityRoots a) := by
    simp only [Finset.mem_insert, zero_ne_one, false_or]
    intro h0
    obtain ⟨_, i, hi⟩ := (mem_nontrivialUnityRoots_iff a).mp h0
    rw [zero_pow (a i).ne_zero] at hi
    exact zero_ne_one hi
  have h1_nmem : (1 : ℂ) ∉ nontrivialUnityRoots a := fun h1 ↦
    ((mem_nontrivialUnityRoots_iff a).mp h1).1 rfl
  have hR_zero :
      ∑ ζ ∈ nontrivialUnityRoots a, TauCeti.Contour.residue G ζ = 0 :=
    Finset.sum_eq_zero fun ζ hζ ↦ residue_nontrivialUnityRoot_eq_zero a ha (x : ℤ) 1 hζ
  rw [hS_def, Finset.sum_insert h0_nmem, Finset.sum_insert h1_nmem, hR_zero, add_zero,
    hG_res_infty] at hglobal
  have hG0_res :
      TauCeti.Contour.residue G 0 =
        (Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℂ) := by
    have hcongr0 : G =ᶠ[𝓝[≠] (0 : ℂ)] G₀ + G₁ := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      dsimp only [G, G₀, G₁, Pi.add_apply]
      rw [mul_sub, mul_one, sub_div, sub_eq_add_neg, ← zpow_add₀ hz]
      congr 2
    have hG₀_mero : MeromorphicAt G₀ 0 := zpow_div_prod_one_sub_meromorphicAt a _ 0
    have hG₁_mero : MeromorphicAt G₁ 0 := (zpow_div_prod_one_sub_meromorphicAt a _ 0).neg
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr0,
      TauCeti.Contour.residue_add hG₀_mero hG₁_mero]
    have h0_a := ctDenumerant_residue a ((x : ℤ) - (P : ℤ))
    have h0_b := ctDenumerant_residue a (x : ℤ)
    have hsum_pos : 1 ≤ ∑ i : ι, (a i : ℕ) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (a i₀).pos
        (Finset.single_le_sum (f := fun j : ι ↦ (a j : ℕ))
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hx_neg : -(x : ℤ) < 0 := by omega
    have hxP_eq : -((x : ℤ) - (P : ℤ)) = ((P - x : ℕ) : ℤ) := by omega
    rw [hxP_eq] at h0_a
    rw [Nat.denumerant_of_neg _ hx_neg, Nat.cast_zero] at h0_b
    have hG₀_val :
        TauCeti.Contour.residue G₀ 0 =
          (Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℂ) := by
      have hG₀_eq :
          G₀ = fun z : ℂ ↦ z ^ (((x : ℤ) - (P : ℤ)) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ)) := by
        ext z
        dsimp only [G₀]
        congr 2
        simp only [one_mul]
        ring
      rw [hG₀_eq, h0_a]
    have hG₁_val : TauCeti.Contour.residue G₁ 0 = 0 := by
      have hG₁_eq : G₁ = -(fun z : ℂ ↦ z ^ ((x : ℤ) - 1) / ∏ i : ι, (1 - z ^ (a i : ℕ))) := rfl
      rw [hG₁_eq, ← neg_one_smul ℂ _, TauCeti.Contour.residue_const_smul, h0_b, smul_zero]
    rw [hG₀_val, hG₁_val, add_zero]
  have hres1 := neg_residue_one_eq_bernoulliBarnes_sum a (x : ℤ) 1
  have hC :
      ((Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℚ) : ℂ) +
          (-1 : ℂ) ^ k *
            ((Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℚ) :
              ℂ) =
        (((-1 : ℚ) ^ Fintype.card ι * ((1 * P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((1 * P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (x : ℚ)) : ℚ) : ℂ) := by
    have hcomb :
        TauCeti.Contour.residue G 0 - (-1 : ℂ) ^ (k + 1) *
            (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℂ) =
          -TauCeti.Contour.residue G 1 := by
      rw [← hglobal]
      ring
    rw [hG0_res, pow_succ] at hcomb
    calc ((Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℚ) : ℂ) +
            (-1 : ℂ) ^ k *
              ((Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℚ) :
                ℂ)
        = (Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℂ) -
            (-1 : ℂ) ^ k * (-1 : ℂ) *
              (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℂ) := by
            push_cast
            ring
      _ = -TauCeti.Contour.residue G 1 := hcomb
      _ = _ := by simpa [G, P] using hres1
  have hC' :
      (((Nat.denumerant (fun i ↦ (a i : ℕ)) ((P - x : ℕ) : ℤ) : ℚ) +
          (-1 : ℚ) ^ Fintype.card ι *
            (Nat.denumerant (fun i ↦ (a i : ℕ)) ((x - ∑ i : ι, (a i : ℕ) : ℕ) : ℤ) : ℚ) : ℚ) :
          ℂ) =
        (((-1 : ℚ) ^ Fintype.card ι * ((P : ℕ) : ℚ) *
          ∑ i ∈ Finset.range (Fintype.card ι - 1),
            (((-((P : ℕ) : ℚ)) ^ i /
              (((i + 1).factorial : ℚ) * ((Fintype.card ι - i - 2).factorial : ℚ))) *
              (Polynomial.bernoulliBarnes
                (fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero))
                (Fintype.card ι - i - 2)).eval (x : ℚ)) : ℚ) : ℂ) := by
    simpa [k] using hC
  exact_mod_cast hC'

end

end Papers.arxiv_2404_13989
