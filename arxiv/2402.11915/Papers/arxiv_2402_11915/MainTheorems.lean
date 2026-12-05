module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2402_11915.Defs

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.Bertinian
import Papers.arxiv_2402_11915.Equidistribution
import Papers.arxiv_2402_11915.HSG
import Papers.arxiv_2402_11915.HypothesisH
import Papers.arxiv_2402_11915.Indecomposable
import Papers.arxiv_2402_11915.PolyDecomp

/-!
# Main PRG Construction and Theorems (`arXiv:2402.11915` §1 & §5)

This module proves the main theorems of *Optimal Pseudorandom Generators for Low-Degree Polynomials
Over Moderately Large Fields* (`arXiv:2402.11915`, Dwivedi–Guo–Volk):

* `lem_reduction` (`lem:reduction`, `main.tex:593-634`): random HSG-selected planes preserve
  indecomposability of degree-`≤ d` polynomials with probability at least `1 - 2^(d - 1) δ`.
* `lem_reduction_prime_degree` (`main.tex:682-694`): for indecomposable polynomials of prime degree
  `d' ≤ d`, the failure probability improves to `2 δ`.
* `thm_main2` (`thm:main2`, `main.tex:638-666`) and `thm_main` (`thm:main`, `main.tex:107-111`):
  explicit PRG (`prgOfHSG H`) fooling degree-`≤ d` polynomials with error `ε` and optimal seed
  length `O(d log n + log q)` whenever `char(𝔽_q) ≥ d(d - 1) + 1` and
  `q ≥ C (d 2^d / ε + d^4 / ε^2)`.
* `thm_prime_degree` (`thm:prime-degree`, `main.tex:670-696`) and `thm_prime_degree_intro`
  (`thm:prime-degree-intro`, `main.tex:128-130`): PRG for prime-degree polynomials up to `d` with
  polynomial field size `q ≥ C d^4 / ε^2`.
* Non-vacuity witnesses showing all theorem hypotheses are jointly satisfiable on concrete
  non-degenerate finite fields and polynomials.
-/

public section

namespace Papers.arxiv_2402_11915

open scoped Cslib.Probability.PMF

/-! ### 1. Auxiliary Helpers for Reduction and Degree-1 Polynomials -/

/-- Any HSG has nonnegative error parameter `δ ≥ 0` (testing on the constant polynomial `1`). -/
private lemma isPolyHSG_nonneg {F S : Type*} [Field F] [Fintype S] [Nonempty S] {n d : ℕ} {δ : ℝ}
    {H : S → (Fin n → F)} (hH : IsPolyHSG n d δ H) : 0 ≤ δ := by
  have h1 := hH 1 one_ne_zero (by simp)
  exact le_trans (by positivity) h1

/-- `restrictLine` commutes with coefficient-field extension along `toRatFuncAlgClosure F` and
preserves `subTransc`. -/
private lemma restrictLine_subTransc {F : Type*} [Field F] {n : ℕ} (b : Fin n → F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    restrictLine (fun j ↦ toRatFuncAlgClosure F (b j)) (subTransc p) =
      subTransc (restrictLine b p) := by
  let ιL : F →+* AlgebraicClosure (RatFunc F) := toRatFuncAlgClosure F
  have hmap_rl : ∀ q : MvPolynomial (Fin (n + 1)) F,
      restrictLine (fun j ↦ ιL (b j)) (MvPolynomial.map ιL q) =
        MvPolynomial.map ιL (restrictLine b q) := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r =>
      have h1 : restrictLine b (MvPolynomial.C r) = MvPolynomial.C r := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have h2 : restrictLine (fun j ↦ ιL (b j)) (MvPolynomial.C (ιL r)) =
          MvPolynomial.C (ιL r) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.map_C, h1, h2, MvPolynomial.map_C]
    | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, hq₁, hq₂, map_add, map_add]
    | mul_X q₁ j hq₁ =>
      rw [map_mul, MvPolynomial.map_X, map_mul, hq₁, map_mul, map_mul]
      congr 1
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [restrictLine_X_last, restrictLine_X_last, MvPolynomial.map_X]
      · rw [restrictLine_X_castSucc, restrictLine_X_castSucc, map_mul,
          MvPolynomial.map_C, MvPolynomial.map_X]
  rw [subTransc_eq_map_sub_C, subTransc_eq_map_sub_C, map_sub, hmap_rl]
  congr 1
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

/-- Descent of indecomposability from `AlgebraicClosure F` back to `F`. -/
private lemma isIndecomposable_of_map_algClosure {F : Type*} [Field F] {n : ℕ}
    {p : MvPolynomial (Fin n) F}
    (hp : IsIndecomposable (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)) :
    IsIndecomposable p := by
  have hdeg : (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p).totalDegree =
      p.totalDegree := by
    have hsupp : (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p).support = p.support := by
      ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree; rw [hsupp]
  refine ⟨hdeg ▸ hp.1, ?_⟩
  rintro ⟨h, g, hg, heq⟩
  apply hp.2
  refine ⟨MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h,
    g.map (algebraMap F (AlgebraicClosure F)),
    by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F _).injective], ?_⟩
  rw [heq, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  congr 1; apply RingHom.ext; intro r; simp

/-- Every degree-1 multivariate polynomial over a field is indecomposable. -/
private lemma isIndecomposable_of_totalDegree_eq_one {σ F : Type*} [Field F]
    {h : MvPolynomial σ F} (hh : h.totalDegree = 1) : IsIndecomposable h := by
  refine ⟨by omega, ?_⟩
  rintro ⟨h', g', hg', heq⟩
  have hg'_ne : g' ≠ 0 := fun h0 ↦ by simp [h0] at hg'
  have hh'_pos : 1 ≤ h'.totalDegree := by
    by_contra h0
    have hd0 : h'.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hC : (Polynomial.aeval h' g').totalDegree = 0 := by
      have haev : Polynomial.aeval h' g' = MvPolynomial.C (Polynomial.aeval (h'.coeff 0) g') := by
        conv_lhs => rw [hd0]
        simpa only [Algebra.ofId_apply, MvPolynomial.algebraMap_eq] using
          Polynomial.aeval_algHom_apply (Algebra.ofId F (MvPolynomial σ F)) (h'.coeff 0) g'
      rw [haev, MvPolynomial.totalDegree_C]
    rw [← heq] at hC; omega
  have hmul : g'.natDegree * h'.totalDegree = 1 := by
    rw [← hh, heq, totalDegree_aeval_polynomial hg'_ne hh'_pos]
  nlinarith

/-- Characteristic bound `d * (d - 1) + 1 ≤ ringChar Fq` implies `d' < ringChar Fq` for every
`1 ≤ d' ≤ d` over a finite field `Fq`. -/
private lemma lt_ringChar_of_le_of_mul_sub_one_lt {Fq : Type*} [Field Fq] [Finite Fq]
    {d d' : ℕ} (hd'1 : 1 ≤ d') (hd'd : d' ≤ d)
    (hchar : d * (d - 1) + 1 ≤ ringChar Fq) : d' < ringChar Fq := by
  obtain ⟨p, hp⟩ := CharP.exists Fq
  have hp_eq : ringChar Fq = p := ringChar.eq Fq p
  have hp_ne0 : p ≠ 0 := by
    intro h0; subst h0
    have hcz : CharZero Fq := CharP.charP_to_charZero Fq
    exact (Infinite.of_injective (Nat.cast : ℕ → Fq) (@Nat.cast_injective Fq _ hcz)).not_finite
      ‹Finite Fq›
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero Fq p).resolve_right hp_ne0
  rcases eq_or_lt_of_le hd'1 with rfl | hd'2
  · rw [hp_eq]; exact hp_prime.one_lt
  · have h1 : d' ≤ d' * (d' - 1) := Nat.le_mul_of_pos_right d' (by omega)
    have h2 : d' * (d' - 1) ≤ d * (d - 1) :=
      Nat.mul_le_mul hd'd (Nat.sub_le_sub_right hd'd 1)
    omega

/-- Evaluating `f = g(h)` at a distribution is the pushforward by `g.eval` of evaluating `h`. -/
private lemma map_eval_aeval_eq {F : Type*} [Field F] {n : ℕ} (ν : PMF (Fin n → F))
    (h : MvPolynomial (Fin n) F) (g : Polynomial F) :
    ν.map (fun x ↦ MvPolynomial.eval x (Polynomial.aeval h g)) =
      (ν.map (fun x ↦ MvPolynomial.eval x h)).map (fun y ↦ g.eval y) := by
  rw [PMF.map_comp]
  congr 1; funext x
  change MvPolynomial.eval x (Polynomial.aeval h g) = g.eval (MvPolynomial.eval x h)
  rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [MvPolynomial.algebraMap_eq]

/-- Product-space evaluation identity for `prgOfHSG H`: `f(prgOfHSG H (r, s, u, v))` agrees with
evaluating `restrictLine (H s) (shearAut (H r) f)` at `(u, v)`. -/
private lemma map_eval_prgOfHSG_eq {Fq T : Type*} [Field Fq] [Fintype Fq] [Fintype T] [Nonempty T]
    {n : ℕ} (H : T → (Fin n → Fq)) (f : MvPolynomial (Fin (n + 1)) Fq) :
    ((Cslib.Probability.PMF.uniformOfFintype (T × T × Fq × Fq)).map (prgOfHSG H)).map
        (fun x ↦ MvPolynomial.eval x f) =
      (Cslib.Probability.PMF.uniformOfFintype ((T × T) × (Fin 2 → Fq))).map
        (fun p ↦ MvPolynomial.eval p.2 (restrictLine (H p.1.2) (shearAut (H p.1.1) f))) := by
  rw [PMF.map_comp]
  let e : (T × T × Fq × Fq) ≃ ((T × T) × (Fin 2 → Fq)) :=
    { toFun := fun ⟨r, s, u, v⟩ ↦ ⟨(r, s), ![u, v]⟩
      invFun := fun ⟨(r, s), uv⟩ ↦ ⟨r, s, uv 0, uv 1⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨(_, _), uv⟩ ↦ by
        simp only [Prod.mk.injEq, true_and]
        ext i; fin_cases i <;> rfl }
  have hfn : ((fun x ↦ MvPolynomial.eval x f) ∘ prgOfHSG H) =
      fun x ↦ MvPolynomial.eval (e x).2 (restrictLine (H (e x).1.2) (shearAut (H (e x).1.1) f))
        := by
    funext ⟨r, s, u, v⟩
    exact eval_prgOfHSG H f r s u v
  rw [hfn]
  exact map_uniformOfFintype_comp_equiv e
    (fun p ↦ MvPolynomial.eval p.2 (restrictLine (H p.1.2) (shearAut (H p.1.1) f)))

/-! ### 2. Indecomposability-Preserving Reduction Lemmas (`lem:reduction` & prime-degree) -/

/-- Lemma 5.2 (`lem:reduction`, `main.tex:593-634`): if $f \in \mathbb{F}_q[\mathbf{x}, y]$ is
indecomposable of total degree at most $d$ over a finite field $\mathbb{F}_q$ with
$\mathrm{char}(\mathbb{F}_q) \ge d(d-1)+1$, and $H : T \to \mathbb{F}_q^n$ is an HSG of degree
$2d - 1$ with density $1 - \delta$, then for uniform $(r, s) \in T \times T$, the plane
restriction $F = (s_{H(r)}(f))_{H(s)} \in \mathbb{F}_q[x, y]$ is indecomposable over
$\mathbb{F}_q$ with probability at least $1 - 2^{d-1} \delta$. -/
theorem lem_reduction {Fq T : Type*} [Field Fq] [Finite Fq] [Fintype T] [Nonempty T]
    {n d : ℕ} {δ : ℝ} {H : T → (Fin n → Fq)}
    (hchar : d * (d - 1) + 1 ≤ ringChar Fq)
    (hH : IsPolyHSG n (2 * d - 1) δ H)
    {f : MvPolynomial (Fin (n + 1)) Fq} (hf : IsIndecomposable f) (hdeg : f.totalDegree ≤ d) :
    1 - (2 : ℝ) ^ (d - 1) * δ ≤
      (Set.ncard {p : T × T |
        IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} : ℝ) /
        (Fintype.card (T × T) : ℝ) := by
  classical
  set d' := f.totalDegree
  have hd'1 : 1 ≤ d' := hf.1
  have hd1 : 1 ≤ d := hd'1.trans hdeg
  have hδ0 : 0 ≤ δ := isPolyHSG_nonneg hH
  have hchar_d' : d' < ringChar Fq := lt_ringChar_of_le_of_mul_sub_one_lt hd'1 hdeg hchar
  obtain ⟨B, hB_ne, hB_deg, hB⟩ := cor_goods hd'1 rfl (Or.inr hchar_d')
  let L := AlgebraicClosure (RatFunc Fq)
  let ιL : Fq →+* L := toRatFuncAlgClosure Fq
  have hιL_eq : algebraMap Fq L = ιL := by
    apply RingHom.ext; intro r; exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L r
  have hH_L : IsPolyHSG n (2 * d - 1) δ (fun s j ↦ ιL (H s j)) := by
    simpa only [hιL_eq] using fact_extension (K := L) hH
  have hcharL : ringChar L = 0 ∨ d' * (d' - 1) < ringChar L := by
    have heq : ringChar L = ringChar Fq :=
      ringChar.eq_iff.mpr (charP_of_injective_ringHom ιL.injective (ringChar Fq))
    right; rw [heq]
    have hmul : d' * (d' - 1) ≤ d * (d - 1) := Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)
    omega
  -- Bad pairs `(r, s) ∈ T × T` where `restrictLine (H s) (shearAut (H r) f)` is not indecomposable.
  let badPairs : Finset (T × T) :=
    Finset.univ.filter fun p ↦ ¬ IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))
  let badR : Finset T := Finset.univ.filter fun r ↦ MvPolynomial.eval (H r) B = 0
  have hbadR_le : (badR.card : ℝ) ≤ δ * (Fintype.card T : ℝ) := by
    have h1 := hH.card_filter_div_le hB_ne (hB_deg.trans (by omega))
    have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hT_pos).mp h1
  -- For each good `r ∉ badR`, at most `(2^(d - 1) - 1) * δ * |T|` values of `s` are bad.
  have hgoodR_badS : ∀ r : T, r ∉ badR →
      ((Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        ((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ) := by
    intro r hr_good
    have hBr_ne : MvPolynomial.eval (H r) B ≠ 0 := by simpa [badR] using hr_good
    obtain ⟨c, g, hc_ne, hg_deg, hg_H, hg_eq⟩ := hB (H r) hBr_ne
    let ιR : RatFunc Fq →+* L := algebraMap (RatFunc Fq) L
    let gL : MvPolynomial (Fin (n + 1)) L := MvPolynomial.map ιR g
    have hgL_deg : gL.totalDegree = d' := by
      have hsupp : gL.support = g.support := by
        ext m; simp [gL, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      unfold MvPolynomial.totalDegree; rw [hsupp]; exact hg_deg
    have hgL_H : SatisfiesHypH gL := hg_H.map ιR
    have hsub_eq : subTransc (shearAut (H r) f) = MvPolynomial.C (ιL c) * gL := by
      have h1 := congr_arg (MvPolynomial.map ιR) hg_eq
      simp only [map_sub, map_mul, MvPolynomial.map_map, MvPolynomial.map_C] at h1
      exact h1
    have hsub_irr : Irreducible (subTransc (shearAut (H r) f)) :=
      irreducible_subTransc_of_isIndecomposable ((isIndecomposable_shearAut_iff (H r) f).mpr hf)
    have hgL_irr : Irreducible gL := by
      rw [hsub_eq] at hsub_irr
      have hu : IsUnit (MvPolynomial.C (ιL c) : MvPolynomial (Fin (n + 1)) L) :=
        (isUnit_iff_ne_zero.mpr (map_ne_zero_iff ιL ιL.injective |>.mpr hc_ne)).map MvPolynomial.C
      rw [mul_comm] at hsub_irr
      exact (associated_mul_unit_right gL _ hu).symm.irreducible hsub_irr
    obtain ⟨Q, hQ, hQ_cov⟩ := lem_Bertinian hcharL hgL_irr hgL_deg hgL_H
    -- Every bad `s` must vanish on some `Q i`.
    have hsub_bad : (Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))) ⊆
        Finset.univ.biUnion fun i : Fin (2 ^ (d' - 1) - 1) ↦
          Finset.univ.filter fun s : T ↦ MvPolynomial.eval (fun j ↦ ιL (H s j)) (Q i) = 0 := by
      intro s hs
      have hnot_ind : ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f)) :=
        (Finset.mem_filter.mp hs).2
      rw [Finset.mem_biUnion]
      by_contra hnone
      push Not at hnone
      have hnot_bad : ¬ IsBertinianBad gL (fun j ↦ ιL (H s j)) := by
        intro hbad
        obtain ⟨i, hi⟩ := hQ_cov (fun j ↦ ιL (H s j)) hbad
        exact hnone i (Finset.mem_univ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi⟩)
      have hrl_gL_irr : Irreducible (restrictLine (fun j ↦ ιL (H s j)) gL) := by
        rwa [isBertinianBad_iff, not_not, isBertinianGood_iff_of_irreducible hgL_irr] at hnot_bad
      have hrl_sub : subTransc (restrictLine (H s) (shearAut (H r) f)) =
          MvPolynomial.C (ιL c) * restrictLine (fun j ↦ ιL (H s j)) gL := by
        rw [← restrictLine_subTransc, hsub_eq, map_mul]
        congr 1
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hrl_sub_irr : Irreducible (subTransc (restrictLine (H s) (shearAut (H r) f))) := by
        rw [hrl_sub]
        have hu : IsUnit (MvPolynomial.C (ιL c) : MvPolynomial (Fin 2) L) :=
          (isUnit_iff_ne_zero.mpr (map_ne_zero_iff ιL ιL.injective |>.mpr hc_ne)).map MvPolynomial.C
        rw [mul_comm]
        exact (associated_mul_unit_right _ _ hu).irreducible hrl_gL_irr
      have hrl_deg1 : 1 ≤ (restrictLine (H s) (shearAut (H r) f)).totalDegree := by
        have hH_rl := (satisfiesHypH_restrictLine hgL_H (fun j ↦ ιL (H s j))).2
        have hsub_deg : (subTransc (restrictLine (H s) (shearAut (H r) f))).totalDegree = d' := by
          have hsupp : (subTransc (restrictLine (H s) (shearAut (H r) f))).support =
              (restrictLine (fun j ↦ ιL (H s j)) gL).support := by
            ext m
            simp [hrl_sub, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
              (map_ne_zero_iff ιL ιL.injective).mpr hc_ne]
          unfold MvPolynomial.totalDegree; rw [hsupp]
          exact hH_rl.trans hgL_deg
        by_contra h0
        have hd0 : (restrictLine (H s) (shearAut (H r) f)).totalDegree = 0 := by omega
        have hmap0 : (MvPolynomial.map ιL (restrictLine (H s) (shearAut (H r) f))).totalDegree =
            0 := by
          have hsupp : (MvPolynomial.map ιL (restrictLine (H s) (shearAut (H r) f))).support =
              (restrictLine (H s) (shearAut (H r) f)).support := by
            ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
          unfold MvPolynomial.totalDegree; rw [hsupp]; exact hd0
        have hle0 : (subTransc (restrictLine (H s) (shearAut (H r) f))).totalDegree ≤ 0 := by
          rw [subTransc_eq_map_sub_C]
          exact (MvPolynomial.totalDegree_sub_C_le _ _).trans hmap0.le
        omega
      exact hnot_ind (isIndecomposable_of_map_algClosure
        ((lem_indec2irred hrl_deg1).mpr hrl_sub_irr))
    have hcard_le : ((Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        ∑ i : Fin (2 ^ (d' - 1) - 1),
          ((Finset.univ.filter fun s : T ↦
            MvPolynomial.eval (fun j ↦ ιL (H s j)) (Q i) = 0).card : ℝ) := by
      have hnat := (Finset.card_le_card hsub_bad).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : ∀ i : Fin (2 ^ (d' - 1) - 1),
        ((Finset.univ.filter fun s : T ↦
          MvPolynomial.eval (fun j ↦ ιL (H s j)) (Q i) = 0).card : ℝ) ≤
          δ * (Fintype.card T : ℝ) := fun i ↦
      (div_le_iff₀ hT_pos).mp (hH_L.card_filter_div_le (hQ i).1 ((hQ i).2.trans (by omega)))
    calc ((Finset.univ.filter fun s : T ↦
            ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ)
        ≤ ∑ _i : Fin (2 ^ (d' - 1) - 1), (δ * (Fintype.card T : ℝ)) :=
          hcard_le.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = ((2 ^ (d' - 1) - 1 : ℕ) : ℝ) * (δ * (Fintype.card T : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((2 ^ (d - 1) - 1 : ℕ) : ℝ) * (δ * (Fintype.card T : ℝ)) := by
          have hpow : 2 ^ (d' - 1) - 1 ≤ 2 ^ (d - 1) - 1 :=
            Nat.sub_le_sub_right
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hdeg 1)) 1
          have hpowR : ((2 ^ (d' - 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (d - 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hpow
          have hnn : 0 ≤ δ * (Fintype.card T : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right hpowR hnn
      _ = ((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ) := by ring
  -- Sum bad pairs fiberwise over `r : T`.
  have hbadPairs_le : (badPairs.card : ℝ) ≤
      (2 : ℝ) ^ (d - 1) * δ * (Fintype.card (T × T) : ℝ) := by
    have hfib : badPairs.card = ∑ r : T,
        (Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := badPairs)
        (t := (Finset.univ : Finset T)) (fun _ _ ↦ Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr ▸ (Finset.mem_filter.mp hp1).2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro s hs
        exact ⟨(r, s), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩, rfl⟩
    rw [hfib, Nat.cast_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : T ↦ r ∈ badR)]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : T ↦ r ∈ badR),
        ((Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        (badR.card : ℝ) * (Fintype.card T : ℝ) := by
      calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : T ↦ r ∈ badR), (Fintype.card T : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ by exact_mod_cast Finset.card_le_univ _
        _ = (badR.card : ℝ) * (Fintype.card T : ℝ) := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : T ↦ r ∉ badR),
        ((Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        (Fintype.card T : ℝ) * (((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ)) := by
      calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : T ↦ r ∉ badR),
            (((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ)) :=
            Finset.sum_le_sum fun r hr ↦ hgoodR_badS r (Finset.mem_filter.mp hr).2
        _ ≤ (Fintype.card T : ℝ) * (((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcle : ((Finset.univ.filter fun r : T ↦ r ∉ badR).card : ℝ) ≤
                (Fintype.card T : ℝ) := by exact_mod_cast Finset.card_le_univ _
            have hnn : 0 ≤ ((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right hcle hnn
    have hpow_cast : (1 : ℝ) + ((2 ^ (d - 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (d - 1) := by
      have hge1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hcard_TT : (Fintype.card (T × T) : ℝ) = (Fintype.card T : ℝ) * (Fintype.card T : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    have hT_nn : (0 : ℝ) ≤ (Fintype.card T : ℝ) := Nat.cast_nonneg _
    have h1' : (badR.card : ℝ) * (Fintype.card T : ℝ) ≤
        δ * (Fintype.card T : ℝ) * (Fintype.card T : ℝ) :=
      mul_le_mul_of_nonneg_right hbadR_le hT_nn
    rw [hcard_TT]
    calc _ ≤ δ * (Fintype.card T : ℝ) * (Fintype.card T : ℝ) +
          (Fintype.card T : ℝ) * (((2 ^ (d - 1) - 1 : ℕ) : ℝ) * δ * (Fintype.card T : ℝ)) :=
            add_le_add (h1.trans h1') h2
      _ = ((1 : ℝ) + ((2 ^ (d - 1) - 1 : ℕ) : ℝ)) * δ *
            ((Fintype.card T : ℝ) * (Fintype.card T : ℝ)) := by ring
      _ = (2 : ℝ) ^ (d - 1) * δ * ((Fintype.card T : ℝ) * (Fintype.card T : ℝ)) := by
            rw [hpow_cast]
  -- Convert bad-pair upper bound into good-pair lower bound!
  have htot : (Finset.univ.filter fun p : T × T ↦
      IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card + badPairs.card =
      Fintype.card (T × T) := by
    simpa [badPairs] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (T × T)))
      (p := fun p ↦ IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f)))
  have hTT_pos : (0 : ℝ) < (Fintype.card (T × T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htotR : ((Finset.univ.filter fun p : T × T ↦
      IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card : ℝ) +
      (badPairs.card : ℝ) = (Fintype.card (T × T) : ℝ) := by exact_mod_cast htot
  have hncard_eq :
      Set.ncard {p : T × T | IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} =
        (Finset.univ.filter fun p : T × T ↦
          IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
  rw [hncard_eq, le_div_iff₀ hTT_pos]
  nlinarith

/-- Prime-degree sharpening of Lemma 5.2 (`main.tex:682-694`): when $f \in \mathbb{F}_q[\mathbf{x},
y]$ is indecomposable of prime total degree $d' \le d$, the failure probability improves from
$2^{d-1} \delta$ to $2 \delta$. -/
theorem lem_reduction_prime_degree {Fq T : Type*} [Field Fq] [Finite Fq] [Fintype T] [Nonempty T]
    {n d : ℕ} {δ : ℝ} {H : T → (Fin n → Fq)}
    (hchar : d * (d - 1) + 1 ≤ ringChar Fq)
    (hH : IsPolyHSG n (2 * d - 1) δ H)
    {f : MvPolynomial (Fin (n + 1)) Fq} (hf : IsIndecomposable f)
    (hprime : f.totalDegree.Prime) (hdeg : f.totalDegree ≤ d) :
    1 - 2 * δ ≤
      (Set.ncard {p : T × T |
        IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} : ℝ) /
        (Fintype.card (T × T) : ℝ) := by
  classical
  set d' := f.totalDegree
  have hd'1 : 1 ≤ d' := hprime.one_le
  have hδ0 : 0 ≤ δ := isPolyHSG_nonneg hH
  have hchar_d' : d' < ringChar Fq := lt_ringChar_of_le_of_mul_sub_one_lt hd'1 hdeg hchar
  have hf_ne : f ≠ 0 := hf.ne_zero
  obtain ⟨B, hB_ne, hB_deg, hB⟩ := lem_hypH_1 hf_ne rfl
  let L := AlgebraicClosure (RatFunc Fq)
  let ιL : Fq →+* L := toRatFuncAlgClosure Fq
  have hιL_eq : algebraMap Fq L = ιL := by
    apply RingHom.ext; intro r; exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L r
  have hH_L : IsPolyHSG n (2 * d - 1) δ (fun s j ↦ ιL (H s j)) := by
    simpa only [hιL_eq] using fact_extension (K := L) hH
  have hchar_prime : ringChar Fq = 0 ∨ d' * (d' - 1) < ringChar Fq := by
    right
    have hmul : d' * (d' - 1) ≤ d * (d - 1) := Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)
    omega
  let badPairs : Finset (T × T) :=
    Finset.univ.filter fun p ↦ ¬ IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))
  let badR : Finset T := Finset.univ.filter fun r ↦ MvPolynomial.eval (H r) B = 0
  have hbadR_le : (badR.card : ℝ) ≤ δ * (Fintype.card T : ℝ) := by
    have h1 := hH.card_filter_div_le hB_ne (hB_deg.trans (by omega))
    have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hT_pos).mp h1
  have hgoodR_badS : ∀ r : T, r ∉ badR →
      ((Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        δ * (Fintype.card T : ℝ) := by
    intro r hr_good
    have hBr_ne : MvPolynomial.eval (H r) B ≠ 0 := by simpa [badR] using hr_good
    obtain ⟨hdegy, hcoeff⟩ := hB (H r) hBr_ne
    set c : Fq := MvPolynomial.eval (H r) B
    let fstar : MvPolynomial (Fin (n + 1)) Fq := MvPolynomial.C c⁻¹ * shearAut (H r) f
    have hfstar_deg : fstar.totalDegree = d' := by
      have hsupp : fstar.support = (shearAut (H r) f).support := by
        ext m; simp [fstar, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
          inv_ne_zero hBr_ne]
      have heq_deg : fstar.totalDegree = (shearAut (H r) f).totalDegree := by
        unfold MvPolynomial.totalDegree; rw [hsupp]
      exact heq_deg.trans (totalDegree_shearAut (H r) f)
    have hfstar_ind : IsIndecomposable fstar := by
      refine ⟨by omega, ?_⟩
      rintro ⟨h', g', hg', heq⟩
      apply ((isIndecomposable_shearAut_iff (H r) f).mpr hf).2
      refine ⟨h', Polynomial.C c * g', by rwa [Polynomial.natDegree_C_mul hBr_ne], ?_⟩
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← heq]
      dsimp [fstar]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hBr_ne, map_one, one_mul]
    have hfin_fstar : finLastEquiv Fq n fstar =
        Polynomial.C (MvPolynomial.C c⁻¹) * finLastEquiv Fq n (shearAut (H r) f) := by
      dsimp [fstar]; rw [map_mul]; congr 1
      have hcomm := AlgEquiv.commutes (finLastEquiv Fq n) c⁻¹
      rw [IsScalarTower.algebraMap_apply Fq (MvPolynomial (Fin n) Fq)
        (Polynomial (MvPolynomial (Fin n) Fq))] at hcomm
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
    have hfstar_degy : MvPolynomial.degreeOf (Fin.last n) fstar = d' := by
      rw [← natDegree_finLastEquiv, hfin_fstar]
      refine le_antisymm
        ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_finLastEquiv, hdegy]))
        (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hBr_ne, map_one]
      exact one_ne_zero
    have hfstar_mon : (finLastEquiv Fq n fstar).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_finLastEquiv, hfstar_degy,
        hfin_fstar, Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hBr_ne, map_one]
    -- Apply `lem_hypH_2` with `c = -1` to get `SatisfiesHypH (subTransc fstar)`!
    obtain ⟨_, hH_rat⟩ :=
      lem_hypH_2 hd'1 hfstar_deg hfstar_mon hfstar_degy (Or.inr hchar_d')
        (neg_ne_zero.mpr one_ne_zero)
    have hsub_H : SatisfiesHypH (subTransc fstar) := by
      have hmap_eq : MvPolynomial.map (algebraMap (RatFunc Fq) L)
          (MvPolynomial.map (algebraMap Fq (RatFunc Fq)) fstar +
            MvPolynomial.C (algebraMap Fq (RatFunc Fq) (-1) * RatFunc.X)) = subTransc fstar := by
        have hcoeff_neg : (algebraMap (RatFunc Fq) L)
            (algebraMap Fq (RatFunc Fq) (-1) * RatFunc.X) =
            -(algebraMap (RatFunc Fq) L RatFunc.X) := by
          rw [map_mul, map_neg, map_one, map_neg, map_one, neg_one_mul]
        rw [map_add, MvPolynomial.map_map, MvPolynomial.map_C, hcoeff_neg, map_neg,
          ← sub_eq_add_neg]
        rfl
      rw [← hmap_eq]
      exact hH_rat.map (algebraMap (RatFunc Fq) L)
    have hsub_irr : Irreducible (subTransc fstar) :=
      irreducible_subTransc_of_isIndecomposable hfstar_ind
    obtain ⟨Q, hQ_ne, hQ_deg, hQ_cov⟩ := lem_Bertinian_prime_degree
      (hfstar_deg.symm ▸ hprime) (hfstar_deg.symm ▸ hchar_prime) hsub_irr hsub_H
    have hsub_bad : (Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))) ⊆
        Finset.univ.filter fun s : T ↦ MvPolynomial.eval (fun j ↦ ιL (H s j)) Q = 0 := by
      intro s hs
      have hnot_ind : ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f)) :=
        (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hQs_ne
      have hcomp : (fun j : Fin n ↦ algClosureToRatFuncAlgClosure Fq
          (algebraMap Fq (AlgebraicClosure Fq) (H s j))) = fun j ↦ ιL (H s j) := by
        funext j
        exact congr_fun (congr_arg DFunLike.coe (algClosureToRatFuncAlgClosure_comp_algebraMap Fq))
          (H s j)
      have hnot_bad : ¬ IsBertinianBad (subTransc fstar) (fun j ↦ ιL (H s j)) := by
        intro hbad
        have h0 := hQ_cov (fun j ↦ algebraMap Fq (AlgebraicClosure Fq) (H s j)) (hcomp.symm ▸ hbad)
        rw [hcomp] at h0
        exact hQs_ne h0
      have hrl_irr : Irreducible (subTransc (restrictLine (H s) fstar)) := by
        rw [← restrictLine_subTransc]
        rwa [isBertinianBad_iff, not_not, isBertinianGood_iff_of_irreducible hsub_irr] at hnot_bad
      have hrl_deg1 : 1 ≤ (restrictLine (H s) fstar).totalDegree := by
        have hH_rl := (satisfiesHypH_restrictLine hsub_H (fun j ↦ ιL (H s j))).2
        rw [restrictLine_subTransc] at hH_rl
        have hsub_deg : (subTransc fstar).totalDegree = d' := by
          have hmap_deg : (MvPolynomial.map ιL fstar).totalDegree = d' := by
            have hsupp : (MvPolynomial.map ιL fstar).support = fstar.support := by
              ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
            unfold MvPolynomial.totalDegree; rw [hsupp]; exact hfstar_deg
          rw [subTransc_eq_map_sub_C, sub_eq_add_neg,
            MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
          · exact hmap_deg
          · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, hmap_deg]; exact hd'1
        by_contra h0
        have hd0 : (restrictLine (H s) fstar).totalDegree = 0 := by omega
        have hmap0 : (MvPolynomial.map ιL (restrictLine (H s) fstar)).totalDegree = 0 := by
          have hsupp : (MvPolynomial.map ιL (restrictLine (H s) fstar)).support =
              (restrictLine (H s) fstar).support := by
            ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
          unfold MvPolynomial.totalDegree; rw [hsupp]; exact hd0
        have hle0 : (subTransc (restrictLine (H s) fstar)).totalDegree ≤ 0 := by
          rw [subTransc_eq_map_sub_C]
          exact (MvPolynomial.totalDegree_sub_C_le _ _).trans hmap0.le
        omega
      have hrl_fstar_ind : IsIndecomposable (restrictLine (H s) fstar) :=
        isIndecomposable_of_map_algClosure ((lem_indec2irred hrl_deg1).mpr hrl_irr)
      have hFb_eq : restrictLine (H s) (shearAut (H r) f) =
          MvPolynomial.C c * restrictLine (H s) fstar := by
        dsimp [fstar]
        rw [map_mul, show restrictLine (H s) (MvPolynomial.C c⁻¹) = MvPolynomial.C c⁻¹ from by
              rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq],
          ← mul_assoc, ← map_mul, mul_inv_cancel₀ hBr_ne, map_one, one_mul]
      apply hnot_ind
      refine ⟨?_, ?_⟩
      · have hsupp : (restrictLine (H s) (shearAut (H r) f)).support =
            (restrictLine (H s) fstar).support := by
          ext m; simp [hFb_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hBr_ne]
        unfold MvPolynomial.totalDegree; rw [hsupp]; exact hrl_fstar_ind.1
      · rintro ⟨h', g', hg', heq⟩
        apply hrl_fstar_ind.2
        refine ⟨h', Polynomial.C c⁻¹ * g',
          by rwa [Polynomial.natDegree_C_mul (inv_ne_zero hBr_ne)], ?_⟩
        rw [show Polynomial.aeval h' (Polynomial.C c⁻¹ * g') =
              MvPolynomial.C c⁻¹ * restrictLine (H s) (shearAut (H r) f) from by
            rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← heq],
          hFb_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hBr_ne, map_one, one_mul]
    have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le : ((Finset.univ.filter fun s : T ↦
        ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        ((Finset.univ.filter fun s : T ↦
          MvPolynomial.eval (fun j ↦ ιL (H s j)) Q = 0).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_bad
    exact hcard_le.trans ((div_le_iff₀ hT_pos).mp
      (hH_L.card_filter_div_le hQ_ne (hQ_deg.trans (by omega))))
  -- Sum bad pairs fiberwise over `r : T`.
  have hbadPairs_le : (badPairs.card : ℝ) ≤ 2 * δ * (Fintype.card (T × T) : ℝ) := by
    have hfib : badPairs.card = ∑ r : T,
        (Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := badPairs)
        (t := (Finset.univ : Finset T)) (fun _ _ ↦ Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr ▸ (Finset.mem_filter.mp hp1).2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro s hs
        exact ⟨(r, s), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩, rfl⟩
    rw [hfib, Nat.cast_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : T ↦ r ∈ badR)]
    have h1 : ∑ r ∈ Finset.univ.filter (fun r : T ↦ r ∈ badR),
        ((Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        (badR.card : ℝ) * (Fintype.card T : ℝ) := by
      calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : T ↦ r ∈ badR), (Fintype.card T : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by exact_mod_cast Finset.card_le_univ _
        _ = (badR.card : ℝ) * (Fintype.card T : ℝ) := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : T ↦ r ∉ badR),
        ((Finset.univ.filter fun s : T ↦
          ¬ IsIndecomposable (restrictLine (H s) (shearAut (H r) f))).card : ℝ) ≤
        (Fintype.card T : ℝ) * (δ * (Fintype.card T : ℝ)) := by
      calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : T ↦ r ∉ badR), (δ * (Fintype.card T : ℝ)) :=
            Finset.sum_le_sum fun r hr ↦ hgoodR_badS r (Finset.mem_filter.mp hr).2
        _ ≤ (Fintype.card T : ℝ) * (δ * (Fintype.card T : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcle : ((Finset.univ.filter fun r : T ↦ r ∉ badR).card : ℝ) ≤
                (Fintype.card T : ℝ) := by exact_mod_cast Finset.card_le_univ _
            exact mul_le_mul_of_nonneg_right hcle (by positivity)
    have hcard_TT : (Fintype.card (T × T) : ℝ) = (Fintype.card T : ℝ) * (Fintype.card T : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    have h1' : (badR.card : ℝ) * (Fintype.card T : ℝ) ≤
        δ * (Fintype.card T : ℝ) * (Fintype.card T : ℝ) :=
      mul_le_mul_of_nonneg_right hbadR_le (Nat.cast_nonneg _)
    rw [hcard_TT]
    nlinarith
  have htot : (Finset.univ.filter fun p : T × T ↦
      IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card + badPairs.card =
      Fintype.card (T × T) := by
    simpa [badPairs] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (T × T)))
      (p := fun p ↦ IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f)))
  have hTT_pos : (0 : ℝ) < (Fintype.card (T × T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htotR : ((Finset.univ.filter fun p : T × T ↦
      IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card : ℝ) +
      (badPairs.card : ℝ) = (Fintype.card (T × T) : ℝ) := by exact_mod_cast htot
  have hncard_eq :
      Set.ncard {p : T × T | IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} =
        (Finset.univ.filter fun p : T × T ↦
          IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
  rw [hncard_eq, le_div_iff₀ hTT_pos]
  nlinarith

/-! ### 3. Common Distance Bound from Indecomposability Preservation + Equidistribution -/

/-- Given an indecomposable polynomial `f ∈ Fq[x, y]` of degree `≤ d` and an HSG `H : T → Fq^n`
whose plane restrictions remain indecomposable with probability `≥ 1 - η`, the PRG `prgOfHSG H`
fools `f` within error `η + 200 * d^2 / √q`. -/
private lemma dist_prgOfHSG_le_of_indec_prob {Fq T : Type*} [Field Fq] [Fintype Fq] [Fintype T]
    [Nonempty T] {n d : ℕ} {η : ℝ} {H : T → (Fin n → Fq)}
    {f : MvPolynomial (Fin (n + 1)) Fq} (hf : IsIndecomposable f) (hdeg : f.totalDegree ≤ d)
    (hprob : 1 - η ≤
      (Set.ncard {p : T × T |
        IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} : ℝ) /
        (Fintype.card (T × T) : ℝ)) :
    dist (((Cslib.Probability.PMF.uniformOfFintype (T × T × Fq × Fq)).map (prgOfHSG H)).map
        (fun x ↦ MvPolynomial.eval x f))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1) → Fq)).map
        (fun x ↦ MvPolynomial.eval x f)) ≤
      η + 200 * (d : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) := by
  classical
  set q := Fintype.card Fq
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hTT_pos : (0 : ℝ) < (Fintype.card (T × T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_unif : dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1) → Fq)).map
        (fun x ↦ MvPolynomial.eval x f))
      (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    refine (lem_equidistributed_explicit f hf).trans ?_
    have hd_le : (f.totalDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
    gcongr
  have hprg_unif : dist (((Cslib.Probability.PMF.uniformOfFintype (T × T × Fq × Fq)).map
        (prgOfHSG H)).map (fun x ↦ MvPolynomial.eval x f))
      (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      η + 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    rw [map_eval_prgOfHSG_eq H f]
    refine (dist_prod_map_le
      (fun (p : T × T) (uv : Fin 2 → Fq) ↦
        MvPolynomial.eval uv (restrictLine (H p.2) (shearAut (H p.1) f)))
      (Cslib.Probability.PMF.uniformOfFintype Fq)).trans ?_
    let goodP : Finset (T × T) := Finset.univ.filter fun p ↦
      IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))
    let badP : Finset (T × T) := Finset.univ.filter fun p ↦ p ∉ goodP
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : T × T ↦ p ∈ goodP)]
    have hgood_sum : ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ p ∈ goodP),
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
          (fun uv ↦ MvPolynomial.eval uv (restrictLine (H p.2) (shearAut (H p.1) f))))
          (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
        (Fintype.card (T × T) : ℝ) * (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : T × T ↦ p ∈ goodP),
            (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hind_p : IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f)) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
            have hdeg_p : (restrictLine (H p.2) (shearAut (H p.1) f)).totalDegree ≤ d :=
              (totalDegree_restrictLine_le _ _).trans ((totalDegree_shearAut _ _).le.trans hdeg)
            refine (lem_equidistributed_explicit _ hind_p).trans ?_
            have hle : ((restrictLine (H p.2) (shearAut (H p.1) f)).totalDegree : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast hdeg_p
            gcongr
        _ ≤ (Fintype.card (T × T) : ℝ) * (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcle : ((Finset.univ.filter fun p : T × T ↦ p ∈ goodP).card : ℝ) ≤
                (Fintype.card (T × T) : ℝ) := by exact_mod_cast Finset.card_le_univ _
            have hnn : 0 ≤ 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right hcle hnn
    have hbad_sum : ∑ p ∈ Finset.univ.filter (fun p : T × T ↦ p ∉ goodP),
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
          (fun uv ↦ MvPolynomial.eval uv (restrictLine (H p.2) (shearAut (H p.1) f))))
          (Cslib.Probability.PMF.uniformOfFintype Fq) ≤ (badP.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ badP, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ dist_pmf_le_one _ _
        _ = (badP.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbad_le : (badP.card : ℝ) ≤ η * (Fintype.card (T × T) : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (T × T)))
        (p := fun p ↦ p ∈ goodP)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at htot
      have htotR : (goodP.card : ℝ) + (badP.card : ℝ) = (Fintype.card (T × T) : ℝ) := by
        exact_mod_cast htot
      have hncard_eq :
          Set.ncard {p : T × T | IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) f))} =
            goodP.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [goodP]
      have hgood_ge : (1 - η) * (Fintype.card (T × T) : ℝ) ≤ (goodP.card : ℝ) :=
        (le_div_iff₀ hTT_pos).mp (hncard_eq ▸ hprob)
      nlinarith
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hgood_sum hbad_sum)
      (show 0 ≤ 1 / (Fintype.card (T × T) : ℝ) by positivity)
    have hsimp : (1 / (Fintype.card (T × T) : ℝ)) *
        ((Fintype.card (T × T) : ℝ) * (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) +
          η * (Fintype.card (T × T) : ℝ)) =
        η + 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
      field_simp [hTT_pos.ne']; ring
    have hstep2 : (1 / (Fintype.card (T × T) : ℝ)) *
        ((Fintype.card (T × T) : ℝ) * (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) + (badP.card : ℝ)) ≤
        (1 / (Fintype.card (T × T) : ℝ)) *
        ((Fintype.card (T × T) : ℝ) * (100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) +
          η * (Fintype.card (T × T) : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbad_le) (by positivity)
    linarith
  have htri := dist_triangle
    (((Cslib.Probability.PMF.uniformOfFintype (T × T × Fq × Fq)).map (prgOfHSG H)).map
      (fun x ↦ MvPolynomial.eval x f))
    (Cslib.Probability.PMF.uniformOfFintype Fq)
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1) → Fq)).map
      (fun x ↦ MvPolynomial.eval x f))
  rw [dist_comm (Cslib.Probability.PMF.uniformOfFintype Fq)] at htri
  have h200 : 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) + 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) =
      200 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by ring
  linarith

/-- Any generator `G` fools constant polynomials (`totalDegree = 0`) with error `0`. -/
private lemma dist_eval_const_eq_zero {Fq S : Type*} [Field Fq] [Fintype Fq] [Fintype S]
    [Nonempty S] {n : ℕ} (G : S → (Fin n → Fq)) {f : MvPolynomial (Fin n) Fq}
    (hf0 : f.totalDegree = 0) :
    dist (((Cslib.Probability.PMF.uniformOfFintype S).map G).map (fun x ↦ MvPolynomial.eval x f))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fq)).map
        (fun x ↦ MvPolynomial.eval x f)) = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hf0
  have heq : (((Cslib.Probability.PMF.uniformOfFintype S).map G).map
      (fun x ↦ MvPolynomial.eval x f)) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fq)).map
        (fun x ↦ MvPolynomial.eval x f)) := by
    rw [hf0]; simp only [MvPolynomial.eval_C]
    ext y; rw [PMF.map_apply, PMF.map_apply]
    by_cases hy : y = f.coeff 0
    · simp only [hy, ↓reduceIte, PMF.tsum_coe]
    · simp only [hy, ↓reduceIte, tsum_zero]
  rw [heq, dist_self]

/-- Seed-length bound for `prgOfHSG H` when `H : Fin M → (Fin n → Fq)` comes from
`thm_optimalHSG_explicit_consts` with degree `2 * d - 1` and `δ = 16 * (2 * d - 1) / q`. -/
private lemma seedLength_prgOfHSG_le {Fq : Type*} [Field Fq] [Fintype Fq] {n d M : ℕ} [NeZero M]
    (hd : 1 ≤ d)
    (hM : seedLength (Fin M) ≤
      6 * (((2 * d - 1 : ℕ) : ℝ) * Real.logb 2 (max (n : ℝ) 2) +
        Real.logb 2 (1 / (16 * ((2 * d - 1 : ℕ) : ℝ) / (Fintype.card Fq : ℝ))) + 1)) :
    seedLength (Fin M × Fin M × Fq × Fq) ≤
      24 * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) + Real.logb 2 (Fintype.card Fq : ℝ) + 1) := by
  set q := Fintype.card Fq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2d_ge1 : (1 : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d - 1 by omega)
  have h2d_le : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
    have : 2 * d - 1 ≤ 2 * d := Nat.sub_le _ _
    exact_mod_cast this
  have hlog_n_nn : 0 ≤ Real.logb 2 (max (n : ℝ) 2) :=
    Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
  have hlog_q_nn : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hinv_le : 1 / (16 * ((2 * d - 1 : ℕ) : ℝ) / (q : ℝ)) ≤ (q : ℝ) := by
    rw [one_div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hlog_δ : Real.logb 2 (1 / (16 * ((2 * d - 1 : ℕ) : ℝ) / (q : ℝ))) ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_le
  rw [seedLength_prgOfHSG, show seedLength Fq = Real.logb 2 (q : ℝ) from rfl]
  nlinarith

/-! ### 4. Main Theorems (`thm:main2`, `thm:main`, `thm:prime-degree`, `thm:prime-degree-intro`) -/

/-- Theorem 5.3 (`thm:main2`, `main.tex:638-666`): there exist absolute constants $C, C' > 0$
such that for all $n \ge 0$, $d \ge 1$, $\varepsilon > 0$, and every finite field $\mathbb{F}_q$
with $\mathrm{char}(\mathbb{F}_q) \ge d(d-1)+1$ and $q \ge C (d 2^d / \varepsilon + d^4 /
\varepsilon^2)$, there exists an HSG $H : \mathrm{Fin}\, M \to \mathbb{F}_q^n$ such that
`prgOfHSG H` (Construction 5.1) is an $\varepsilon$-PRG for $(n + 1)$-variate polynomials of
degree at most $d$ over $\mathbb{F}_q$ with seed length
$\le C' (d \log_2(\max(n, 2)) + \log_2 q + 1)$. -/
theorem thm_main2 :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n d : ℕ), 1 ≤ d →
        ∀ (ε : ℝ), 0 < ε →
          d * (d - 1) + 1 ≤ ringChar Fq →
          C * ((d : ℝ) * (2 : ℝ) ^ d / ε + (d : ℝ) ^ 4 / ε ^ 2) ≤ (Fintype.card Fq : ℝ) →
          ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → Fq)),
            IsPolyPRG (n + 1) d ε (prgOfHSG H) ∧
            seedLength (Fin M × Fin M × Fq × Fq) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) +
                Real.logb 2 (Fintype.card Fq : ℝ) + 1) := by
  refine ⟨160000, 24, by norm_num, by norm_num, fun Fq _ _ n d hd ε hε hchar hq ↦ ?_⟩
  set q := Fintype.card Fq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_nn : 0 ≤ Real.logb 2 (max (n : ℝ) 2) :=
    Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
  have hlog_q_nn : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  -- Trivial large-error regime `1 ≤ ε`: any generator has distance `≤ 1 ≤ ε`.
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, inferInstance, fun _ _ ↦ 0, fun f _ ↦ (dist_pmf_le_one _ _).trans hε1, ?_⟩
    rw [seedLength_prgOfHSG, show seedLength (Fin 1) = 0 from by simp [seedLength_eq_logb],
      show seedLength Fq = Real.logb 2 (q : ℝ) from rfl]
    nlinarith
  push Not at hε1
  -- Main regime `0 < ε < 1`: build HSG with degree `2d - 1` and `δ = 16 * (2d - 1) / q`.
  set δ : ℝ := 16 * ((2 * d - 1 : ℕ) : ℝ) / (q : ℝ)
  have h2d_pos : 1 ≤ 2 * d - 1 := by omega
  have hδ_pos : 0 < δ := by positivity
  have h2d_le_d2d : ((2 * d - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      exact_mod_cast this
    have h2d : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast (Nat.sub_le (2 * d) 1)
    nlinarith
  have hq_ge1 : 160000 * ((d : ℝ) * (2 : ℝ) ^ d / ε) ≤ (q : ℝ) := by
    have : 0 ≤ (d : ℝ) ^ 4 / ε ^ 2 := by positivity
    nlinarith
  have hq_ge2 : 160000 * ((d : ℝ) ^ 4 / ε ^ 2) ≤ (q : ℝ) := by
    have : 0 ≤ (d : ℝ) * (2 : ℝ) ^ d / ε := by positivity
    nlinarith
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hq_pos]
    have h1 : (d : ℝ) * (2 : ℝ) ^ d ≤ (d : ℝ) * (2 : ℝ) ^ d / ε :=
      (le_div_iff₀ hε).mpr (by nlinarith [show (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ d by positivity])
    nlinarith
  have hq_hsg : 16 * ((2 * d - 1 : ℕ) : ℝ) / δ ≤ (q : ℝ) := by
    dsimp [δ]; rw [div_div_cancel₀ (by positivity)]
  obtain ⟨M, hM_nz, H, hH, hM_seed⟩ :=
    thm_optimalHSG_explicit_consts (F := Fq) (n := n) (d := 2 * d - 1) h2d_pos hδ_pos hδ_le1 hq_hsg
  refine ⟨M, hM_nz, H, fun f hf_deg ↦ ?_, seedLength_prgOfHSG_le hd hM_seed⟩
  rcases Nat.eq_zero_or_pos f.totalDegree with hf0 | hf_pos
  · rw [dist_eval_const_eq_zero (prgOfHSG H) hf0]; exact hε.le
  -- Factor `f = g(h)` with `h` indecomposable and `h.totalDegree ≤ f.totalDegree ≤ d`.
  obtain ⟨h, g, hh_ind, hg_pos, hfg⟩ := exists_indecomposable_factor hf_pos
  have hh_deg : h.totalDegree ≤ d := by
    have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_pos
    have hmul : g.natDegree * h.totalDegree = f.totalDegree := by
      rw [hfg, totalDegree_aeval_polynomial hg_ne hh_ind.1]
    have hle : h.totalDegree ≤ g.natDegree * h.totalDegree := Nat.le_mul_of_pos_left _ hg_pos
    omega
  rw [hfg, map_eval_aeval_eq, map_eval_aeval_eq]
  refine (dist_map_le _ _ (fun y ↦ g.eval y)).trans ?_
  have hprob := lem_reduction hchar hH hh_ind hh_deg
  refine (dist_prgOfHSG_le_of_indec_prob hh_ind hh_deg hprob).trans ?_
  -- Bound `2^(d - 1) * δ + 200 * d^2 / √q ≤ ε / 2 + ε / 2 = ε`.
  have hterm1 : (2 : ℝ) ^ (d - 1) * δ ≤ ε / 2 := by
    have hpow : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h2d_le : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (Nat.sub_le (2 * d) 1)
    have hnum : (2 : ℝ) ^ (d - 1) * (16 * ((2 * d - 1 : ℕ) : ℝ)) ≤
        16 * ((d : ℝ) * (2 : ℝ) ^ d) := by
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d - 1)]
    have hdiv : (2 : ℝ) ^ (d - 1) * δ =
      (2 : ℝ) ^ (d - 1) * (16 * ((2 * d - 1 : ℕ) : ℝ)) / (q : ℝ) :=
      by dsimp [δ]; ring
    rw [hdiv, div_le_iff₀ hq_pos]
    have hmul : 160000 * ((d : ℝ) * (2 : ℝ) ^ d) ≤ (q : ℝ) * ε :=
      (div_le_iff₀ hε).mp (by rw [mul_div_assoc]; exact hq_ge1)
    nlinarith
  have hterm2 : 200 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) ≤ ε / 2 := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : (400 * (d : ℝ) ^ 2) ^ 2 ≤ (ε * Real.sqrt (q : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
      have hmul : 160000 * (d : ℝ) ^ 4 ≤ (q : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε)).mp (by rw [mul_div_assoc]; exact hq_ge2)
      nlinarith
    have hle := le_of_sq_le_sq hsq (by positivity)
    linarith
  linarith

/-- Theorem 1.1 (`thm:main`, `main.tex:107-111`): for any $n \ge 0$, $d \ge 1$, $\varepsilon > 0$,
and any finite field $\mathbb{F}_q$ with $\mathrm{char}(\mathbb{F}_q) \ge d(d-1)+1$ and
$q \ge C (d 2^d / \varepsilon + d^4 / \varepsilon^2)$, there exists a pseudorandom generator
$G : \mathrm{Fin}\, S \to \mathbb{F}_q^n$ fooling $n$-variate polynomials of degree at most $d$
with error $\varepsilon$ and seed length $\le C' (d \log_2(\max(n, 2)) + \log_2 q + 1)$. -/
theorem thm_main :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n d : ℕ), 1 ≤ d →
        ∀ (ε : ℝ), 0 < ε →
          d * (d - 1) + 1 ≤ ringChar Fq →
          C * ((d : ℝ) * (2 : ℝ) ^ d / ε + (d : ℝ) ^ 4 / ε ^ 2) ≤ (Fintype.card Fq : ℝ) →
          ∃ (S : ℕ) (_ : NeZero S) (G : Fin S → (Fin n → Fq)),
            IsPolyPRG n d ε G ∧
            seedLength (Fin S) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) +
                Real.logb 2 (Fintype.card Fq : ℝ) + 1) := by
  obtain ⟨C, C', hC, hC', hmain2⟩ := thm_main2
  refine ⟨C, C', hC, hC', fun Fq _ _ n d hd ε hε hchar hq ↦ ?_⟩
  rcases n with _ | m
  · -- `n = 0`: every `0`-variate polynomial is constant, so `S = 1` suffices with error `0`!
    refine ⟨1, inferInstance, fun _ ↦ Fin.elim0, fun f _ ↦ ?_, ?_⟩
    · have hf0 : f.totalDegree = 0 := by
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ ↦ ?_)
        rw [show s = 0 from Finsupp.ext fun i ↦ Fin.elim0 i]; simp
      rw [dist_eval_const_eq_zero _ hf0]; exact hε.le
    · rw [show seedLength (Fin 1) = 0 from by simp [seedLength_eq_logb], Nat.cast_zero]
      have h1 : 0 ≤ Real.logb 2 (max (0 : ℝ) 2) :=
        Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
      have h2 : 0 ≤ Real.logb 2 (Fintype.card Fq : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
      have h3 : (0 : ℝ) ≤ (d : ℝ) * Real.logb 2 (max (0 : ℝ) 2) +
          Real.logb 2 (Fintype.card Fq : ℝ) + 1 := by positivity
      exact mul_nonneg hC'.le h3
  · -- `n = m + 1`: transport `prgOfHSG H` across `Fin (M * M * q * q) ≃ Fin M × Fin M × Fq × Fq`.
    obtain ⟨M, hM_nz, H, hPRG, hseed⟩ := hmain2 Fq m d hd ε hε hchar hq
    let S := Fintype.card (Fin M × Fin M × Fq × Fq)
    have hS_pos : 0 < S := Fintype.card_pos
    have hS_nz : NeZero S := ⟨hS_pos.ne'⟩
    let e : Fin S ≃ (Fin M × Fin M × Fq × Fq) := (Fintype.equivFin _).symm
    refine ⟨S, hS_nz, fun i ↦ prgOfHSG H (e i), fun f hf_deg ↦ ?_, ?_⟩
    · have hmap : ((Cslib.Probability.PMF.uniformOfFintype (Fin S)).map
          (fun i ↦ prgOfHSG H (e i))).map (fun x ↦ MvPolynomial.eval x f) =
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin M × Fq × Fq)).map
            (prgOfHSG H)).map (fun x ↦ MvPolynomial.eval x f) := by
        rw [PMF.map_comp, PMF.map_comp]
        exact map_uniformOfFintype_comp_equiv e (fun p ↦ MvPolynomial.eval (prgOfHSG H p) f)
      rw [hmap]
      exact hPRG f hf_deg
    · have hseed_eq : seedLength (Fin S) = seedLength (Fin M × Fin M × Fq × Fq) := by
        rw [seedLength_eq_logb, seedLength_eq_logb, Fintype.card_fin]
      rw [hseed_eq]
      refine hseed.trans ?_
      have hm_le : max (m : ℝ) 2 ≤ max ((m + 1 : ℕ) : ℝ) 2 :=
        max_le_max_right 2 (by exact_mod_cast Nat.le_succ m)
      have hlog_le : Real.logb 2 (max (m : ℝ) 2) ≤ Real.logb 2 (max ((m + 1 : ℕ) : ℝ) 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_le
      gcongr

/-- Theorem 5.4 (`thm:prime-degree`, `main.tex:670-696`): there exist absolute constants
$C, C' > 0$ such that for all $n \ge 0$, $d \ge 1$, $\varepsilon > 0$, and every finite field
$\mathbb{F}_q$ with $\mathrm{char}(\mathbb{F}_q) \ge d(d-1)+1$ and $q \ge C d^4 / \varepsilon^2$,
there exists an HSG $H : \mathrm{Fin}\, M \to \mathbb{F}_q^n$ such that `prgOfHSG H` is an
$\varepsilon$-PRG for $(n + 1)$-variate polynomials of prime degree up to $d$ over $\mathbb{F}_q$
with seed length $\le C' (d \log_2(\max(n, 2)) + \log_2 q + 1)$. -/
theorem thm_prime_degree :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n d : ℕ), 1 ≤ d →
        ∀ (ε : ℝ), 0 < ε →
          d * (d - 1) + 1 ≤ ringChar Fq →
          C * ((d : ℝ) ^ 4 / ε ^ 2) ≤ (Fintype.card Fq : ℝ) →
          ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → Fq)),
            IsPrimeDegPolyPRG (n + 1) d ε (prgOfHSG H) ∧
            seedLength (Fin M × Fin M × Fq × Fq) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) +
                Real.logb 2 (Fintype.card Fq : ℝ) + 1) := by
  refine ⟨160000, 24, by norm_num, by norm_num, fun Fq _ _ n d hd ε hε hchar hq ↦ ?_⟩
  set q := Fintype.card Fq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_n_nn : 0 ≤ Real.logb 2 (max (n : ℝ) 2) :=
    Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
  have hlog_q_nn : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, inferInstance, fun _ _ ↦ 0, fun f _ _ ↦ (dist_pmf_le_one _ _).trans hε1, ?_⟩
    rw [seedLength_prgOfHSG, show seedLength (Fin 1) = 0 from by simp [seedLength_eq_logb],
      show seedLength Fq = Real.logb 2 (q : ℝ) from rfl]
    nlinarith
  push Not at hε1
  set δ : ℝ := 16 * ((2 * d - 1 : ℕ) : ℝ) / (q : ℝ)
  have h2d_pos : 1 ≤ 2 * d - 1 := by omega
  have hδ_pos : 0 < δ := by positivity
  have h2d_le_d4 : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 4 := by
    have h2d : ((2 * d - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (Nat.sub_le (2 * d) 1)
    have hd_d4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
      exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) d
    linarith
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hq_pos]
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 4 / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith [show (0 : ℝ) < (d : ℝ) ^ 4 by positivity])
    nlinarith
  have hq_hsg : 16 * ((2 * d - 1 : ℕ) : ℝ) / δ ≤ (q : ℝ) := by
    dsimp [δ]; rw [div_div_cancel₀ (by positivity)]
  obtain ⟨M, hM_nz, H, hH, hM_seed⟩ :=
    thm_optimalHSG_explicit_consts (F := Fq) (n := n) (d := 2 * d - 1) h2d_pos hδ_pos hδ_le1 hq_hsg
  refine ⟨M, hM_nz, H, fun f hprime hf_deg ↦ ?_, seedLength_prgOfHSG_le hd hM_seed⟩
  -- Shared numerical bound `2 * δ + 200 * d^2 / √q ≤ ε`.
  have herr_le : 2 * δ + 200 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) ≤ ε := by
    have hmul : 160000 * (d : ℝ) ^ 4 ≤ (q : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp (by rw [mul_div_assoc]; exact hq)
    have hterm1 : 2 * δ ≤ ε / 2 := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_iff₀ hq_pos]
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
    have hterm2 : 200 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) ≤ ε / 2 := by
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
      rw [div_le_iff₀ hsqrt_pos]
      have hsq : (400 * (d : ℝ) ^ 2) ^ 2 ≤ (ε * Real.sqrt (q : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
        nlinarith
      have hle := le_of_sq_le_sq hsq (by positivity)
      linarith
    linarith
  rcases prime_totalDegree_indecomposable_or_linear hprime with hf_ind | ⟨h, g, hh1, _, hfg⟩
  · -- Indecomposable prime-degree case: apply `lem_reduction_prime_degree` (`2 * δ`).
    have hprob := lem_reduction_prime_degree hchar hH hf_ind hprime hf_deg
    exact (dist_prgOfHSG_le_of_indec_prob hf_ind hf_deg hprob).trans herr_le
  · -- Decomposable prime-degree case: `f = g(h)` with `deg(h) = 1`, reduce to `h`!
    classical
    rw [hfg, map_eval_aeval_eq, map_eval_aeval_eq]
    refine (dist_map_le _ _ (fun y ↦ g.eval y)).trans ?_
    have hh_ind : IsIndecomposable h := isIndecomposable_of_totalDegree_eq_one hh1
    have hchar1 : 1 * (1 - 1) + 1 ≤ ringChar Fq := by
      have h1 : 1 ≤ d * (d - 1) + 1 := Nat.le_add_left 1 _
      omega
    have hH1 : IsPolyHSG n (2 * 1 - 1) δ H := hH.mono (by omega) le_rfl
    have hprob1 := lem_reduction hchar1 hH1 hh_ind hh1.le
    have hprob2 : 1 - 2 * δ ≤
        (Set.ncard {p : Fin M × Fin M |
          IsIndecomposable (restrictLine (H p.2) (shearAut (H p.1) h))} : ℝ) /
          (Fintype.card (Fin M × Fin M) : ℝ) := by
      have : (2 : ℝ) ^ (1 - 1) * δ = δ := by norm_num
      linarith
    exact (dist_prgOfHSG_le_of_indec_prob hh_ind (hh1.le.trans hd) hprob2).trans herr_le

/-- Theorem 1.2 (`thm:prime-degree-intro`, `main.tex:128-130`): arbitrary-dimension (`n : ℕ`)
restatement of `thm_prime_degree` for $n$-variate polynomials of prime degree up to $d$. -/
theorem thm_prime_degree_intro :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n d : ℕ), 1 ≤ d →
        ∀ (ε : ℝ), 0 < ε →
          d * (d - 1) + 1 ≤ ringChar Fq →
          C * ((d : ℝ) ^ 4 / ε ^ 2) ≤ (Fintype.card Fq : ℝ) →
          ∃ (S : ℕ) (_ : NeZero S) (G : Fin S → (Fin n → Fq)),
            IsPrimeDegPolyPRG n d ε G ∧
            seedLength (Fin S) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) +
                Real.logb 2 (Fintype.card Fq : ℝ) + 1) := by
  obtain ⟨C, C', hC, hC', hprime⟩ := thm_prime_degree
  refine ⟨C, C', hC, hC', fun Fq _ _ n d hd ε hε hchar hq ↦ ?_⟩
  rcases n with _ | m
  · refine ⟨1, inferInstance, fun _ ↦ Fin.elim0, fun f hp _ ↦ ?_, ?_⟩
    · have hf0 : f.totalDegree = 0 := by
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ ↦ ?_)
        rw [show s = 0 from Finsupp.ext fun i ↦ Fin.elim0 i]; simp
      exact absurd (hf0 ▸ hp) Nat.not_prime_zero
    · rw [show seedLength (Fin 1) = 0 from by simp [seedLength_eq_logb], Nat.cast_zero]
      have h1 : 0 ≤ Real.logb 2 (max (0 : ℝ) 2) :=
        Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
      have h2 : 0 ≤ Real.logb 2 (Fintype.card Fq : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
      have h3 : (0 : ℝ) ≤ (d : ℝ) * Real.logb 2 (max (0 : ℝ) 2) +
          Real.logb 2 (Fintype.card Fq : ℝ) + 1 := by positivity
      exact mul_nonneg hC'.le h3
  · obtain ⟨M, hM_nz, H, hPRG, hseed⟩ := hprime Fq m d hd ε hε hchar hq
    let S := Fintype.card (Fin M × Fin M × Fq × Fq)
    have hS_pos : 0 < S := Fintype.card_pos
    have hS_nz : NeZero S := ⟨hS_pos.ne'⟩
    let e : Fin S ≃ (Fin M × Fin M × Fq × Fq) := (Fintype.equivFin _).symm
    refine ⟨S, hS_nz, fun i ↦ prgOfHSG H (e i), fun f hp hf_deg ↦ ?_, ?_⟩
    · have hmap : ((Cslib.Probability.PMF.uniformOfFintype (Fin S)).map
          (fun i ↦ prgOfHSG H (e i))).map (fun x ↦ MvPolynomial.eval x f) =
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin M × Fq × Fq)).map
            (prgOfHSG H)).map (fun x ↦ MvPolynomial.eval x f) := by
        rw [PMF.map_comp, PMF.map_comp]
        exact map_uniformOfFintype_comp_equiv e (fun p ↦ MvPolynomial.eval (prgOfHSG H p) f)
      rw [hmap]
      exact hPRG f hp hf_deg
    · have hseed_eq : seedLength (Fin S) = seedLength (Fin M × Fin M × Fq × Fq) := by
        rw [seedLength_eq_logb, seedLength_eq_logb, Fintype.card_fin]
      rw [hseed_eq]
      refine hseed.trans ?_
      have hm_le : max (m : ℝ) 2 ≤ max ((m + 1 : ℕ) : ℝ) 2 :=
        max_le_max_right 2 (by exact_mod_cast Nat.le_succ m)
      have hlog_le : Real.logb 2 (max (m : ℝ) 2) ≤ Real.logb 2 (max ((m + 1 : ℕ) : ℝ) 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_le
      gcongr

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `IsIndecomposable`: over any field `F`, the quadratic polynomial
$f(x, y) = x^2 + y \in F[x, y]$ has total degree `2` and is indecomposable. -/
theorem isIndecomposable_X0_sq_add_X1 {F : Type*} [Field F] :
    IsIndecomposable ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ 2 + MvPolynomial.X 1) := by
  classical
  let f : MvPolynomial (Fin 2) F := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
  have hdeg : f.totalDegree = 2 := by
    have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ 2).totalDegree = 2 := by
      rw [totalDegree_pow_of_isDomain, MvPolynomial.totalDegree_X]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F).totalDegree = 1 :=
      MvPolynomial.totalDegree_X _
    rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hX0]
  refine ⟨by change 1 ≤ f.totalDegree; omega, ?_⟩
  rintro ⟨h, g, hg, heq⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  have hh_pos : 1 ≤ h.totalDegree := by
    by_contra h0
    have hd0 : h.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hC : (Polynomial.aeval h g).totalDegree = 0 := by
      have haev : Polynomial.aeval h g = MvPolynomial.C (Polynomial.aeval (h.coeff 0) g) := by
        conv_lhs => rw [hd0]
        simpa only [Algebra.ofId_apply, MvPolynomial.algebraMap_eq] using
          Polynomial.aeval_algHom_apply (Algebra.ofId F (MvPolynomial (Fin 2) F)) (h.coeff 0) g
      rw [haev, MvPolynomial.totalDegree_C]
    rw [← heq] at hC; change f.totalDegree = 0 at hC; omega
  have hmul : g.natDegree * h.totalDegree = 2 := by
    rw [← totalDegree_aeval_polynomial hg_ne hh_pos, ← heq]; exact hdeg
  have hg2 : g.natDegree = 2 := by nlinarith
  have hh1 : h.totalDegree = 1 := by nlinarith
  -- Write `g = c₂ T² + c₁ T + c₀` (`c₂ ≠ 0`) and `h = a X₀ + b X₁ + d₀`.
  have hg_eq : g = Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
    ext k; rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hc2_ne : g.coeff 2 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    rwa [Polynomial.leadingCoeff, hg2] at this
  let a := h.coeff (Finsupp.single 0 1)
  let b := h.coeff (Finsupp.single 1 1)
  let d₀ := h.coeff 0
  have hh_eq : h = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
      MvPolynomial.C d₀ := by
    apply MvPolynomial.ext; intro m
    by_cases hm : m.sum (fun _ e ↦ e) ≤ 1
    · have hsum : m 0 + m 1 ≤ 1 := by
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hm
      have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
        have h01 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext j; fin_cases j <;> simp [h0, h1]
        · right; left; ext j; fin_cases j <;> simp [h0, h1]
        · right; right; ext j; fin_cases j <;> simp [h0, h1]
      have h01_ne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      have h0_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have h1_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rcases hcases with rfl | rfl | rfl
      · simp [a, b, d₀, MvPolynomial.coeff_X]
      · simp [a, b, d₀, MvPolynomial.coeff_X, MvPolynomial.coeff_C, h01_ne.symm, h0_ne]
      · simp [a, b, d₀, MvPolynomial.coeff_X, MvPolynomial.coeff_C, h01_ne, h1_ne]
    · have hm0 : h.coeff m = 0 := by
        by_contra hne
        have hle : m.sum (fun _ e ↦ e) ≤ h.totalDegree :=
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [hm0]
      have hne0 : m ≠ 0 := fun h0 ↦ hm (by simp [h0])
      have hneX0 : m ≠ Finsupp.single 0 1 := fun h0 ↦ hm (by simp [h0])
      have hneX1 : m ≠ Finsupp.single 1 1 := fun h0 ↦ hm (by simp [h0])
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0.symm, hneX0.symm, hneX1.symm]
  -- Evaluate `f = g(h)` at `(0, y)` as a polynomial in `y`: `y = c₂ (b y + d₀)² + c₁ (b y + d₀) +
  -- c₀`.
  let evY : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F :=
    MvPolynomial.aeval ![0, Polynomial.X]
  have hev_eq := congr_arg evY heq
  have hev_f : evY f = Polynomial.X := by simp [f, evY]
  have hev_h : evY h = Polynomial.C b * Polynomial.X + Polynomial.C d₀ := by
    rw [hh_eq]; simp [evY]
  have hev_gh : evY (Polynomial.aeval h g) =
      Polynomial.C (g.coeff 2) * (Polynomial.C b * Polynomial.X + Polynomial.C d₀) ^ 2 +
        Polynomial.C (g.coeff 1) * (Polynomial.C b * Polynomial.X + Polynomial.C d₀) +
        Polynomial.C (g.coeff 0) := by
    conv_lhs => rw [hg_eq]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, hev_h, evY, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  rw [hev_f, hev_gh] at hev_eq
  -- Comparing the `X²`-coefficient forces `c₂ * b² = 0`, hence `b = 0`, contradicting `X`-coeff `1
  -- = 0`.
  have hb0 : b = 0 := by
    have h2 := congr_arg (fun p : Polynomial F ↦ p.coeff 2) hev_eq
    have hexp : Polynomial.C (g.coeff 2) * (Polynomial.C b * Polynomial.X + Polynomial.C d₀) ^ 2 +
        Polynomial.C (g.coeff 1) * (Polynomial.C b * Polynomial.X + Polynomial.C d₀) +
        Polynomial.C (g.coeff 0) =
        Polynomial.C (g.coeff 2 * b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * g.coeff 2 * b * d₀ + g.coeff 1 * b) * Polynomial.X +
        Polynomial.C (g.coeff 2 * d₀ ^ 2 + g.coeff 1 * d₀ + g.coeff 0) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h2
    exact (by simpa using h2 : g.coeff 2 = 0 ∨ b = 0).resolve_left hc2_ne
  rw [hb0, map_zero, zero_mul, zero_add, ← map_pow, ← map_mul, ← map_mul, ← map_add,
    ← map_add] at hev_eq
  have h1 := congr_arg (fun p : Polynomial F ↦ p.coeff 1) hev_eq
  rw [Polynomial.coeff_X_one, Polynomial.coeff_C] at h1
  norm_num at h1

/-- Joint-hypothesis non-vacuity witness for `thm_main` and `thm_main2`: for `n = 2`, `d = 2`,
`ε = 1 / 2`, and any absolute constant `C > 0`, there exists a concrete prime field `ZMod p`
satisfying both `d * (d - 1) + 1 ≤ ringChar (ZMod p)` and
`C * (d * 2^d / ε + d^4 / ε^2) ≤ Fintype.card (ZMod p)`, together with a concrete indecomposable
quadratic polynomial `x₀² + x₁`. -/
theorem thm_main_hypotheses_nonvacuous (C : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      2 * (2 - 1) + 1 ≤ ringChar (ZMod p) ∧
      C * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) + (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2) ≤
        (Fintype.card (ZMod p) : ℝ) ∧
      IsIndecomposable ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ 2 +
        MvPolynomial.X 1) := by
  let N : ℕ := max 3 ⌈max C 0 * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) +
    (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2)⌉₊
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, hp_fact, ?_, ?_, isIndecomposable_X0_sq_add_X1⟩
  · rw [ZMod.ringChar_zmod_n]
    exact le_trans (le_max_left 3 _) hp_ge
  · rw [ZMod.card]
    have hle1 : C * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) +
        (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2) ≤
        max C 0 * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) +
          (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by norm_num)
    have hle2 : max C 0 * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) +
        (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2) ≤ (N : ℝ) := by
      have hceil_le : ⌈max C 0 * ((2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) / (1 / 2 : ℝ) +
          (2 : ℝ) ^ (4 : ℕ) / (1 / 2 : ℝ) ^ 2)⌉₊ ≤ N := le_max_right 3 _
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast hceil_le
    have hle3 : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    linarith

end Papers.arxiv_2402_11915
