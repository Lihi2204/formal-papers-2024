module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2403_03732.Defs
public import Papers.arxiv_2403_03732.HierarchyAndJacobian
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_2403_03732.DominantFibres
import Papers.arxiv_2403_03732.IncidenceGeometry

/-!
# Polynomial Expansion Theorems for Nice and Higher-Degree Ternary Polynomials

This module proves the main expansion theorems and corollaries of Nuno Arala and Sam Chow,
*Expansion properties of polynomials over finite fields* (`arXiv:2403.03732v1`), under standard
Lean axioms, together with prime-field counterexamples at `d = 1` and joint non-vacuity witnesses.

## Main declarations

* `exists_const_card_evalImage_sub_le_of_isNice`, `exists_const_card_evalImage_ge_sub_of_isNice`:
  `||F| - |P(X_1, ..., X_{d+1})|| ≤ K |F|^{d+1} / ∏_k |X_k|` for nice `P` of degree `d ≥ 2`.
* `exists_const_card_evalImage_ge_sub_rpow_of_isNice`,
  `isAlmostStrongAsymmetricExpander_of_isNice`,
  `exists_const_card_evalImage_ge_sub_const_of_isNice`: power-saving, hierarchy, and dense-set
  corollaries (`d ≥ 2`).
* `totalDegree_add_X_fin2`, `isNice_add_X_fin2`, `dependsOnAllVars_add_X_fin2`,
  `not_maingen_at_degree_one`, `not_modgen_at_degree_one`, `not_notstronggen_at_degree_one`.
* `exists_const_card_evalImage_sub_le_ternary_higher`,
  `exists_nonvacuous_maingen_and_conc_witness`.

## Source correspondence

* `\label{maingen}` (`main.tex`, lines 367–373, 577–621), `\label{modgen}` (lines 375–381),
  `\label{notstronggen}` (lines 385–389), `\label{conc}` (lines 443–454, 705–720).

## Formalization notes

In `arXiv:2403.03732v1`, Theorem 1.2, Corollary 1.3, and Corollary 1.4 omit the hypothesis
$d \ge 2$, whereas line 614 applies Theorem 2.1 at degree $n = d - 1 \ge 1$. At $d = 1$,
$P = x_1 + x_2 \in \mathbb{F}_p[x_1, x_2]$ is nice of degree $1$, yet
$A_p = \{0, \ldots, \lfloor p / 4 \rfloor\}$ satisfies $|A_p| \ge p / 4$ and
$|P(A_p, A_p)| \le p / 2 + 1$, refuting all three statements at $d = 1$.
-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial FiniteFieldIncidence

private def degShearEquiv {F : Type*} [Ring F] (a : F) (d : ℕ) : (F × F) ≃ (F × F) where
  toFun sw := (sw.1, sw.2 - a * sw.1 ^ d)
  invFun st := (st.1, st.2 + a * st.1 ^ d)
  left_inv sw := by ext <;> simp
  right_inv st := by ext <;> simp

@[simp] private lemma degShearEquiv_apply {F : Type*} [Ring F] (a : F) (d : ℕ) (sw : F × F) :
    degShearEquiv a d sw = (sw.1, sw.2 - a * sw.1 ^ d) := rfl

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  fun i ↦ Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k ↦ k.elim0) j) i

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k ↦ Fin.cases h2 (fun m ↦ m.elim0) k) j) i

private lemma rpow_one_div_pow {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0) :
    (y ^ ((1 : ℝ) / (n : ℝ))) ^ n = y := by
  rw [← Real.rpow_natCast (y ^ ((1 : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hy,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

private lemma le_rpow_one_div_of_pow_le {x y : ℝ} {n : ℕ} (hy : 0 ≤ y) (hn : n ≠ 0)
    (h : x ^ n ≤ y) : x ≤ y ^ ((1 : ℝ) / (n : ℝ)) :=
  le_of_pow_le_pow_left₀ hn (Real.rpow_nonneg hy _) (by rwa [rpow_one_div_pow hy hn])

private lemma le_pow_of_rpow_one_div_le {y x : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0)
    (h : y ^ ((1 : ℝ) / (n : ℝ)) ≤ x) : y ≤ x ^ n := by
  simpa only [rpow_one_div_pow hy hn] using pow_le_pow_left₀ (Real.rpow_nonneg hy _) h n

private lemma pow_le_of_le_rpow_one_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0)
    (h : x ≤ y ^ ((1 : ℝ) / (n : ℝ))) : x ^ n ≤ y := by
  simpa only [rpow_one_div_pow hy hn] using pow_le_pow_left₀ hx h n

private lemma pow_le_prod_of_forall_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : Fin n → ℝ}
    (hf : ∀ i, c ≤ f i) : c ^ n ≤ ∏ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Fin.prod_univ_succ]
    exact mul_le_mul (hf 0) (ih fun i ↦ hf i.succ) (pow_nonneg hc n) (hc.trans (hf 0))

private lemma exists_prime_gt_real (R : ℝ) : ∃ (p : ℕ) (_ : Fact p.Prime), R < (p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  exact ⟨p, ⟨hp_prime⟩, lt_of_lt_of_le hN (by exact_mod_cast hpN)⟩

private lemma abs_card_sub_ncard_evalImage_eq_card_sdiff {σ F : Type*} [Fintype σ]
    [CommSemiring F] [Fintype F] [DecidableEq F] (P : MvPolynomial σ F) (X : σ → Finset F) :
    |(Fintype.card F : ℝ) - ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ)| =
      ((Finset.univ \ evalImageFinset P X).card : ℝ) := by
  rw [ncard_evalImage_coe]
  have hreal : ((Finset.univ \ evalImageFinset P X).card : ℝ) + ((evalImageFinset P X).card : ℝ) =
      (Fintype.card F : ℝ) := by
    exact_mod_cast (show _ + _ = Fintype.card F by
      simpa only [Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (evalImageFinset P X)))
  rw [show (Fintype.card F : ℝ) - ((evalImageFinset P X).card : ℝ) =
    ((Finset.univ \ evalImageFinset P X).card : ℝ) by linarith, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma unpack_isNice_eq_deg {F : Type*} [CommRing F] {d : ℕ}
    {P : MvPolynomial (Fin (d + 1)) F} (hdeg : P.totalDegree = d) (hnice : IsNice P) :
    ∃ (σ : Equiv.Perm (Fin (d + 1))) (a : F) (coeff : Fin d → MvPolynomial (Fin d) F),
      rename σ P = C a * X (Fin.last d) ^ d +
          ∑ k : Fin d, rename Fin.castSucc (coeff k) * X (Fin.last d) ^ (d - 1 - k.1) ∧
        (∀ k : Fin d, (coeff k).totalDegree ≤ d) ∧ AlgebraicIndependent F coeff := by
  obtain ⟨_, _, σ, a, coeff₀, hP₀, hdeg₀, halg₀⟩ := (isNice_fin_succ_iff P).mp hnice
  let coeff : Fin d → MvPolynomial (Fin d) F := coeff₀ ∘ Fin.cast hdeg.symm
  refine ⟨σ, a, coeff, ?_, fun k ↦ (hdeg₀ (Fin.cast hdeg.symm k)).trans (by have := k.isLt; simp),
    (algebraicIndependent_equiv (Fin.castOrderIso hdeg.symm).toEquiv).mpr halg₀⟩
  rw [hP₀]; congr 1
  · rw [hdeg]
  · rw [← Equiv.sum_comp (Fin.castOrderIso hdeg.symm).toEquiv]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [coeff, hdeg]

/-- Quantitative expansion for nice polynomials of total degree `d ≥ 2` in `d + 1` variables:
there exist constants `C₀, K > 0` depending only on `d` such that over any finite field `F`,
whenever `P` is nice of total degree `d` and `|X_k| ≥ C₀ |F|^{d/(d+1)}`,
`||F| - |P(X_1, ..., X_{d+1})|| ≤ K |F|^{d+1} / ∏_k |X_k|`. -/
theorem exists_const_card_evalImage_sub_le_of_isNice.{u} {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (F : Type u) [Field F] [Fintype F] (P : MvPolynomial (Fin (d + 1)) F),
        P.totalDegree = d → IsNice P → ∀ (X : Fin (d + 1) → Finset F),
          (∀ k, C₀ * (Fintype.card F : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ ((X k).card : ℝ)) →
          |(Fintype.card F : ℝ) - ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ)| ≤
            K * ((Fintype.card F : ℝ) ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ)) := by
  let k_mult : ℕ := fiberMultiplicityBound d d; let B : ℕ := preimageBadDegreeBound d d
  set C₀ : ℝ := max (d : ℝ) ((2 * B + 1 : ℕ) : ℝ); set K : ℝ := 2 * (k_mult : ℝ)
  have h1_le_C₀ : 1 ≤ C₀ :=
    (show (1 : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * B + 1)).trans
      (le_max_right _ _)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one h1_le_C₀
  have hk_pos : (0 : ℝ) < (k_mult : ℝ) := Nat.cast_pos.mpr (one_le_fiberMultiplicityBound d d)
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀, hC₀_pos, K, hK_pos, fun F _ _ P hdeg hnice X hX ↦ ?_⟩
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hrpow_pos : 0 < q ^ ((d : ℝ) / ((d : ℝ) + 1)) := Real.rpow_pos_of_pos hq_pos _
  have hprod_pos : 0 < ∏ k : Fin (d + 1), ((X k).card : ℝ) :=
    Finset.prod_pos fun k _ ↦ lt_of_lt_of_le (mul_pos hC₀_pos hrpow_pos) (hX k)
  have hq_split : q ^ ((d : ℝ) / ((d : ℝ) + 1)) * q ^ ((1 : ℝ) / ((d : ℝ) + 1)) = q := by
    rw [← Real.rpow_add hq_pos, ← add_div, div_self hd1_pos.ne', Real.rpow_one]
  have hC₀_le_q : C₀ ≤ q := by
    have hX0_le : C₀ * q ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ q :=
      (hX 0).trans (Nat.cast_le.mpr (Finset.card_le_univ (X 0)))
    have hroot : C₀ ≤ q ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      push_cast; exact le_of_mul_le_mul_right (by linarith [hq_split]) hrpow_pos
    have hlhs : C₀ ≤ C₀ ^ (d + 1) := by
      simpa using pow_le_pow_right₀ h1_le_C₀ (by omega : 1 ≤ d + 1)
    exact hlhs.trans (pow_le_of_le_rpow_one_div hC₀_pos.le hq_pos.le (by omega) hroot)
  have hq_gt : d - 1 < Fintype.card F := by
    have := Nat.cast_le.mp ((le_max_left (d : ℝ) _).trans hC₀_le_q); omega
  obtain ⟨σ, a, coeff, hP_eq, hcoeff_deg, halg⟩ := unpack_isNice_eq_deg hdeg hnice
  let X' : Fin (d + 1) → Finset F := fun i ↦ X (σ.symm i)
  have himg_eq : evalImageFinset (rename σ P) X' = evalImageFinset P X := by
    rw [evalImageFinset_rename]; congr 1; ext i; simp [X']
  let Y : Fin d → Finset F := fun i ↦ X' i.castSucc
  let φ : (Fin d → F) → (Fin d → F) := fun y k ↦ eval y (coeff k)
  let V : Finset (Fin d → F) := (Fintype.piFinset Y).image φ
  have hdom_real :
      ∏ i : Fin d, ((Y i).card : ℝ) ≤ (k_mult : ℝ) * (V.card : ℝ) + (B : ℝ) * q ^ (d - 1) := by
    have h := Nat.cast_le (α := ℝ).mpr
      (prod_card_le_add_card_image_of_algebraicIndependent halg hcoeff_deg Y)
    push_cast at h; exact h
  have hprod_Y_ge : 2 * (B : ℝ) * q ^ (d - 1) ≤ ∏ i : Fin d, ((Y i).card : ℝ) := by
    have h1 := pow_le_prod_of_forall_le (mul_pos hC₀_pos hrpow_pos).le
      (fun i : Fin d ↦ hX (σ.symm i.castSucc))
    have h2B : 2 * (B : ℝ) ≤ C₀ :=
      (show 2 * (B : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) by push_cast; linarith).trans (le_max_right _ _)
    have hC₀_pow : 2 * (B : ℝ) ≤ C₀ ^ d :=
      h2B.trans (by simpa using pow_le_pow_right₀ h1_le_C₀ (by omega : 1 ≤ d))
    have hq_pow : q ^ (d - 1) ≤ (q ^ ((d : ℝ) / ((d : ℝ) + 1))) ^ d := by
      rw [← Real.rpow_natCast q (d - 1), ← Real.rpow_natCast _ d, ← Real.rpow_mul hq_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ hd1_pos]
      linarith [show ((d : ℝ) - 1) * ((d : ℝ) + 1) = (d : ℝ) * (d : ℝ) - 1 by ring]
    exact (mul_le_mul hC₀_pow hq_pow (pow_nonneg hq_pos.le _)
      (pow_nonneg hC₀_pos.le _)).trans ((mul_pow _ _ _).symm.trans_le h1)
  have hY_le_V : ∏ i : Fin d, ((Y i).card : ℝ) ≤ K * (V.card : ℝ) := by
    change _ ≤ 2 * (k_mult : ℝ) * _; linarith
  have hd_sub_add : (d - 1) + 1 = d := Nat.sub_add_cancel (by omega)
  let revIdx : Fin ((d - 1) + 1) ≃ Fin d :=
    ⟨fun j ↦ Fin.rev (Fin.cast hd_sub_add j), fun k ↦ Fin.cast hd_sub_add.symm (Fin.rev k),
      fun j ↦ by ext; simp, fun k ↦ by ext; simp⟩
  let toCoeff : (Fin d → F) → (Fin ((d - 1) + 1) → F) := fun v ↦ v ∘ revIdx
  have hinj_toCoeff : Function.Injective toCoeff := fun v₁ v₂ h ↦
    funext fun k ↦ by simpa [toCoeff] using congrFun h (revIdx.symm k)
  have hsum_toCoeff : ∀ (v : Fin d → F) (s : F),
      ∑ j : Fin ((d - 1) + 1), toCoeff v j * s ^ (j : ℕ) =
        ∑ k : Fin d, v k * s ^ (d - 1 - k.1) := fun v s ↦ by
    have hexp : ∀ j : Fin ((d - 1) + 1), (j : ℕ) = d - 1 - (revIdx j).1 := fun j ↦ by
      simp only [revIdx, Equiv.coe_fn_mk, Fin.val_rev, Fin.val_cast]; have := j.isLt; omega
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [← hexp j]; rfl).trans
      (Equiv.sum_comp revIdx (fun k ↦ v k * s ^ (d - 1 - k.1)))
  let W : Finset F := Finset.univ \ evalImageFinset (rename σ P) X'
  let Pset : Finset (F × F) := (X' (Fin.last d) ×ˢ W).map (degShearEquiv a d).toEmbedding
  let Q : Finset (Finset (F × F)) := V.image (coeffPolyGraphFinset ∘ toCoeff)
  have hQ_card : Q.card = V.card :=
    Finset.card_image_of_injective V ((coeffPolyGraphFinset_injective hq_gt).comp hinj_toCoeff)
  have hinc0 : planarIncidences Pset Q = 0 := by
    rw [planarIncidences_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨pt, qc⟩ hpq hmem
    obtain ⟨hpt, hqc⟩ := Finset.mem_product.mp hpq
    obtain ⟨⟨s, w⟩, hsw, rfl⟩ := Finset.mem_map.mp hpt
    obtain ⟨hs, hw⟩ := Finset.mem_product.mp hsw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, degShearEquiv_apply,
      mem_coeffPolyGraphFinset_iff, hsum_toCoeff] at hmem
    let x : Fin (d + 1) → F := Fin.snoc y s
    have hx_mem : ∀ i : Fin (d + 1), x i ∈ X' i := fun i ↦
      Fin.lastCases (by simpa [x] using hs)
        (fun j ↦ by simpa [x, Y] using (Fintype.mem_piFinset.mp hy) j) i
    have hx_eval : eval x (rename σ P) = w := by
      have hx_cast : x ∘ Fin.castSucc = y := by ext j; simp [x]
      have hx_last : x (Fin.last d) = s := by simp [x]
      rw [hP_eq]
      simp only [map_add, map_mul, map_pow, map_sum, eval_C, eval_X, eval_rename,
        hx_cast, hx_last]
      change a * s ^ d + ∑ k : Fin d, φ y k * s ^ (d - 1 - k.1) = w
      rw [← hmem]; ring
    exact (Finset.mem_sdiff.mp hw).2 (mem_evalImageFinset_iff.mpr ⟨x, hx_mem, hx_eval⟩)
  have hQ_mem : ∀ qc ∈ Q, ∃ c : Fin ((d - 1) + 1) → F, qc = coeffPolyGraphFinset c := fun qc hqc ↦
    let ⟨v, _, hv⟩ := Finset.mem_image.mp hqc; ⟨toCoeff v, hv.symm⟩
  have hprod_le_nat :=
    card_mul_card_le_of_planarIncidences_polyGraph_eq_zero (by omega : 1 ≤ d - 1) hq_gt Pset Q
      hQ_mem hinc0
  rw [Finset.card_map, Finset.card_product, hQ_card, show (d - 1) + 2 = d + 1 by omega]
    at hprod_le_nat
  have hprod_le_real :
      ((X' (Fin.last d)).card : ℝ) * (W.card : ℝ) * (V.card : ℝ) ≤ q ^ (d + 1) := by
    have h := Nat.cast_le (α := ℝ).mpr hprod_le_nat; push_cast at h; exact h
  have hprod_split :
      (∏ i : Fin d, ((Y i).card : ℝ)) * ((X' (Fin.last d)).card : ℝ) =
        ∏ k : Fin (d + 1), ((X k).card : ℝ) := by
    rw [← Fin.prod_univ_castSucc (fun k ↦ ((X' k).card : ℝ)),
      Equiv.prod_comp σ.symm (fun k ↦ ((X k).card : ℝ))]
  rw [abs_card_sub_ncard_evalImage_eq_card_sdiff, ← himg_eq, ← mul_div_assoc,
    le_div_iff₀ hprod_pos]
  calc (W.card : ℝ) * ∏ k : Fin (d + 1), ((X k).card : ℝ)
      = ((X' (Fin.last d)).card : ℝ) * (W.card : ℝ) * ∏ i : Fin d, ((Y i).card : ℝ) := by
        rw [← hprod_split]; ring
    _ ≤ ((X' (Fin.last d)).card : ℝ) * (W.card : ℝ) * (K * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hY_le_V (by positivity)
    _ = K * (((X' (Fin.last d)).card : ℝ) * (W.card : ℝ) * (V.card : ℝ)) := by ring
    _ ≤ K * q ^ (d + 1) := mul_le_mul_of_nonneg_left hprod_le_real hK_pos.le

/-- Lower-bound form of nice-polynomial expansion (`2 ≤ d`). -/
theorem exists_const_card_evalImage_ge_sub_of_isNice.{u} {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (F : Type u) [Field F] [Fintype F] (P : MvPolynomial (Fin (d + 1)) F),
        P.totalDegree = d → IsNice P → ∀ (X : Fin (d + 1) → Finset F),
          (∀ k, C₀ * (Fintype.card F : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ ((X k).card : ℝ)) →
          (Fintype.card F : ℝ) -
              K * ((Fintype.card F : ℝ) ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ)) ≤
            ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ) := by
  obtain ⟨C₀, hC₀, K, hK, hmain⟩ := exists_const_card_evalImage_sub_le_of_isNice.{u} hd
  refine ⟨C₀, hC₀, K, hK, fun F _ _ P hdeg hnice X hX ↦ ?_⟩
  linarith [hmain F P hdeg hnice X hX,
    le_abs_self ((Fintype.card F : ℝ) - ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ))]

/-- Power-saving almost-strong expansion for nice polynomials (`2 ≤ d`): for any `C₀, ε > 0`,
there exists `K > 0` such that `|P(X_1, ..., X_{d+1})| ≥ |F| - K |F|^{1 - ε}` whenever
`|X_k| ≥ C₀ |F|^{(1+ε)d/(d+1)}`. -/
theorem exists_const_card_evalImage_ge_sub_rpow_of_isNice.{u} {d : ℕ} (hd : 2 ≤ d)
    {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ K > (0 : ℝ),
      ∀ (F : Type u) [Field F] [Fintype F] (P : MvPolynomial (Fin (d + 1)) F),
        P.totalDegree = d → IsNice P → ∀ (X : Fin (d + 1) → Finset F),
          (∀ k, C₀ * (Fintype.card F : ℝ) ^ ((1 + ε) * (d : ℝ) / ((d : ℝ) + 1)) ≤
            ((X k).card : ℝ)) →
          (Fintype.card F : ℝ) - K * (Fintype.card F : ℝ) ^ (1 - ε) ≤
            ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ) := by
  obtain ⟨C_main, _, K_main, hK_main, hmain⟩ :=
    exists_const_card_evalImage_ge_sub_of_isNice.{u} hd
  set K₁ : ℝ := K_main / C₀ ^ (d + 1)
  set K : ℝ := max K₁ ((C_main / C₀) ^ (((d : ℝ) + 1) / (d : ℝ)))
  have hK₁_pos : 0 < K₁ := div_pos hK_main (pow_pos hC₀ (d + 1))
  refine ⟨K, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun F _ _ P hdeg hnice X hX ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hcase : C_main ≤ C₀ * q ^ (ε * (d : ℝ) / ((d : ℝ) + 1))
  · have hX_main : ∀ k, C_main * q ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ ((X k).card : ℝ) := fun k ↦ by
      have hsplit : q ^ ((1 + ε) * (d : ℝ) / ((d : ℝ) + 1)) =
          q ^ (ε * (d : ℝ) / ((d : ℝ) + 1)) * q ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_right hcase (Real.rpow_nonneg hq_pos.le _)).trans
        (by rw [mul_assoc, ← hsplit]; exact hX k)
    have hlow := hmain F P hdeg hnice X hX_main
    have hprod_ge :
        C₀ ^ (d + 1) * q ^ ((1 + ε) * (d : ℝ)) ≤ ∏ k : Fin (d + 1), ((X k).card : ℝ) := by
      have h1 := pow_le_prod_of_forall_le (mul_nonneg hC₀.le (Real.rpow_nonneg hq_pos.le _)) hX
      rw [mul_pow, ← Real.rpow_natCast (q ^ _) (d + 1), ← Real.rpow_mul hq_pos.le] at h1
      have hexp :
          (1 + ε) * (d : ℝ) / ((d : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) = (1 + ε) * (d : ℝ) := by
        push_cast; exact div_mul_cancel₀ _ hd1_pos.ne'
      rwa [hexp] at h1
    have hden_pos : 0 < C₀ ^ (d + 1) * q ^ ((1 + ε) * (d : ℝ)) :=
      mul_pos (pow_pos hC₀ (d + 1)) (Real.rpow_pos_of_pos hq_pos _)
    have hdiv_le : q ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ) ≤
        q ^ (1 - (d : ℝ) * ε) / C₀ ^ (d + 1) := by
      refine (div_le_div_of_nonneg_left (pow_nonneg hq_pos.le _) hden_pos hprod_ge).trans_eq ?_
      rw [div_mul_eq_div_div_swap, ← Real.rpow_natCast q (d + 1), ← Real.rpow_sub hq_pos]
      congr 2; push_cast; ring
    have hrpow_le : q ^ (1 - (d : ℝ) * ε) ≤ q ^ (1 - ε) := by
      have hd1_le : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by nlinarith)
    have herr_le :
        K_main * (q ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ)) ≤ K * q ^ (1 - ε) := by
      calc K_main * (q ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ))
          ≤ K₁ * q ^ (1 - (d : ℝ) * ε) :=
            (mul_le_mul_of_nonneg_left hdiv_le hK_main.le).trans_eq (by simp only [K₁]; ring)
        _ ≤ K₁ * q ^ (1 - ε) := mul_le_mul_of_nonneg_left hrpow_le hK₁_pos.le
        _ ≤ K * q ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq_pos.le _)
    linarith
  · push Not at hcase
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _)
      ((le_div_iff₀' hC₀).mpr hcase.le) (by positivity : 0 ≤ ((d : ℝ) + 1) / (d : ℝ))
    rw [← Real.rpow_mul hq_pos.le,
      show ε * (d : ℝ) / ((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) = ε by
        field_simp [hd_pos.ne', hd1_pos.ne']] at hpow
    have hq_le : q ≤ K * q ^ (1 - ε) := by
      calc q = q ^ ε * q ^ (1 - ε) := by
            rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ K * q ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right (hpow.trans (le_max_right _ _))
              (Real.rpow_nonneg hq_pos.le _)
    linarith [Nat.cast_nonneg (α := ℝ) (evalImage P (fun k ↦ (X k : Set F))).ncard]

/-- Any indexed family of nice polynomials of fixed total degree `d ≥ 2` in `d + 1` variables over
finite fields is an almost strong asymmetric expander (`IsAlmostStrongAsymmetricExpander`). -/
theorem isAlmostStrongAsymmetricExpander_of_isNice {Ι : Type*} {d : ℕ} (hd : 2 ≤ d)
    (F : Ι → Type*) [∀ ι, Field (F ι)] [∀ ι, Fintype (F ι)]
    (P : ∀ ι, MvPolynomial (Fin (d + 1)) (F ι))
    (hdeg : ∀ ι, (P ι).totalDegree = d) (hnice : ∀ ι, IsNice (P ι)) :
    IsAlmostStrongAsymmetricExpander F P := by
  rw [isAlmostStrongAsymmetricExpander_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / (2 * (d : ℝ)); set c : ℝ := 1 / (2 * ((d : ℝ) + 1))
  obtain ⟨K, _, hmod⟩ :=
    exists_const_card_evalImage_ge_sub_rpow_of_isNice hd zero_lt_one (by positivity : 0 < ε)
  set C₁ : ℝ := max 1 K
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, by positivity, C₁, hC₁_pos, fun ι A hA ↦ ?_⟩
  set q : ℝ := (Fintype.card (F ι) : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hexp_eq : (1 + ε) * (d : ℝ) / ((d : ℝ) + 1) = 1 - c := by
    simp only [ε, c]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
  have hA' : ∀ k, (1 : ℝ) * q ^ ((1 + ε) * (d : ℝ) / ((d : ℝ) + 1)) ≤ ((A k).card : ℝ) :=
    fun k ↦ by
      rw [hexp_eq]
      exact (mul_le_mul_of_nonneg_right (le_max_left 1 K)
        (Real.rpow_nonneg hq_pos.le _)).trans (hA k)
  have hbound := hmod (F ι) (P ι) (hdeg ι) (hnice ι) A hA'
  have hc_le_ε : c ≤ ε := one_div_le_one_div_of_le (by positivity) (by linarith)
  have herr_le : K * q ^ (1 - ε) ≤ C₁ * q ^ (1 - c) :=
    mul_le_mul (le_max_right 1 K) (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (Real.rpow_nonneg hq_pos.le _) hC₁_pos.le
  linarith

/-- Dense-subset expansion for nice polynomials (`2 ≤ d`): for any `δ > 0`, there exists `K > 0`
such that `|P(X_1, ..., X_{d+1})| ≥ |F| - K` whenever `|X_k| ≥ δ |F|`. -/
theorem exists_const_card_evalImage_ge_sub_const_of_isNice.{u} {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > (0 : ℝ),
      ∀ (F : Type u) [Field F] [Fintype F] (P : MvPolynomial (Fin (d + 1)) F),
        P.totalDegree = d → IsNice P → ∀ (X : Fin (d + 1) → Finset F),
          (∀ k, δ * (Fintype.card F : ℝ) ≤ ((X k).card : ℝ)) →
          (Fintype.card F : ℝ) - K ≤ ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ) := by
  obtain ⟨C_main, _, K_main, hK_main, hmain⟩ :=
    exists_const_card_evalImage_ge_sub_of_isNice.{u} hd
  set K₁ : ℝ := K_main / δ ^ (d + 1)
  set K : ℝ := max K₁ ((C_main / δ) ^ (d + 1))
  refine ⟨K, lt_of_lt_of_le (div_pos hK_main (pow_pos hδ (d + 1))) (le_max_left _ _),
    fun F _ _ P hdeg hnice X hX ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hcase : C_main ≤ δ * q ^ ((1 : ℝ) / ((d : ℝ) + 1))
  · have hq_split : q ^ ((1 : ℝ) / ((d : ℝ) + 1)) * q ^ ((d : ℝ) / ((d : ℝ) + 1)) = q := by
      rw [← Real.rpow_add hq_pos, ← add_div, add_comm, div_self hd1_pos.ne', Real.rpow_one]
    have hX_main : ∀ k, C_main * q ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ ((X k).card : ℝ) := fun k ↦
      (mul_le_mul_of_nonneg_right hcase (Real.rpow_nonneg hq_pos.le _)).trans
        (by rw [mul_assoc, hq_split]; exact hX k)
    have hlow := hmain F P hdeg hnice X hX_main
    have hprod_ge := pow_le_prod_of_forall_le (mul_pos hδ hq_pos).le hX
    have herr_le : K_main * (q ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ)) ≤ K := by
      calc K_main * (q ^ (d + 1) / ∏ k : Fin (d + 1), ((X k).card : ℝ))
          ≤ K_main * (q ^ (d + 1) / (δ * q) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (pow_nonneg hq_pos.le _)
                (pow_pos (mul_pos hδ hq_pos) (d + 1)) hprod_ge) hK_main.le
        _ = K₁ := by
            rw [mul_pow, mul_comm (δ ^ (d + 1)), div_mul_eq_div_div,
              div_self (pow_pos hq_pos (d + 1)).ne', mul_one_div]
        _ ≤ K := le_max_left _ _
    linarith
  · push Not at hcase
    have hroot : q ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ C_main / δ := by
      push_cast; exact (le_div_iff₀' hδ).mpr hcase.le
    have hq_le : q ≤ K :=
      (le_pow_of_rpow_one_div_le hq_pos.le (by omega) hroot).trans (le_max_right _ _)
    linarith [Nat.cast_nonneg (α := ℝ) (evalImage P (fun k ↦ (X k : Set F))).ncard]

/-- Over `ZMod p` for any prime `p`, `X 0 + X 1` has total degree `1`. -/
theorem totalDegree_add_X_fin2 (p : ℕ) [Fact p.Prime] :
    (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree = 1 := by
  refine le_antisymm ((totalDegree_add _ _).trans (by simp [totalDegree_X])) ?_
  have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have hcoeff : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p)).coeff
      (Finsupp.single 0 1) = 1 := by simp [coeff_X, hne]
  have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
  rwa [Finsupp.sum_single_index rfl] at hle

/-- Over `ZMod p` for any prime `p`, `X 0 + X 1` is a nice polynomial (`IsNice`). -/
theorem isNice_add_X_fin2 (p : ℕ) [Fact p.Prime] :
    IsNice (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p)) := by
  let coeff : Fin 1 → MvPolynomial (Fin 1) (ZMod p) := fun _ ↦ X 0
  have hdecomp : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p)) =
      C 1 * X (Fin.last 1) ^ 1 +
        ∑ k : Fin 1, rename Fin.castSucc (coeff k) * X (Fin.last 1) ^ (1 - 1 - k.1) := by
    simp [coeff, Fin.last, add_comm]
  have hJ : jacobianDet coeff ≠ 0 := by
    rw [jacobianDet_def, Matrix.det_unique, jacobiMatrix_apply]; simp [coeff]
  exact isNice_of_jacobianDet_ne_zero (le_refl 1) (totalDegree_add_X_fin2 p) hdecomp
    (fun _ ↦ by simp [coeff, totalDegree_X]) hJ

/-- Over `ZMod p` for any prime `p`, `X 0 + X 1` genuinely depends on both variables. -/
theorem dependsOnAllVars_add_X_fin2 (p : ℕ) [Fact p.Prime] :
    DependsOnAllVars (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p)) := by
  rw [dependsOnAllVars_iff]
  refine fin2_forall ?_ ?_ <;> rw [mem_vars_iff_mem_support]
  · exact ⟨Finsupp.single 0 1, mem_support_iff.mpr (by simp), by simp⟩
  · exact ⟨Finsupp.single 1 1, mem_support_iff.mpr (by simp), by simp⟩

private def primeQuarterInterval (p : ℕ) : Finset (ZMod p) :=
  (Finset.range (p / 4 + 1)).image (Nat.cast : ℕ → ZMod p)

private lemma quarter_le_card_primeQuarterInterval (p : ℕ) [Fact p.Prime] :
    (1 / 4 : ℝ) * (p : ℝ) ≤ ((primeQuarterInterval p).card : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range (p / 4 + 1)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  rw [primeQuarterInterval, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hreal : (p : ℝ) ≤ 4 * ((p / 4 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : p ≤ 4 * (p / 4 + 1))
  linarith

private lemma ncard_evalImage_primeQuarterInterval_le (p : ℕ) [Fact p.Prime] :
    ((evalImage (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p))
        (fun k ↦ (![primeQuarterInterval p, primeQuarterInterval p] k : Set (ZMod p)))).ncard :
        ℝ) ≤ (p : ℝ) / 2 + 1 := by
  classical
  rw [ncard_evalImage_coe]
  have hsub : evalImageFinset (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p))
      ![primeQuarterInterval p, primeQuarterInterval p] ⊆
        (Finset.range (2 * (p / 4) + 1)).image (Nat.cast : ℕ → ZMod p) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_evalImageFinset_iff.mp hy
    obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp (ha 0)
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (ha 1)
    rw [Finset.mem_range] at hi hj
    exact Finset.mem_image.mpr
      ⟨i + j, Finset.mem_range.mpr (by omega), by simp [← hi_eq, ← hj_eq]⟩
  have hcard_nat := (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hcard_real := Nat.cast_le (α := ℝ).mpr hcard_nat
  have h2_real : 2 * ((2 * (p / 4) : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by omega : 2 * (2 * (p / 4)) ≤ p)
  push_cast at hcard_real h2_real; linarith

/-- Counterexample at degree `d = 1` to the general nice-polynomial expansion bound. -/
theorem not_maingen_at_degree_one :
    ¬ ∃ C₀ > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (F : Type) [Field F] [Fintype F] (P : MvPolynomial (Fin (1 + 1)) F),
        P.totalDegree = 1 → IsNice P → ∀ (X : Fin (1 + 1) → Finset F),
          (∀ k, C₀ * (Fintype.card F : ℝ) ^ (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤
            ((X k).card : ℝ)) →
          |(Fintype.card F : ℝ) - ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ)| ≤
            K * ((Fintype.card F : ℝ) ^ (1 + 1) / ∏ k : Fin (1 + 1), ((X k).card : ℝ)) := by
  rintro ⟨C₀, _, K, hK, hmain⟩
  obtain ⟨p, _, hp_real⟩ := exists_prime_gt_real (max ((4 * C₀) ^ 2) (32 * K + 4) + 5)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let A : Finset (ZMod p) := primeQuarterInterval p
  have hA_quarter : (1 / 4 : ℝ) * (p : ℝ) ≤ (A.card : ℝ) := quarter_le_card_primeQuarterInterval p
  have hC₀_sqrt : C₀ * (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 4 : ℝ) * (p : ℝ) := by
    have hle : 4 * C₀ ≤ (p : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) :=
      le_rpow_one_div_of_pow_le hp_pos.le (by decide)
        (by linarith [le_max_left ((4 * C₀) ^ 2) (32 * K + 4)])
    push_cast at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp_pos.le ((1 : ℝ) / 2))
    rw [← Real.rpow_add hp_pos, add_halves, Real.rpow_one] at hmul
    linarith
  have hstep : C₀ * (Fintype.card (ZMod p) : ℝ) ^ (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤
      (A.card : ℝ) := by
    rw [ZMod.card, show ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = (1 : ℝ) / 2 by norm_num]
    exact hC₀_sqrt.trans hA_quarter
  have habs := hmain (ZMod p) (X 0 + X 1) (totalDegree_add_X_fin2 p) (isNice_add_X_fin2 p)
    ![A, A] (fin2_forall hstep hstep)
  rw [ZMod.card, Fin.prod_univ_two] at habs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at habs
  have hncard := ncard_evalImage_primeQuarterInterval_le p
  have hlhs := le_abs_self ((p : ℝ) -
    ((evalImage (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod p))
      (fun k ↦ (![A, A] k : Set (ZMod p)))).ncard : ℝ))
  have hA_sq : (p : ℝ) ^ 2 / 16 ≤ (A.card : ℝ) * (A.card : ℝ) := by
    have h := mul_le_mul hA_quarter hA_quarter (by positivity) (Nat.cast_nonneg _)
    linarith [show (1 / 4 : ℝ) * (p : ℝ) * ((1 / 4 : ℝ) * (p : ℝ)) = (p : ℝ) ^ 2 / 16 by ring]
  have hdiv : (p : ℝ) ^ 2 / ((A.card : ℝ) * (A.card : ℝ)) ≤ 16 :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hA_sq).trans_eq
      (by field_simp [hp_pos.ne'])
  have h32 : 32 * K + 4 < (p : ℝ) := by linarith [le_max_right ((4 * C₀) ^ 2) (32 * K + 4)]
  linarith [mul_le_mul_of_nonneg_left hdiv hK.le]

/-- Counterexample at degree `d = 1` (`C₀ = 1 / 4`, `ε = 1 / 2`) to the power-saving corollary. -/
theorem not_modgen_at_degree_one :
    ¬ ∃ K > (0 : ℝ),
      ∀ (F : Type) [Field F] [Fintype F] (P : MvPolynomial (Fin (1 + 1)) F),
        P.totalDegree = 1 → IsNice P → ∀ (X : Fin (1 + 1) → Finset F),
          (∀ k, (1 / 4 : ℝ) * (Fintype.card F : ℝ) ^
              ((1 + (1 / 2 : ℝ)) * ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤ ((X k).card : ℝ)) →
          (Fintype.card F : ℝ) - K * (Fintype.card F : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤
            ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ) := by
  rintro ⟨K, _, hmod⟩
  obtain ⟨p, _, hp_gt⟩ := exists_prime_gt_real ((2 * K + 2) ^ 2 + 5)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let A : Finset (ZMod p) := primeQuarterInterval p
  have hrpow_le :
      (p : ℝ) ^ ((1 + (1 / 2 : ℝ)) * ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤ (p : ℝ) := by
    nth_rw 2 [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hstep : (1 / 4 : ℝ) * (Fintype.card (ZMod p) : ℝ) ^
      ((1 + (1 / 2 : ℝ)) * ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤ (A.card : ℝ) := by
    rw [ZMod.card]
    exact (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans
      (quarter_le_card_primeQuarterInterval p)
  have hlow := hmod (ZMod p) (X 0 + X 1) (totalDegree_add_X_fin2 p) (isNice_add_X_fin2 p) ![A, A]
    (fin2_forall hstep hstep)
  rw [ZMod.card, show (1 : ℝ) - (1 / 2 : ℝ) = (1 : ℝ) / 2 by norm_num] at hlow
  have hncard := ncard_evalImage_primeQuarterInterval_le p
  have h1_le_sqrt : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hp1 (by positivity)
  have hp_le_mul : (p : ℝ) ≤ (2 * K + 2) * (p : ℝ) ^ ((1 : ℝ) / 2) := by linarith
  have hrhs : ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (p : ℝ) := by
    simpa using rpow_one_div_pow hp_pos.le (by decide : 2 ≠ 0)
  have hsq : (p : ℝ) ^ 2 ≤ (2 * K + 2) ^ 2 * (p : ℝ) :=
    (pow_le_pow_left₀ hp_pos.le hp_le_mul 2).trans_eq (by rw [mul_pow, hrhs])
  linarith [le_of_mul_le_mul_right (by simpa only [sq] using hsq) hp_pos]

/-- Counterexample at degree `d = 1` (`δ = 1 / 4`) to the dense-subset corollary. -/
theorem not_notstronggen_at_degree_one :
    ¬ ∃ K > (0 : ℝ),
      ∀ (F : Type) [Field F] [Fintype F] (P : MvPolynomial (Fin (1 + 1)) F),
        P.totalDegree = 1 → IsNice P → ∀ (X : Fin (1 + 1) → Finset F),
          (∀ k, (1 / 4 : ℝ) * (Fintype.card F : ℝ) ≤ ((X k).card : ℝ)) →
          (Fintype.card F : ℝ) - K ≤ ((evalImage P (fun k ↦ (X k : Set F))).ncard : ℝ) := by
  rintro ⟨K, _, hstrong⟩
  obtain ⟨p, _, hp_gt⟩ := exists_prime_gt_real (2 * K + 5)
  let A : Finset (ZMod p) := primeQuarterInterval p
  have hstep : (1 / 4 : ℝ) * (Fintype.card (ZMod p) : ℝ) ≤ (A.card : ℝ) := by
    rw [ZMod.card]; exact quarter_le_card_primeQuarterInterval p
  have hlow := hstrong (ZMod p) (X 0 + X 1) (totalDegree_add_X_fin2 p) (isNice_add_X_fin2 p)
    ![A, A] (fin2_forall hstep hstep)
  rw [ZMod.card] at hlow
  linarith [ncard_evalImage_primeQuarterInterval_le p]

/-- Quantitative expansion for ternary polynomials
`P(x, y, z) = a x^d + f(y, z) x + g(y, z)` with `f, g` algebraically independent, where `C₀ > 0`
is absolute and `K > 0` depends only on the degree bounds `(dF, dG)` (uniformly in `d`, `F`, `a`,
`f`, `g`, and `X, Y, Z`). -/
theorem exists_const_card_evalImage_sub_le_ternary_higher.{u} :
    ∃ C₀ > (0 : ℝ), ∀ (dF dG : ℕ), ∃ K > (0 : ℝ),
      ∀ (d : ℕ) (F : Type u) [Field F] [Fintype F] (a : F) (f g : MvPolynomial (Fin 2) F),
        AlgebraicIndependent F ![f, g] → f.totalDegree ≤ dF → g.totalDegree ≤ dG →
        ∀ (X Y Z : Finset F),
          C₀ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) ≤ (X.card : ℝ) →
          C₀ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) ≤ (Y.card : ℝ) →
          C₀ * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) ≤ (Z.card : ℝ) →
          |(Fintype.card F : ℝ) -
              ((evalImage (C a * MvPolynomial.X 0 ^ d + rename Fin.succ f * MvPolynomial.X 0 +
                rename Fin.succ g) ![↑X, ↑Y, ↑Z]).ncard : ℝ)| ≤
            K * ((Fintype.card F : ℝ) ^ 3 / ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ))) := by
  refine ⟨1, zero_lt_one, fun dF dG ↦ ?_⟩
  let D : ℕ := max dF dG; let k_mult : ℕ := fiberMultiplicityBound D 2
  let B : ℕ := preimageBadDegreeBound D 2
  set K : ℝ := max (2 * (k_mult : ℝ)) (((2 * B + 1 : ℕ) : ℝ) ^ 3)
  have hk_pos : (0 : ℝ) < (k_mult : ℝ) := Nat.cast_pos.mpr (one_le_fiberMultiplicityBound D 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun d F _ _ a f g hind hf hg X Y Z hX hY hZ ↦ ?_⟩
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow_pos : 0 < q ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hq_pos _
  have hX_pos : 0 < (X.card : ℝ) := lt_of_lt_of_le (by linarith) hX
  have hY_pos : 0 < (Y.card : ℝ) := lt_of_lt_of_le (by linarith) hY
  have hZ_pos : 0 < (Z.card : ℝ) := lt_of_lt_of_le (by linarith) hZ
  have hprod_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by positivity
  let P_ter : MvPolynomial (Fin 3) F :=
    C a * MvPolynomial.X 0 ^ d + rename Fin.succ f * MvPolynomial.X 0 + rename Fin.succ g
  have hcoe_vec : (![(X : Set F), (Y : Set F), (Z : Set F)] : Fin 3 → Set F) =
      fun i ↦ (![X, Y, Z] i : Set F) := funext (fin3_forall rfl rfl rfl)
  let W : Finset F := Finset.univ \ evalImageFinset P_ter ![X, Y, Z]
  rw [show |q - ((evalImage P_ter ![(X : Set F), (Y : Set F), (Z : Set F)]).ncard : ℝ)| =
      (W.card : ℝ) by rw [hcoe_vec]; exact abs_card_sub_ncard_evalImage_eq_card_sdiff P_ter _]
  by_cases hcase : 2 * (B : ℝ) ≤ q ^ ((1 : ℝ) / 3)
  · have hfg_deg : ∀ i : Fin 2, (![f, g] i).totalDegree ≤ D :=
      fin2_forall (hf.trans (le_max_left _ _)) (hg.trans (le_max_right _ _))
    let φ : (Fin 2 → F) → (Fin 2 → F) := fun yz i ↦ eval yz (![f, g] i)
    let V : Finset (Fin 2 → F) := (Fintype.piFinset ![Y, Z]).image φ
    have hdom_nat :=
      prod_card_le_add_card_image_of_algebraicIndependent (n := 2) hind hfg_deg ![Y, Z]
    rw [Fin.prod_univ_two] at hdom_nat
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdom_nat
    have hdom_real :
        (Y.card : ℝ) * (Z.card : ℝ) ≤ (k_mult : ℝ) * (V.card : ℝ) + (B : ℝ) * q := by
      have h := Nat.cast_le (α := ℝ).mpr hdom_nat; push_cast at h; simpa only [pow_one] using h
    have hYZ_ge : 2 * (B : ℝ) * q ≤ (Y.card : ℝ) * (Z.card : ℝ) := by
      have hmul_YZ : q ^ ((2 : ℝ) / 3) * q ^ ((2 : ℝ) / 3) ≤ (Y.card : ℝ) * (Z.card : ℝ) :=
        mul_le_mul (by linarith) (by linarith) hrpow_pos.le (Nat.cast_nonneg _)
      have hpow_eq : q ^ ((1 : ℝ) / 3) * q = q ^ ((2 : ℝ) / 3) * q ^ ((2 : ℝ) / 3) := by
        nth_rw 2 [← Real.rpow_one q]
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_right hcase hq_pos.le).trans (hpow_eq.trans_le hmul_YZ)
    have hYZ_le_V : (Y.card : ℝ) * (Z.card : ℝ) ≤ 2 * (k_mult : ℝ) * (V.card : ℝ) := by linarith
    let toLine : (Fin 2 → F) ↪ AffineLine F :=
      ⟨fun v ↦ AffineLine.nonVertical (v 0) (v 1), fun v₁ v₂ h ↦
        let ⟨h0, h1⟩ := AffineLine.nonVertical.inj h; funext (fin2_forall h0 h1)⟩
    let L_YZ : Finset (AffineLine F) := V.map toLine
    let P_XW : Finset (F × F) := (X ×ˢ W).map (degShearEquiv a d).toEmbedding
    have hinc0 : pointLineIncidences P_XW L_YZ = 0 := by
      rw [pointLineIncidences_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨pt, ℓ⟩ hpℓ hmem
      obtain ⟨hpt, hℓ⟩ := Finset.mem_product.mp hpℓ
      obtain ⟨⟨x, w⟩, hxw, rfl⟩ := Finset.mem_map.mp hpt
      obtain ⟨hx, hw⟩ := Finset.mem_product.mp hxw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hℓ
      obtain ⟨yz, hyz, rfl⟩ := Finset.mem_image.mp hv
      change AffineLine.mem (x, w - a * x ^ d)
        (AffineLine.nonVertical (eval yz f) (eval yz g)) at hmem
      rw [AffineLine.mem_nonVertical] at hmem; dsimp only at hmem
      let u : Fin 3 → F := Fin.cons x yz
      have hu_mem : ∀ i : Fin 3, u i ∈ ![X, Y, Z] i :=
        fin3_forall hx ((Fintype.mem_piFinset.mp hyz) 0) ((Fintype.mem_piFinset.mp hyz) 1)
      have hu_eval : eval u P_ter = w := by
        have hu_succ : u ∘ Fin.succ = yz := by ext j; simp [u]
        simp only [P_ter, map_add, map_mul, map_pow, eval_C, eval_X, eval_rename, hu_succ, u,
          Fin.cons_zero]
        rw [add_assoc, ← hmem]; ring
      exact (Finset.mem_sdiff.mp hw).2 (mem_evalImageFinset_iff.mpr ⟨u, hu_mem, hu_eval⟩)
    have hvinh_nat := card_mul_card_le_of_pointLineIncidences_eq_zero P_XW L_YZ hinc0
    rw [Finset.card_map, Finset.card_product, Finset.card_map] at hvinh_nat
    have hvinh_real : (X.card : ℝ) * (W.card : ℝ) * (V.card : ℝ) ≤ q ^ 3 := by
      have h := Nat.cast_le (α := ℝ).mpr hvinh_nat; push_cast at h; exact h
    rw [← mul_div_assoc, le_div_iff₀ hprod_pos]
    calc (W.card : ℝ) * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ))
        = (X.card : ℝ) * (W.card : ℝ) * ((Y.card : ℝ) * (Z.card : ℝ)) := by ring
      _ ≤ (X.card : ℝ) * (W.card : ℝ) * (2 * (k_mult : ℝ) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hYZ_le_V (by positivity)
      _ = 2 * (k_mult : ℝ) * ((X.card : ℝ) * (W.card : ℝ) * (V.card : ℝ)) := by ring
      _ ≤ 2 * (k_mult : ℝ) * q ^ 3 := mul_le_mul_of_nonneg_left hvinh_real (by positivity)
      _ ≤ K * q ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_pos.le 3)
  · push Not at hcase
    have hroot : q ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) ≤ ((2 * B + 1 : ℕ) : ℝ) := by
      push_cast; linarith [show 2 * (B : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) by push_cast; linarith]
    have hq_le_K : q ≤ K :=
      (le_pow_of_rpow_one_div_le hq_pos.le (by decide) hroot).trans (le_max_right _ _)
    have hXYZ_le : (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) ≤ q ^ 3 :=
      (mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ X))
        (Nat.cast_le.mpr (Finset.card_le_univ Y)) (Nat.cast_nonneg _) hq_pos.le)
        (Nat.cast_le.mpr (Finset.card_le_univ Z)) (Nat.cast_nonneg _)
        (by positivity)).trans_eq (by ring)
    calc (W.card : ℝ) ≤ K * 1 := by linarith [Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ W)]
      _ ≤ K * (q ^ 3 / ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ))) :=
          mul_le_mul_of_nonneg_left ((one_le_div hprod_pos).mpr hXYZ_le) hK_pos.le

private lemma totalDegree_quad_witness (p : ℕ) [Fact p.Prime] :
    (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod p)).totalDegree = 2 := by
  refine le_antisymm ((totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
    ((totalDegree_pow _ _).trans (by simp [totalDegree_X])))) ?_
  have hcoeff : (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod p)).coeff
      (Finsupp.single 2 2) = 1 := by simp [coeff_X_mul', coeff_X_pow]
  have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
  rwa [Finsupp.sum_single_index rfl] at hle

private lemma isNice_quad_witness {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    IsNice (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod p)) := by
  let Q₀ : MvPolynomial (Fin 3) (ZMod p) := X 0 * X 1 + X 2 ^ 2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [← isNice_rename_perm σ]
  have hren : rename σ Q₀ = X 2 * X 1 + X 0 ^ 2 := by
    simp only [Q₀, map_add, map_mul, map_pow, rename_X]
    rw [Equiv.swap_apply_left 0 2, Equiv.swap_apply_right 0 2,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hdeg : (rename σ Q₀).totalDegree = 2 := by
    rw [totalDegree_rename_equiv, totalDegree_quad_witness p]
  let coeff : Fin 2 → MvPolynomial (Fin 2) (ZMod p) := ![X 1, X 0 ^ 2]
  have hdecomp : rename σ Q₀ = C 0 * X (Fin.last 2) ^ 2 +
      ∑ k : Fin 2, rename Fin.castSucc (coeff k) * X (Fin.last 2) ^ (2 - 1 - k.1) := by
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    have hc0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
    have hc1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
    rw [hren, Fin.sum_univ_two, hlast]
    simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, map_zero,
      zero_mul, zero_add, map_pow, rename_X, hc0, hc1]; ring
  have hcoeff_deg : ∀ k : Fin 2, (coeff k).totalDegree ≤ k.1 + 1 :=
    fin2_forall (by simp [coeff, totalDegree_X]) (by
      simp only [coeff, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_one]
      exact (totalDegree_pow (X (0 : Fin 2)) 2).trans (by simp [totalDegree_X]))
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have hJ : jacobianDet coeff ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (![1, 0] : Fin 2 → ZMod p)) h0
    rw [map_zero, jacobianDet_def, Matrix.det_fin_two] at hev
    have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) (ZMod p)) = 0 :=
      pderiv_X_of_ne (by decide)
    have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
      rw [sq, (pderiv _).leibniz, pderiv_X_of_ne (by decide)]; simp
    have hp00 : pderiv (0 : Fin 2) (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod p)) =
        X 0 + X 0 := by rw [sq, (pderiv _).leibniz, pderiv_X_self]; simp
    simp only [jacobiMatrix_apply, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hp01, hp10, hp00, pderiv_X_self, zero_mul, one_mul, zero_sub,
      map_neg, map_add, eval_X, neg_eq_zero] at hev
    exact h2_ne (by simpa only [one_add_one_eq_two] using hev)
  exact isNice_of_jacobianDet_ne_zero (by decide : 1 ≤ 2) hdeg hdecomp hcoeff_deg hJ

private lemma algebraicIndependent_X0_X1 (p : ℕ) [Fact p.Prime] :
    AlgebraicIndependent (ZMod p) (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod p)) := by
  apply algebraicIndependent_of_jacobianDet_ne_zero
  rw [jacobianDet_def, Matrix.det_fin_two]; simp [jacobiMatrix_apply, pderiv_X]

/-- Joint non-vacuity witness for both main expansion theorems over `ZMod 5` and over prime fields
`ZMod p` exceeding any threshold `C₀ > 0`. -/
theorem exists_nonvacuous_maingen_and_conc_witness :
    ((X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)).totalDegree = 2 ∧
      IsNice (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 5)) ∧
      AlgebraicIndependent (ZMod 5) (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (ZMod 5))) ∧
    ∀ {C₀ : ℝ}, 0 < C₀ →
      ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        ∃ (Q : MvPolynomial (Fin 3) (ZMod p)) (f g : MvPolynomial (Fin 2) (ZMod p))
          (X Y Z : Finset (ZMod p)),
          Q.totalDegree = 2 ∧ IsNice Q ∧
          AlgebraicIndependent (ZMod p) ![f, g] ∧ f.totalDegree ≤ 1 ∧ g.totalDegree ≤ 1 ∧
          C₀ * (Fintype.card (ZMod p) : ℝ) ^ ((2 : ℝ) / 3) ≤ (X.card : ℝ) ∧
          C₀ * (Fintype.card (ZMod p) : ℝ) ^ ((2 : ℝ) / 3) ≤ (Y.card : ℝ) ∧
          C₀ * (Fintype.card (ZMod p) : ℝ) ^ ((2 : ℝ) / 3) ≤ (Z.card : ℝ) := by
  refine ⟨⟨totalDegree_quad_witness 5, isNice_quad_witness (by decide),
    algebraicIndependent_X0_X1 5⟩, fun {C₀} hC₀ ↦ ?_⟩
  obtain ⟨p, hp_fact, hp_gt⟩ := exists_prime_gt_real (C₀ ^ 3 + 5)
  have hp5 : 5 ≤ p := by exact_mod_cast (show (5 : ℝ) ≤ p by linarith [pow_pos hC₀ 3])
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_fact.out.pos
  have hC₀_le : C₀ * (p : ℝ) ^ ((2 : ℝ) / 3) ≤ (p : ℝ) := by
    have hroot : C₀ ≤ (p : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) :=
      le_rpow_one_div_of_pow_le hp_pos.le (by decide) (by linarith)
    push_cast at hroot
    exact (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hp_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hp_pos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one])
  refine ⟨p, hp_fact, hp5, X 0 * X 1 + X 2 ^ 2, X 0, X 1, Finset.univ, Finset.univ, Finset.univ,
    totalDegree_quad_witness p, isNice_quad_witness (by omega), algebraicIndependent_X0_X1 p,
    by simp [totalDegree_X], by simp [totalDegree_X], ?_, ?_, ?_⟩ <;>
    simpa [Finset.card_univ, ZMod.card] using hC₀_le

end Papers.arxiv_2403_03732
