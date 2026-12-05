module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Papers.arxiv_2402_06182.Defs

import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Diophantine, Salem Lift, and Pisot--Boyd Lemmas

This module formalizes Section 3 (Lemmas 3.0, 3.1, 3.2, and 3.3) of Toufik Zaïmi,
*On the distances between Pisot numbers generating the same number field* (`arXiv:2402.06182v1`):
- `lemma_3_0_kronecker` and `lemma_3_0_kronecker_of_linearIndependent` (Lemma 3.0): Kronecker's
  inhomogeneous Diophantine approximation theorem with arbitrarily large integer multipliers
  `n > ρ`.
- `lemma_3_1_salem_of_trace` and `lemma_3_1_maximalRealSubfield` (Lemma 3.1): constructing a
  degree-`2d` Salem number `τ` with `β = τ + τ⁻¹` from any degree-`d` Salem trace number `β`,
  and identifying `ℚ(β)` as the maximal totally real subfield of `ℚ(τ)` and the unique totally
  real subfield of degree `d`.
- `lemma_3_2_pisot_boyd_salem` and `lemma_3_2_pisot_boyd_pisot` (Lemma 3.2, Pisot--Boyd):
  `ℚ`-linear independence of `1` and the argument angles `ω_j` of a conjugate-disjoint system of
  non-real conjugates of any Salem or Pisot number.
- `lemma_3_3_salem_pow_trace` and `lemma_3_3_salem_trace_dense` (Lemma 3.3): powers `τ ^ n`
  (`n ≥ 1`) of a Salem number remain Salem numbers of the same degree `2d`, `τ ^ n + (τ ^ n)⁻¹`
  are degree-`d` Salem trace numbers with conjugates `2 * cos (2π n ω_j)`, and these conjugate
  vectors are dense in `[-2, 2] ^ (d - 1)`.

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 3, lines 420--629):
  Lemmas 3.0, 3.1, 3.2 (Pisot--Boyd), and 3.3.
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section Lemma3_0

/-- Equivalence between `ℚ`-linear independence of `Fin.cons (1 : ℝ) ω` and the absence of
nontrivial integer relations `(x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0`. -/
theorem linearIndependent_cons_one_iff {v : ℕ} {ω : Fin v → ℝ} :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ω) ↔
      ∀ x : ℤ × (Fin v → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0 → x = 0 := by
  rw [Fintype.linearIndependent_iff]
  let f : Fin (v + 1) → ℝ := Fin.cons 1 ω
  change (∀ g : Fin (v + 1) → ℚ, ∑ i, g i • f i = 0 → ∀ i, g i = 0) ↔ _
  constructor
  · intro hli x hx
    let g : Fin (v + 1) → ℚ := Fin.cons (x.1 : ℚ) (fun j ↦ (x.2 j : ℚ))
    have hsum : ∑ i : Fin (v + 1), g i • f i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [f, g, Rat.smul_def] using hx
    have hg := hli g hsum
    have hx1 : x.1 = 0 := by
      have h0 := hg 0
      simp only [g, Fin.cons_zero] at h0
      exact_mod_cast h0
    have hx2 : x.2 = 0 := funext fun j ↦ by
      have hj := hg j.succ
      simp only [g, Fin.cons_succ] at hj
      exact_mod_cast hj
    exact Prod.ext hx1 hx2
  · intro hZ g hg
    let D : ℕ := ∏ i : Fin (v + 1), (g i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (g i).den_pos
    let c : Fin (v + 1) → ℤ := fun i ↦ ((D / (g i).den : ℕ) : ℤ) * (g i).num
    have hc_eq (i : Fin (v + 1)) : (c i : ℚ) = (D : ℚ) * g i := by
      have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hDq : (D : ℚ) = ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      dsimp only [c]
      rw [Int.cast_mul, Int.cast_natCast, hDq, mul_assoc, mul_comm ((g i).den : ℚ),
        Rat.mul_den_eq_num]
    have hrel : (c 0 : ℝ) + ∑ j : Fin v, (c j.succ : ℝ) * ω j = 0 := by
      have h1 : (c 0 : ℝ) + ∑ j : Fin v, (c j.succ : ℝ) * ω j =
          ∑ i : Fin (v + 1), ((c i : ℚ) : ℝ) * f i := by
        rw [Fin.sum_univ_succ]; simp [f]
      have h2 : ∑ i : Fin (v + 1), ((c i : ℚ) : ℝ) * f i =
          (D : ℝ) * ∑ i : Fin (v + 1), g i • f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc_eq i, Rat.cast_mul, Rat.cast_natCast, Rat.smul_def, mul_assoc]
      rw [h1, h2, hg, mul_zero]
    have hx0 := hZ (c 0, fun j ↦ c j.succ) hrel
    intro i
    have hci : c i = 0 := Fin.cases (congrArg Prod.fst hx0)
      (fun j ↦ congrFun (congrArg Prod.snd hx0) j) i
    have hDg : (D : ℚ) * g i = 0 := by rw [← hc_eq i, hci, Int.cast_zero]
    exact (mul_eq_zero.mp hDg).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

/-- **Lemma 3.0**: Kronecker's simultaneous Diophantine approximation theorem with an arbitrarily
large positive integer multiplier `n > ρ`. -/
theorem lemma_3_0_kronecker {v : ℕ} {ω : Fin v → ℝ}
    (hω : ∀ x : ℤ × (Fin v → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0 → x = 0)
    (η : Fin v → ℝ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Fin v → ℤ) (n : ℕ), ρ < (n : ℝ) ∧ ∀ j, |(n : ℝ) * ω j - (p j : ℝ) - η j| < ε := by
  have hinf := TauCeti.kronecker_approximation_nat hω η (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ρ
  obtain ⟨n, ⟨p, hp⟩, hnN⟩ := (hinf.sdiff (Set.finite_le_nat N)).nonempty
  refine ⟨p, n, hN.trans (Nat.cast_lt.mpr (Nat.lt_of_not_ge hnN)), fun j ↦ ?_⟩
  rw [mul_comm (n : ℝ) (ω j)]
  exact (hp j).trans_lt (half_lt_self hε)

/-- **Lemma 3.0** (`LinearIndependent` form): Kronecker's simultaneous approximation theorem from
`LinearIndependent ℚ (Fin.cons (1 : ℝ) ω)`. -/
theorem lemma_3_0_kronecker_of_linearIndependent {v : ℕ} {ω : Fin v → ℝ}
    (hω : LinearIndependent ℚ (Fin.cons (1 : ℝ) ω)) (η : Fin v → ℝ) (ρ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (p : Fin v → ℤ) (n : ℕ), ρ < (n : ℝ) ∧ ∀ j, |(n : ℝ) * ω j - (p j : ℝ) - η j| < ε :=
  lemma_3_0_kronecker (linearIndependent_cons_one_iff.mp hω) η ρ hε

end Lemma3_0

section Helpers

private lemma norm_eq_one_of_add_inv_real_Ioo {z : ℂ} (hz : z ≠ 0) (him : (z + z⁻¹).im = 0)
    (hre : |(z + z⁻¹).re| < 2) : z.im ≠ 0 ∧ ‖z‖ = 1 := by
  set y : ℝ := (z + z⁻¹).re
  have hy_eq : z + z⁻¹ = (y : ℂ) := Complex.ext rfl him
  have hquad : z ^ 2 - (y : ℂ) * z + 1 = 0 := by
    calc z ^ 2 - (y : ℂ) * z + 1 = z * (z + z⁻¹ - (y : ℂ)) := by
          rw [mul_sub, mul_add, mul_inv_cancel₀ hz]; ring
      _ = 0 := by rw [hy_eq, sub_self, mul_zero]
  have hzim : z.im ≠ 0 := by
    intro h0
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl h0
    have hzx : z.re ≠ 0 := fun hx0 ↦ hz (by rw [hz_eq, hx0, Complex.ofReal_zero])
    have hyR : z.re + z.re⁻¹ = y := by
      have h1 : (z + z⁻¹).re = z.re + z.re⁻¹ := by conv_lhs => rw [hz_eq]; simp
      exact h1.symm
    have hsq : (z.re + z.re⁻¹) ^ 2 < 4 := by
      have hlt : y ^ 2 < 2 ^ 2 := sq_lt_sq' (abs_lt.mp hre).1 (abs_lt.mp hre).2
      rw [← hyR] at hlt; linarith
    have hge : 4 ≤ (z.re + z.re⁻¹) ^ 2 := by
      have hmul : z.re * z.re⁻¹ = 1 := mul_inv_cancel₀ hzx
      nlinarith [sq_nonneg (z.re - z.re⁻¹)]
    linarith
  have him_quad := congrArg Complex.im hquad
  simp only [sq, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
    Complex.sub_im, Complex.one_im, Complex.zero_im, zero_mul, add_zero] at him_quad
  have hy_val : y = 2 * z.re := by
    have hfac : (2 * z.re - y) * z.im = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hzim]
  have hre_quad := congrArg Complex.re hquad
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.sub_re, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hre_quad
  rw [hy_val] at hre_quad
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; linarith
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg z]
  exact ⟨hzim, hnorm⟩

private lemma card_aroots_minpoly_rat (α : ℝ) (hα : IsIntegral ℚ α) :
    ((minpoly ℚ α).aroots ℂ).toFinset.card = (minpoly ℚ α).natDegree := by
  have hnodup : ((minpoly ℚ α).aroots ℂ).Nodup :=
    nodup_roots (minpoly.irreducible hα).separable.map
  rw [Multiset.toFinset_card_of_nodup hnodup, aroots_def,
    ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), natDegree_map]

private lemma rootSet_minpoly_rat_eq_finset (α : ℝ) :
    (minpoly ℚ α).rootSet ℂ = (((minpoly ℚ α).aroots ℂ).toFinset : Set ℂ) := by
  ext z; simp [rootSet_def]

private lemma aeval_ofReal_complex (x : ℝ) (q : ℚ[X]) :
    aeval (x : ℂ) q = ((aeval x q : ℝ) : ℂ) := by
  simpa using Polynomial.aeval_algebraMap_apply ℂ x q

private lemma exp_two_pi_mul_I_of_norm_one_im_pos {z : ℂ} (hnorm : ‖z‖ = 1) (him : 0 < z.im) :
    z = Complex.exp (2 * Real.pi * Complex.I *
      ((Real.arccos z.re / (2 * Real.pi) : ℝ) : ℂ)) := by
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := (Complex.normSq_eq_norm_sq z).trans (by rw [hnorm, one_pow])
    simpa [Complex.normSq_apply, sq] using h
  have hre_bounds : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp <| by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg z.im]
  have him_eq : z.im = Real.sqrt (1 - z.re ^ 2) := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) him.le]; linarith
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      ((Real.arccos z.re / (2 * Real.pi) : ℝ) : ℂ) =
      ((Real.arccos z.re : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arccos hre_bounds.1 hre_bounds.2, Real.sin_arccos, ← him_eq]
  exact Complex.ext (by simp) (by simp)

private lemma pow_add_inv_eq_two_mul_cos {z : ℂ} {ω : ℝ} (n : ℕ)
    (hz : z = Complex.exp (2 * Real.pi * Complex.I * ω)) :
    z ^ n + (z ^ n)⁻¹ = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) := by
  have hpow : z ^ n = Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ω : ℂ)) := by
    conv_lhs => rw [hz, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hinv : (z ^ n)⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℝ) * ω : ℂ))) := by
    rw [hpow, ← Complex.exp_neg]
  rw [hinv, hpow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  push_cast
  have h1 : (2 * Real.pi * (n : ℂ) * (ω : ℂ)) * Complex.I =
      2 * Real.pi * Complex.I * ((n : ℂ) * (ω : ℂ)) := by ring
  have h2 : -(2 * Real.pi * (n : ℂ) * (ω : ℂ)) * Complex.I =
      -(2 * Real.pi * Complex.I * ((n : ℂ) * (ω : ℂ))) := by ring
  rw [h1, h2]; ring

private lemma exists_ratAlgHom_of_adjoin_eq_top {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {τL : L} (htop : ℚ⟮τL⟯ = ⊤) {w : ℂ}
    (hw : w ∈ (minpoly ℚ τL).aroots ℂ) :
    ∃ σ : L →ₐ[ℚ] ℂ, σ τL = w := by
  let φ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ (Algebra.IsIntegral.isIntegral τL)).symm
      ⟨w, hw⟩
  have hmem : ∀ x : L, x ∈ ℚ⟮τL⟯ := fun x ↦ htop.symm ▸ trivial
  let f : L →+* ℂ :=
    { toFun := fun x ↦ φ ⟨x, hmem x⟩
      map_one' := φ.map_one
      map_mul' := fun x y ↦ φ.map_mul ⟨x, hmem x⟩ ⟨y, hmem y⟩
      map_zero' := φ.map_zero
      map_add' := fun x y ↦ φ.map_add ⟨x, hmem x⟩ ⟨y, hmem y⟩ }
  refine ⟨f.toRatAlgHom, ?_⟩
  exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ _ _

end Helpers

section Lemma3_1

/-- **Lemma 3.1 (existence of a Salem lift)**: every degree-`d` Salem trace number `β` has the
form `β = τ + τ⁻¹` for a Salem number `τ > 1` of degree `2 * d`. -/
theorem lemma_3_1_salem_of_trace {β : ℝ} (hβ : IsSalemTrace β) :
    ∃ τ : ℝ, Real.IsSalem τ ∧ (minpoly ℚ τ).natDegree = 2 * (minpoly ℚ β).natDegree ∧
      β = τ + τ⁻¹ ∧ 1 < τ := by
  rcases hβ with ⟨hβ_int, hβ_gt, hd2, hconj⟩
  set d : ℕ := (minpoly ℚ β).natDegree
  set h : ℤ[X] := minpoly ℤ β
  have hh_mon : h.Monic := minpoly.monic hβ_int
  have hh_deg : h.natDegree = d := hβ_int.natDegree_minpoly_rat_eq.symm
  set P : ℤ[X] := weilLiftPoly 1 d h
  have hP_mon : P.Monic := monic_weilLiftPoly 1 hh_mon hh_deg
  have hP_deg : P.natDegree = 2 * d := natDegree_weilLiftPoly 1 hh_mon hh_deg
  have hP_c0 : P.coeff 0 = 1 := by
    rw [coeff_zero_weilLiftPoly, ← hh_deg, hh_mon.coeff_natDegree]; norm_num
  set s : ℝ := Real.sqrt (β ^ 2 - 4)
  have hs_sq : s ^ 2 = β ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set τ : ℝ := (β + s) / 2
  have hτ_gt : 1 < τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg (β ^ 2 - 4)]
  have hτ_ne : τ ≠ 0 := (zero_lt_one.trans hτ_gt).ne'
  have hτ_inv : τ⁻¹ = (β - s) / 2 := inv_eq_of_mul_eq_one_right <| by
    dsimp only [τ]; nlinarith [hs_sq]
  have hβ_eq : β = τ + τ⁻¹ := by rw [hτ_inv]; dsimp only [τ]; ring
  have hP_aeval : aeval τ P = 0 := by
    rw [aeval_weilLiftPoly 1 d hh_deg.le hτ_ne, Nat.cast_one, one_div, ← hβ_eq,
      minpoly.aeval ℤ β, mul_zero]
  have hτ_int : IsIntegral ℤ τ := ⟨P, hP_mon, by rwa [← aeval_def]⟩
  have hdvd_P : minpoly ℤ τ ∣ P := minpoly.isIntegrallyClosed_dvd hτ_int hP_aeval
  have hconj_τ : ∀ z ∈ (minpoly ℚ τ).rootSet ℂ, z ≠ (τ : ℂ) →
      ‖z‖ ≤ 1 ∧ (z ≠ (τ : ℂ)⁻¹ → ‖z‖ = 1) := by
    intro z hz hne
    have hPz : aeval z P = 0 := by
      rw [hτ_int.rootSet_minpoly_rat_eq] at hz
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_P (aeval_eq_zero_of_mem_rootSet hz)
    have hz_ne : z ≠ 0 := by
      rintro rfl
      have hc0 : (P.coeff 0 : ℂ) = 0 := by simpa [aeval_def, eval₂_at_zero] using hPz
      rw [hP_c0] at hc0; norm_num at hc0
    have haz : aeval (z + z⁻¹) h = 0 := by
      rw [aeval_weilLiftPoly 1 d hh_deg.le hz_ne, Nat.cast_one, one_div] at hPz
      exact (mul_eq_zero.mp hPz).resolve_left (pow_ne_zero d hz_ne)
    have hmem_β : z + z⁻¹ ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [hβ_int.rootSet_minpoly_rat_eq, mem_rootSet_of_ne (minpoly.ne_zero hβ_int)]; exact haz
    by_cases hβz : z + z⁻¹ = (β : ℂ)
    · have hmul : (τ : ℂ) * (τ : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hτ_ne)
      have hfac : (z - (τ : ℂ)) * (z - (τ : ℂ)⁻¹) = 0 := by
        calc (z - (τ : ℂ)) * (z - (τ : ℂ)⁻¹)
            = z ^ 2 - ((τ : ℂ) + (τ : ℂ)⁻¹) * z + (τ : ℂ) * (τ : ℂ)⁻¹ := by ring
          _ = z ^ 2 - (β : ℂ) * z + 1 := by
              rw [hmul, ← Complex.ofReal_inv, ← Complex.ofReal_add, ← hβ_eq]
          _ = z * (z + z⁻¹ - (β : ℂ)) := by rw [mul_sub, mul_add, mul_inv_cancel₀ hz_ne]; ring
          _ = 0 := by rw [hβz, sub_self, mul_zero]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne
      · have hz_inv : z = (τ : ℂ)⁻¹ := sub_eq_zero.mp h2
        refine ⟨?_, fun hne_inv ↦ absurd hz_inv hne_inv⟩
        rw [hz_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans hτ_gt)]
        exact (inv_lt_one_of_one_lt₀ hτ_gt).le
    · obtain ⟨him, hre⟩ := hconj (z + z⁻¹) hmem_β hβz
      have hnorm1 := (norm_eq_one_of_add_inv_real_Ioo hz_ne him hre).2
      exact ⟨hnorm1.le, fun _ ↦ hnorm1⟩
  have hdeg_le : (minpoly ℚ τ).natDegree ≤ 2 * d := by
    rw [hτ_int.natDegree_minpoly_rat_eq, ← hP_deg]
    exact natDegree_le_of_dvd hdvd_P hP_mon.ne_zero
  have hdeg_eq : (minpoly ℚ τ).natDegree = 2 * d := by
    let K : IntermediateField ℚ ℝ := ℚ⟮β⟯
    let L : IntermediateField ℚ ℝ := ℚ⟮τ⟯
    have _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ_int.tower_top
    have _ : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hτ_int.tower_top
    have hKL : K ≤ L := IntermediateField.adjoin_simple_le_iff.mpr <| by
      rw [hβ_eq]; exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ τ)
        (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ τ))
    have hdvd_deg : d ∣ (minpoly ℚ τ).natDegree := by
      have hdvd_fr := IntermediateField.finrank_dvd_of_le_right hKL
      rwa [IntermediateField.adjoin.finrank hβ_int.tower_top,
        IntermediateField.adjoin.finrank hτ_int.tower_top] at hdvd_fr
    have hdeg_pos : 0 < (minpoly ℚ τ).natDegree := minpoly.natDegree_pos hτ_int.tower_top
    by_contra hne_deg
    have hlt_deg : (minpoly ℚ τ).natDegree < 2 * d := lt_of_le_of_ne hdeg_le hne_deg
    obtain ⟨k, hk⟩ := hdvd_deg
    have hk1 : k = 1 := by nlinarith
    have hdeg_d : (minpoly ℚ τ).natDegree = d := by rw [hk, hk1, mul_one]
    have hKL_eq : K = L := IntermediateField.eq_of_le_of_finrank_le hKL <| by
      rw [IntermediateField.adjoin.finrank hτ_int.tower_top,
        IntermediateField.adjoin.finrank hβ_int.tower_top, hdeg_d]
    have hτ_K : τ ∈ K := hKL_eq.symm ▸ IntermediateField.mem_adjoin_simple_self ℚ τ
    have hS_card : 1 < ((minpoly ℚ β).aroots ℂ).toFinset.card := by
      rw [card_aroots_minpoly_rat β hβ_int.tower_top]; omega
    obtain ⟨γ, hγS, hγ_ne⟩ := Finset.exists_mem_ne hS_card (β : ℂ)
    have hγ_mem : γ ∈ (minpoly ℚ β).rootSet ℂ := by rwa [rootSet_minpoly_rat_eq_finset]
    obtain ⟨hγ_im, hγ_re⟩ := hconj γ hγ_mem hγ_ne
    have hγ_aroots : γ ∈ (minpoly ℚ β).aroots ℂ :=
      mem_aroots.mpr ⟨minpoly.ne_zero hβ_int.tower_top, aeval_eq_zero_of_mem_rootSet hγ_mem⟩
    let φ : K →ₐ[ℚ] ℂ :=
      (IntermediateField.algHomAdjoinIntegralEquiv ℚ hβ_int.tower_top).symm ⟨γ, hγ_aroots⟩
    have hφ_gen : φ (IntermediateField.AdjoinSimple.gen ℚ β) = γ :=
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hβ_int.tower_top _
    have hτ_sub : τ ∈ (Algebra.adjoin ℚ {β} : Subalgebra ℚ ℝ) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        hβ_int.tower_top.isAlgebraic]
      exact hτ_K
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hτ_sub
    obtain ⟨q, hq⟩ := hτ_sub
    let tK : K := ⟨τ, hτ_K⟩
    have htK_eq : tK = aeval (IntermediateField.AdjoinSimple.gen ℚ β) q :=
      Subtype.ext (by simpa using hq.symm)
    have hφt_eq : φ tK = aeval γ q := by rw [htK_eq, ← Polynomial.aeval_algHom_apply, hφ_gen]
    have hγ_real : γ = (γ.re : ℂ) := Complex.ext rfl (by simpa using hγ_im)
    have hφt_im : (φ tK).im = 0 := by
      rw [hφt_eq, hγ_real, aeval_ofReal_complex, Complex.ofReal_im]
    have hφt_ne : φ tK ≠ 0 := (map_ne_zero φ).mpr fun h0 ↦ hτ_ne (congrArg Subtype.val h0)
    have htK_sum : tK + tK⁻¹ = IntermediateField.AdjoinSimple.gen ℚ β :=
      Subtype.ext (by simpa [tK] using hβ_eq.symm)
    have hφ_sum : φ tK + (φ tK)⁻¹ = γ := by rw [← map_inv₀ φ, ← map_add φ, htK_sum, hφ_gen]
    have hx_ne : (φ tK).re ≠ 0 := fun h0 ↦ hφt_ne (Complex.ext h0 hφt_im)
    have hx_eq : (φ tK).re + (φ tK).re⁻¹ = γ.re := by
      have h1 : φ tK = ((φ tK).re : ℂ) := Complex.ext rfl hφt_im
      have h2 := congrArg Complex.re hφ_sum
      rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re] at h2; exact h2
    have hsq1 : ((φ tK).re + (φ tK).re⁻¹) ^ 2 < 4 := by
      have hlt : γ.re ^ 2 < 2 ^ 2 := sq_lt_sq' (abs_lt.mp hγ_re).1 (abs_lt.mp hγ_re).2
      rw [← hx_eq] at hlt; linarith
    have hsq2 : 4 ≤ ((φ tK).re + (φ tK).re⁻¹) ^ 2 := by
      have hmul : (φ tK).re * (φ tK).re⁻¹ = 1 := mul_inv_cancel₀ hx_ne
      nlinarith [sq_nonneg ((φ tK).re - (φ tK).re⁻¹)]
    linarith
  have hunit_root : ∃ γ ∈ (minpoly ℚ τ).rootSet ℂ, ‖γ‖ = 1 := by
    let S := ((minpoly ℚ τ).aroots ℂ).toFinset
    have hS_card : 4 ≤ S.card := by
      rw [card_aroots_minpoly_rat τ hτ_int.tower_top, hdeg_eq]; omega
    have hsub_card : ({(τ : ℂ), (τ : ℂ)⁻¹} : Finset ℂ).card ≤ 2 := Finset.card_le_two
    have hnonempty : (S \ {(τ : ℂ), (τ : ℂ)⁻¹}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨γ, hγ⟩ := hnonempty
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
    have hγ_mem : γ ∈ (minpoly ℚ τ).rootSet ℂ := by
      rw [rootSet_minpoly_rat_eq_finset]; exact hγ.1
    exact ⟨γ, hγ_mem, (hconj_τ γ hγ_mem hγ.2.1).2 hγ.2.2⟩
  exact ⟨τ, ⟨hτ_gt, ⟨hτ_int, fun γ hγ hne ↦ (hconj_τ γ hγ hne).1⟩, hunit_root⟩,
    hdeg_eq, hβ_eq, hτ_gt⟩

/-- **Lemma 3.1 (maximal real subfield and uniqueness)**: for `β = τ + τ⁻¹` with
`IsSalemTrace β`, `Real.IsSalem τ`, and `deg τ = 2 * deg β`, the field `ℚ(β)` equals the maximal
real subfield of `ℚ(τ)` and is the unique totally real subfield of `ℚ(τ)` of degree `deg β`. -/
theorem lemma_3_1_maximalRealSubfield {β τ : ℝ} (hβ : IsSalemTrace β) (hτ : Real.IsSalem τ)
    (hsum : β = τ + τ⁻¹) (hdeg : (minpoly ℚ τ).natDegree = 2 * (minpoly ℚ β).natDegree) :
    (∀ x : ℚ⟮τ⟯, (x : ℝ) ∈ (Algebra.adjoin ℚ {β} : Subalgebra ℚ ℝ) ↔
        x ∈ NumberField.maximalRealSubfield ℚ⟮τ⟯) ∧
      (∀ E : Subfield ℚ⟮τ⟯, NumberField.IsTotallyReal E →
        Module.finrank ℚ E = (minpoly ℚ β).natDegree →
        ∀ x : ℚ⟮τ⟯, x ∈ E ↔ (x : ℝ) ∈ (Algebra.adjoin ℚ {β} : Subalgebra ℚ ℝ)) := by
  let L : IntermediateField ℚ ℝ := ℚ⟮τ⟯
  have _ : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional hτ.isIntegral.tower_top
  have _ : Algebra.IsAlgebraic ℚ L := inferInstance
  have hβ_mem_L : β ∈ L := by
    rw [hsum]; exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ τ)
      (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ τ))
  let βL : L := ⟨β, hβ_mem_L⟩
  let K : IntermediateField ℚ L := ℚ⟮βL⟯
  have hK_iff : ∀ x : L, x ∈ K ↔ (x : ℝ) ∈ (Algebra.adjoin ℚ {β} : Subalgebra ℚ ℝ) := by
    intro x
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic βL)]
    constructor
    · intro hx
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
      obtain ⟨q, hq⟩ := hx
      change aeval βL q = x at hq
      have h1 : aeval β q = (x : ℝ) := by
        calc aeval β q = aeval (L.val βL) q := rfl
          _ = L.val (aeval βL q) := Polynomial.aeval_algHom_apply L.val βL q
          _ = L.val x := congrArg L.val hq
      exact ⟨q, h1⟩
    · intro hx
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
      obtain ⟨q, hq⟩ := hx
      change aeval β q = (x : ℝ) at hq
      refine ⟨q, Subtype.ext ?_⟩
      change L.val (aeval βL q) = (x : ℝ)
      rw [← Polynomial.aeval_algHom_apply L.val βL q]
      exact hq
  have hK_minpoly : minpoly ℚ βL = minpoly ℚ β :=
    (minpoly.algHom_eq L.val L.val.injective βL).symm
  have hK_finrank : Module.finrank ℚ K = (minpoly ℚ β).natDegree := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral βL), hK_minpoly]
  have hL_finrank : Module.finrank ℚ L = 2 * (minpoly ℚ β).natDegree := by
    rw [IntermediateField.adjoin.finrank hτ.isIntegral.tower_top, hdeg]
  have hK_totallyReal : NumberField.IsTotallyReal K := by
    refine ⟨fun v ↦ ?_⟩
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    ext x
    have hx_sub : (x : L) ∈ (Algebra.adjoin ℚ {βL} : Subalgebra ℚ L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic βL)]
      exact x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_sub
    obtain ⟨q, hq⟩ := hx_sub
    change aeval βL q = (x : L) at hq
    let βK : K := IntermediateField.AdjoinSimple.gen ℚ βL
    have hcomp_eq : v.embedding.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by ext q; simp
    have hβ_root : v.embedding βK ∈ (minpoly ℚ β).rootSet ℂ := by
      have hminK : minpoly ℚ βK = minpoly ℚ β :=
        (minpoly.algHom_eq K.val K.val.injective βK).symm.trans hK_minpoly
      have heval : aeval (v.embedding βK) (minpoly ℚ β) = 0 := by
        rw [← hminK, aeval_def, ← hcomp_eq, ← Polynomial.hom_eval₂, ← aeval_def,
          minpoly.aeval ℚ βK, map_zero]
      exact (mem_rootSet_of_ne (minpoly.ne_zero hβ.1.tower_top)).mpr heval
    have him : (v.embedding βK).im = 0 := by
      by_cases heq : v.embedding βK = (β : ℂ)
      · simp [heq]
      · exact (hβ.2.2.2 _ hβ_root heq).1
    have hx_eq_K : x = aeval βK q := K.val.injective <| by
      change (x : L) = K.val (aeval βK q)
      rw [← Polynomial.aeval_algHom_apply K.val βK q]
      exact hq.symm
    have hvx : v.embedding x = aeval (v.embedding βK) q := by
      rw [hx_eq_K, aeval_def, aeval_def, Polynomial.hom_eval₂, hcomp_eq]
    have him_x : (v.embedding x).im = 0 := by
      have hreal : v.embedding βK = ((v.embedding βK).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      rw [hvx, hreal, aeval_ofReal_complex, Complex.ofReal_im]
    change starRingEnd ℂ (v.embedding x) = v.embedding x
    rw [Complex.conj_eq_iff_im]; exact him_x
  let Ksub : Subfield L := K.toSubfield
  have _ : NumberField.IsTotallyReal Ksub := hK_totallyReal
  let maxIF : IntermediateField ℚ L :=
    (NumberField.maximalRealSubfield L).toIntermediateField fun q ↦ by
      rw [NumberField.mem_maximalRealSubfield_iff]; intro φ; simp
  have hK_le_maxIF : K ≤ maxIF := NumberField.IsTotallyReal.le_maximalRealSubfield Ksub
  have hdvd_max : Module.finrank ℚ K ∣ Module.finrank ℚ maxIF :=
    IntermediateField.finrank_dvd_of_le_right hK_le_maxIF
  have hmax_ne_top : NumberField.maximalRealSubfield L ≠ ⊤ := by
    intro htop
    obtain ⟨γ, hγ_root, hγ_norm⟩ := hτ.exists_norm_eq_one
    have hγ_im : γ.im ≠ 0 := by
      intro him
      have hre_sq : γ.re ^ 2 = 1 := by
        have h1 : γ.re ^ 2 + γ.im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using
            (Complex.normSq_eq_norm_sq γ).trans (by rw [hγ_norm, one_pow])
        nlinarith [him]
      rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
      · exact hτ.ne_of_mem_rootSet_minpoly_of_le_one hγ_root (q := 1) (by norm_num)
          (Complex.ext (by simpa using h1) (by simpa using him))
      · exact hτ.ne_of_mem_rootSet_minpoly_of_le_one hγ_root (q := -1) (by norm_num)
          (Complex.ext (by simpa using hm1) (by simpa using him))
    let τL : L := IntermediateField.AdjoinSimple.gen ℚ τ
    let φ : L →ₐ[ℚ] ℂ :=
      (IntermediateField.algHomAdjoinIntegralEquiv ℚ hτ.isIntegral.tower_top).symm
        ⟨γ, by simpa [rootSet_def] using hγ_root⟩
    have hφτ : φ τL = γ :=
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hτ.isIntegral.tower_top _
    have hmem : τL ∈ NumberField.maximalRealSubfield L := htop.symm ▸ trivial
    have hconj := (NumberField.mem_maximalRealSubfield_iff τL).mp hmem φ.toRingHom
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφτ, RCLike.star_def,
      Complex.conj_eq_iff_im] at hconj
    exact hγ_im hconj
  have hmaxIF_lt : Module.finrank ℚ maxIF < Module.finrank ℚ L := by
    by_contra! hge
    have hmax_top : maxIF = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
      rw [IntermediateField.finrank_top']; exact hge
    apply hmax_ne_top
    ext x
    change x ∈ maxIF ↔ x ∈ (⊤ : Subfield L)
    rw [hmax_top]; simp
  have hmaxIF_finrank : Module.finrank ℚ maxIF = (minpoly ℚ β).natDegree := by
    obtain ⟨k, hk⟩ := hdvd_max
    rw [hK_finrank] at hk
    have hpos_d : 0 < (minpoly ℚ β).natDegree := minpoly.natDegree_pos hβ.1.tower_top
    have hpos_m : 0 < Module.finrank ℚ maxIF := Module.finrank_pos
    have hk_lt : k < 2 := by nlinarith [hL_finrank, hmaxIF_lt]
    have hk_pos : 0 < k := by nlinarith
    have hk1 : k = 1 := by omega
    rw [hk, hk1, mul_one]
  have hK_eq_maxIF : K = maxIF :=
    IntermediateField.eq_of_le_of_finrank_le hK_le_maxIF <| by rw [hmaxIF_finrank, hK_finrank]
  have hpart1 : ∀ x : L, (x : ℝ) ∈ (Algebra.adjoin ℚ {β} : Subalgebra ℚ ℝ) ↔
      x ∈ NumberField.maximalRealSubfield L := fun x ↦ by
    rw [← hK_iff x, hK_eq_maxIF]; rfl
  refine ⟨hpart1, fun E hE_tr hE_fr x ↦ ?_⟩
  let _ : NumberField.IsTotallyReal E := hE_tr
  let EIF : IntermediateField ℚ L :=
    E.toIntermediateField fun q ↦ by
      change algebraMap ℚ L q ∈ E
      rw [eq_ratCast, Rat.cast_def]
      exact div_mem (intCast_mem E _) (natCast_mem E _)
  have hE_eq_maxIF : EIF = maxIF :=
    IntermediateField.eq_of_le_of_finrank_le (NumberField.IsTotallyReal.le_maximalRealSubfield E)
      (by change Module.finrank ℚ maxIF ≤ Module.finrank ℚ E; rw [hmaxIF_finrank]; exact hE_fr.ge)
  have hx_iff : x ∈ E ↔ x ∈ NumberField.maximalRealSubfield L := by
    change x ∈ EIF ↔ x ∈ maxIF; rw [hE_eq_maxIF]
  exact hx_iff.trans (hpart1 x).symm

/-- Uniqueness corollary of Lemma 3.1: every totally real subfield `E` of `ℚ⟮τ⟯` with degree equal
to `(minpoly ℚ β).natDegree` equals `NumberField.maximalRealSubfield ℚ⟮τ⟯`. -/
theorem lemma_3_1_unique_totallyReal_subfield {β τ : ℝ} (hβ : IsSalemTrace β)
    (hτ : Real.IsSalem τ) (hsum : β = τ + τ⁻¹)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * (minpoly ℚ β).natDegree) (E : Subfield ℚ⟮τ⟯)
    (hE : NumberField.IsTotallyReal E) (hE_deg : Module.finrank ℚ E = (minpoly ℚ β).natDegree) :
    E = NumberField.maximalRealSubfield ℚ⟮τ⟯ := by
  have hmain := lemma_3_1_maximalRealSubfield hβ hτ hsum hdeg
  ext x
  exact (hmain.2 E hE hE_deg x).trans (hmain.1 x)

end Lemma3_1

section Lemma3_2

private lemma prod_norm_rootSet_minpoly_ge_one {α : ℝ} (hα_gt : 1 < α) (hα_int : IsIntegral ℤ α) :
    1 ≤ ∏ γ ∈ ((minpoly ℚ α).aroots ℂ).toFinset, ‖γ‖ := by
  let S := ((minpoly ℚ α).aroots ℂ).toFinset
  have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hα_int.tower_top
  have hsplit : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmon_C : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic hα_int.tower_top).map (algebraMap ℚ ℂ)
  have hnodup : ((minpoly ℚ α).aroots ℂ).Nodup := nodup_roots hirr.separable.map
  have hS_prod : ∏ γ ∈ S, γ = ((minpoly ℚ α).aroots ℂ).prod := by
    change S.prod id = _
    rw [← S.prod_val, Multiset.toFinset_val, hnodup.dedup]
  have hcoeff0 : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0 =
      (-1) ^ ((minpoly ℚ α).map (algebraMap ℚ ℂ)).natDegree * ∏ γ ∈ S, γ := by
    rw [hsplit.coeff_zero_eq_prod_roots_of_monic hmon_C, ← aroots_def, hS_prod]
  have hc0_int : ((minpoly ℤ α).coeff 0 : ℂ) = ((minpoly ℚ α).map (algebraMap ℚ ℂ)).coeff 0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int, coeff_map, coeff_map]; simp
  have hc0_ne : (minpoly ℤ α).coeff 0 ≠ 0 := by
    intro h0
    have hev0 : aeval (0 : ℝ) (minpoly ℚ α) = 0 := by
      rw [aeval_def, eval₂_at_zero, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int,
        coeff_map, h0, map_zero, map_zero]
    have hX : minpoly ℚ α = X :=
      (minpoly.eq_of_irreducible_of_monic hirr hev0 (minpoly.monic hα_int.tower_top)).trans
        (minpoly.zero ℚ ℝ)
    have hα0 : α = 0 := by simpa [hX] using minpoly.aeval ℚ α
    linarith
  have h1_le : (1 : ℝ) ≤ |((minpoly ℤ α).coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0_ne
  have hnorm_eq : |((minpoly ℤ α).coeff 0 : ℝ)| = ∏ γ ∈ S, ‖γ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast, hc0_int, hcoeff0,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  exact h1_le.trans_eq hnorm_eq

private lemma pisot_boyd_common {v : ℕ} {α : ℝ} {z : Fin v → ℂ} {ω : Fin v → ℝ}
    (hα_gt : 1 < α) (hα_int : IsIntegral ℤ α)
    (hconj_le : ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ ≠ (α : ℂ) → ‖γ‖ ≤ 1)
    (hconj_strict : (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ ≠ (α : ℂ) → ‖γ‖ < 1) ∨
      (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ.im ≠ 0 → ‖γ‖ = 1))
    (hz_mem : ∀ j, z j ∈ (minpoly ℚ α).rootSet ℂ) (hz_inj : Function.Injective z)
    (hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j))
    (hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    ∀ x : ℤ × (Fin v → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0 → x = 0 := by
  intro x hx
  by_cases hx2 : x.2 = 0
  · exact Prod.ext (by exact_mod_cast (by simpa [hx2] using hx : (x.1 : ℝ) = 0)) hx2
  exfalso
  obtain ⟨j_pos, hj_pos_ne⟩ := Function.ne_iff.mp hx2
  have _ : Nonempty (Fin v) := ⟨j_pos⟩
  let n : Fin v → ℕ := fun j ↦ (x.2 j).natAbs
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  have hn_pos : 0 < n j₀ :=
    lt_of_lt_of_le (Int.natAbs_pos.mpr hj_pos_ne) (hj₀_max j_pos (Finset.mem_univ j_pos))
  let z' : Fin v → ℂ := fun j ↦ if 0 ≤ x.2 j then z j else starRingEnd ℂ (z j)
  let ω' : Fin v → ℝ := fun j ↦ if 0 ≤ x.2 j then ω j else -ω j
  have hz'_mem : ∀ j, z' j ∈ (minpoly ℚ α).rootSet ℂ := fun j ↦ by
    dsimp only [z']; split_ifs; exacts [hz_mem j, starRingEnd_mem_rootSet_minpoly (hz_mem j)]
  have hz'_inj : Function.Injective z' := fun i j hij ↦ by
    dsimp only [z'] at hij
    split_ifs at hij
    · exact hz_inj hij
    · exact absurd hij (hz_conj i j)
    · exact absurd hij.symm (hz_conj j i)
    · exact hz_inj ((starRingEnd ℂ).injective hij)
  have hz'_conj : ∀ i j, z' i ≠ starRingEnd ℂ (z' j) := fun i j hij ↦ by
    dsimp only [z'] at hij
    split_ifs at hij with hi hj hj
    · exact hz_conj i j hij
    · rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at hij
      obtain rfl := hz_inj hij; exact hj hi
    · have hij' := congrArg (starRingEnd ℂ) hij
      simp only [Complex.conj_conj] at hij'
      obtain rfl := hz_inj hij'; exact hi hj
    · rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at hij
      exact hz_conj j i hij.symm
  have hz'_im : ∀ j, (z' j).im ≠ 0 := fun j him ↦
    hz'_conj j j (Complex.conj_eq_iff_im.mpr him).symm
  have hz'_polar : ∀ j, z' j = (‖z' j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω' j) := by
    intro j; dsimp only [z', ω']; split_ifs
    · exact hz_polar j
    · conv_lhs => rw [hz_polar j]
      rw [map_mul, Complex.conj_ofReal, Complex.norm_conj, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  have hsum_rel : ∑ j : Fin v, (n j : ℝ) * ω' j = -(x.1 : ℝ) := by
    have hterm : ∀ j, (n j : ℝ) * ω' j = (x.2 j : ℝ) * ω j := fun j ↦ by
      dsimp only [n, ω']; split_ifs with hj
      · have : ((x.2 j).natAbs : ℝ) = (x.2 j : ℝ) := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
            abs_of_nonneg (Int.cast_nonneg hj)]
        rw [this]
      · have hj_lt : x.2 j < 0 := lt_of_not_ge hj
        have : ((x.2 j).natAbs : ℝ) = -(x.2 j : ℝ) := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
            abs_of_neg (Int.cast_lt_zero.mpr hj_lt)]
        rw [this]; ring
    simp_rw [hterm]; linarith [hx]
  have hprod_eq : ∏ j : Fin v, z' j ^ n j = ∏ j : Fin v, starRingEnd ℂ (z' j) ^ n j := by
    have hL : ∏ j : Fin v, z' j ^ n j =
        (∏ j : Fin v, (‖z' j‖ : ℂ) ^ n j) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin v, ((n j : ℝ) * ω' j : ℂ)) := by
      have hterm (j : Fin v) : z' j ^ n j =
          (‖z' j‖ : ℂ) ^ n j *
            Complex.exp (2 * Real.pi * Complex.I * ((n j : ℝ) * ω' j : ℂ)) := by
        conv_lhs => rw [hz'_polar j, mul_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      rw [Finset.mul_sum]
    have hsumC : ∑ j : Fin v, ((n j : ℝ) * ω' j : ℂ) = ((-x.1 : ℤ) : ℂ) := by
      simpa [map_sum, map_mul, map_neg] using congrArg (Complex.ofRealHom : ℝ →+* ℂ) hsum_rel
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-x.1 : ℤ) : ℂ)) = 1 := by
      rw [mul_comm (2 * Real.pi * Complex.I)]; exact Complex.exp_int_mul_two_pi_mul_I (-x.1)
    have hreal : ∏ j : Fin v, z' j ^ n j = ∏ j : Fin v, (‖z' j‖ : ℂ) ^ n j := by
      rw [hL, hsumC, hexp, mul_one]
    have hconj_prod : starRingEnd ℂ (∏ j : Fin v, z' j ^ n j) = ∏ j : Fin v, z' j ^ n j := by
      rw [hreal]; simp [map_prod, map_pow]
    calc ∏ j : Fin v, z' j ^ n j = starRingEnd ℂ (∏ j : Fin v, z' j ^ n j) := hconj_prod.symm
      _ = ∏ j : Fin v, starRingEnd ℂ (z' j) ^ n j := by simp [map_prod, map_pow]
  let P := minpoly ℚ α
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have _ : IsSplittingField ℚ E P := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits _)
  have _ : Normal ℚ E := Normal.of_isSplittingField P
  let u : Fin v → E := fun j ↦ ⟨z' j, IntermediateField.subset_adjoin _ _ (hz'_mem j)⟩
  let w : Fin v → E := fun j ↦
    ⟨starRingEnd ℂ (z' j), IntermediateField.subset_adjoin _ _
      (starRingEnd_mem_rootSet_minpoly (hz'_mem j))⟩
  let αE : E := ⟨(α : ℂ), IntermediateField.subset_adjoin _ _
    (ofReal_mem_rootSet_minpoly hα_int.tower_top.isAlgebraic)⟩
  have hmin_αE : minpoly ℚ αE = P :=
    (minpoly.algHom_eq E.val E.val.injective αE).symm.trans (minpoly_rat_ofReal α)
  have hαE_alg : IsAlgebraic ℚ αE :=
    ⟨P, minpoly.ne_zero hα_int.tower_top, by rw [← hmin_αE, minpoly.aeval]⟩
  have hE_root (q : E) (hq : (q : ℂ) ∈ P.rootSet ℂ) : aeval q P = 0 := E.val.injective <| by
    change E.val (aeval q P) = E.val 0
    rw [← Polynomial.aeval_algHom_apply E.val q P, map_zero]
    exact aeval_eq_zero_of_mem_rootSet hq
  have hu0_root : aeval (u j₀) (minpoly ℚ αE) = 0 := hmin_αE ▸ hE_root (u j₀) (hz'_mem j₀)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root hαE_alg hu0_root
  let a : Fin v → ℂ := fun j ↦ (σ (u j) : ℂ)
  let b : Fin v → ℂ := fun j ↦ (σ (w j) : ℂ)
  have hσ_mem (q : E) (hq : (q : ℂ) ∈ P.rootSet ℂ) : (σ q : ℂ) ∈ P.rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hα_int.tower_top)]
    have hσ_ev : aeval (σ q) P = 0 := by
      change aeval (σ.toAlgHom q) P = 0
      rw [Polynomial.aeval_algHom_apply, hE_root q hq, map_zero]
    change aeval (E.val (σ q)) P = 0
    rw [Polynomial.aeval_algHom_apply E.val, hσ_ev, map_zero]
  have ha_mem (j : Fin v) : a j ∈ P.rootSet ℂ := hσ_mem (u j) (hz'_mem j)
  have hb_mem (j : Fin v) : b j ∈ P.rootSet ℂ :=
    hσ_mem (w j) (starRingEnd_mem_rootSet_minpoly (hz'_mem j))
  have ha_j0 : a j₀ = (α : ℂ) := congrArg (E.val : E → ℂ) hσ
  have ha_inj : Function.Injective a := fun i j hij ↦
    hz'_inj (congrArg Subtype.val (σ.injective (Subtype.ext hij)))
  have ha_ne : ∀ j, j ≠ j₀ → a j ≠ (α : ℂ) := fun j hj heq ↦
    hj (ha_inj (heq.trans ha_j0.symm))
  have hb_ne : ∀ j, b j ≠ (α : ℂ) := fun j heq ↦
    hz'_conj j₀ j (congrArg Subtype.val (σ.injective (Subtype.ext (heq.trans ha_j0.symm)))).symm
  have hnorm_eq : ∏ j : Fin v, ‖a j‖ ^ n j = ∏ j : Fin v, ‖b j‖ ^ n j := by
    have hprod_E : ∏ j : Fin v, u j ^ n j = ∏ j : Fin v, w j ^ n j :=
      Subtype.ext (by simpa [u, w] using hprod_eq)
    have h := congrArg (fun t : E ↦ ‖(σ t : ℂ)‖) hprod_E
    simpa [a, b, map_prod, map_pow, norm_prod, norm_pow] using h
  have hprod_a_ge : 1 ≤ ∏ j : Fin v, ‖a j‖ := by
    let S := (P.aroots ℂ).toFinset
    let T := Finset.univ.image a
    have hTS : T ⊆ S := fun γ hγ ↦ by
      rcases Finset.mem_image.mp hγ with ⟨j, _, rfl⟩
      have hj := ha_mem j; rwa [rootSet_minpoly_rat_eq_finset] at hj
    have hT_prod : ∏ γ ∈ T, ‖γ‖ = ∏ j : Fin v, ‖a j‖ :=
      Finset.prod_image fun _ _ _ _ hij ↦ ha_inj hij
    have hrest_le : ∏ γ ∈ S \ T, ‖γ‖ ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun γ hγ ↦ ?_
      rw [Finset.mem_sdiff] at hγ
      have hγ_mem : γ ∈ P.rootSet ℂ := by rw [rootSet_minpoly_rat_eq_finset]; exact hγ.1
      have hγ_ne : γ ≠ (α : ℂ) := fun rfl_γ ↦ hγ.2 <| Finset.mem_image.mpr
        ⟨j₀, Finset.mem_univ j₀, ha_j0.trans rfl_γ.symm⟩
      exact hconj_le γ hγ_mem hγ_ne
    have hS_split : ∏ γ ∈ S, ‖γ‖ = (∏ γ ∈ T, ‖γ‖) * ∏ γ ∈ S \ T, ‖γ‖ := by
      rw [mul_comm, ← Finset.prod_sdiff hTS]
    have hge1 := prod_norm_rootSet_minpoly_ge_one hα_gt hα_int
    have hT_nn : 0 ≤ ∏ γ ∈ T, ‖γ‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [hS_split, hT_prod]
  have hLHS_ge : 1 ≤ ∏ j : Fin v, ‖a j‖ ^ n j := by
    have hpow1 : 1 ≤ (∏ j : Fin v, ‖a j‖) ^ n j₀ := one_le_pow₀ hprod_a_ge
    rw [← Finset.prod_pow] at hpow1
    refine hpow1.trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_)
    by_cases hj : j = j₀
    · subst hj; rfl
    · exact pow_le_pow_of_le_one (norm_nonneg _) (hconj_le (a j) (ha_mem j) (ha_ne j hj))
        (hj₀_max j (Finset.mem_univ j))
  have hbj0_lt : ‖b j₀‖ < 1 := by
    rcases hconj_strict with hPisot | hSalem
    · exact hPisot (b j₀) (hb_mem j₀) (hb_ne j₀)
    · have hnorm1 : ‖z' j₀‖ = 1 := hSalem (z' j₀) (hz'_mem j₀) (hz'_im j₀)
      have hprod1 : z' j₀ * starRingEnd ℂ (z' j₀) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one]
      have hC1 : a j₀ * b j₀ = 1 := by
        have h := congrArg (fun t : E ↦ (σ t : ℂ)) (Subtype.ext hprod1 : u j₀ * w j₀ = 1)
        simpa [a, b, map_mul] using h
      rw [ha_j0] at hC1
      rw [(inv_eq_of_mul_eq_one_right hC1).symm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hα_gt)]
      exact inv_lt_one_of_one_lt₀ hα_gt
  have hRHS_lt : ∏ j : Fin v, ‖b j‖ ^ n j < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖b j‖ ^ n j) (Finset.mem_univ j₀)]
    have h1 : ‖b j₀‖ ^ n j₀ < 1 := pow_lt_one₀ (norm_nonneg _) hbj0_lt hn_pos.ne'
    have h2 : ∏ j ∈ Finset.univ.erase j₀, ‖b j‖ ^ n j ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦
        pow_le_one₀ (norm_nonneg _) (hconj_le (b j) (hb_mem j) (hb_ne j))
    have h1_nn : 0 ≤ ‖b j₀‖ ^ n j₀ := pow_nonneg (norm_nonneg _) _
    have h2_nn : 0 ≤ ∏ j ∈ Finset.univ.erase j₀, ‖b j‖ ^ n j :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
    nlinarith
  linarith

/-- **Lemma 3.2 (Pisot--Boyd, Salem case)**: if `z : Fin v → ℂ` is a conjugate-disjoint family
of non-real conjugates of a Salem number `α` with `z j = ‖z j‖ * exp (2π i ω j)`, then `1` and
`ω` satisfy no nontrivial `ℤ`-linear relation. -/
theorem lemma_3_2_pisot_boyd_salem {v : ℕ} {α : ℝ} {z : Fin v → ℂ} {ω : Fin v → ℝ}
    (hα : Real.IsSalem α) (hz_mem : ∀ j, z j ∈ (minpoly ℚ α).rootSet ℂ)
    (hz_inj : Function.Injective z) (hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j))
    (hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    ∀ x : ℤ × (Fin v → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0 → x = 0 := by
  refine pisot_boyd_common hα.one_lt hα.isIntegral (fun _ ↦ hα.norm_le_one)
    (Or.inr fun γ hγ him ↦ ?_) hz_mem hz_inj hz_conj hz_polar
  have hne1 : γ ≠ (α : ℂ) := fun h ↦ him (by rw [h, Complex.ofReal_im])
  have hne2 : γ ≠ (α : ℂ)⁻¹ := fun h ↦ him (by rw [h, ← Complex.ofReal_inv, Complex.ofReal_im])
  exact le_antisymm (hα.norm_le_one hγ hne1)
    (hα.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hγ hne2)

/-- **Lemma 3.2 (Pisot--Boyd, Salem case, `LinearIndependent` form)**. -/
theorem lemma_3_2_pisot_boyd_salem_linearIndependent {v : ℕ} {α : ℝ} {z : Fin v → ℂ}
    {ω : Fin v → ℝ} (hα : Real.IsSalem α) (hz_mem : ∀ j, z j ∈ (minpoly ℚ α).rootSet ℂ)
    (hz_inj : Function.Injective z) (hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j))
    (hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ω) :=
  linearIndependent_cons_one_iff.mpr
    (lemma_3_2_pisot_boyd_salem hα hz_mem hz_inj hz_conj hz_polar)

/-- **Lemma 3.2 (Pisot--Boyd, Pisot case)**: if `z : Fin v → ℂ` is a conjugate-disjoint family
of non-real conjugates of a Pisot number `α` with `z j = ‖z j‖ * exp (2π i ω j)`, then `1` and
`ω` satisfy no nontrivial `ℤ`-linear relation. -/
theorem lemma_3_2_pisot_boyd_pisot {v : ℕ} {α : ℝ} {z : Fin v → ℂ} {ω : Fin v → ℝ}
    (hα : TauCeti.IsPisot α) (hz_mem : ∀ j, z j ∈ (minpoly ℚ α).rootSet ℂ)
    (hz_inj : Function.Injective z) (hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j))
    (hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    ∀ x : ℤ × (Fin v → ℤ), (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * ω j = 0 → x = 0 := by
  rw [TauCeti.isPisot_iff_rootSet_minpoly_rat] at hα
  exact pisot_boyd_common hα.1 hα.2.1 (fun _ hγ hne ↦ (hα.2.2 _ hγ hne).le) (Or.inl hα.2.2)
    hz_mem hz_inj hz_conj hz_polar

/-- **Lemma 3.2 (Pisot--Boyd, Pisot case, `LinearIndependent` form)**. -/
theorem lemma_3_2_pisot_boyd_pisot_linearIndependent {v : ℕ} {α : ℝ} {z : Fin v → ℂ}
    {ω : Fin v → ℝ} (hα : TauCeti.IsPisot α) (hz_mem : ∀ j, z j ∈ (minpoly ℚ α).rootSet ℂ)
    (hz_inj : Function.Injective z) (hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j))
    (hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ω) :=
  linearIndependent_cons_one_iff.mpr
    (lemma_3_2_pisot_boyd_pisot hα hz_mem hz_inj hz_conj hz_polar)

end Lemma3_2

section Lemma3_3

private lemma salem_root_im_ne_zero_and_norm_one {τ : ℝ} (hτ : Real.IsSalem τ) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ τ).rootSet ℂ) (hne1 : γ ≠ (τ : ℂ)) (hne2 : γ ≠ (τ : ℂ)⁻¹) :
    γ.im ≠ 0 ∧ ‖γ‖ = 1 := by
  have hnorm : ‖γ‖ = 1 :=
    le_antisymm (hτ.norm_le_one hγ hne1) (hτ.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv hγ hne2)
  refine ⟨fun him ↦ ?_, hnorm⟩
  have hre_sq : γ.re ^ 2 = 1 := by
    have h1 : γ.re ^ 2 + γ.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using
        (Complex.normSq_eq_norm_sq γ).trans (by rw [hnorm, one_pow])
    nlinarith [him]
  rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
  · exact hτ.ne_of_mem_rootSet_minpoly_of_le_one hγ (q := 1) (by norm_num)
      (Complex.ext (by simpa using h1) (by simpa using him))
  · exact hτ.ne_of_mem_rootSet_minpoly_of_le_one hγ (q := -1) (by norm_num)
      (Complex.ext (by simpa using hm1) (by simpa using him))

private lemma salem_upperHalfPlane_finset_decomp {τ : ℝ} {d : ℕ} (hτ : Real.IsSalem τ)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * d) :
    let S := ((minpoly ℚ τ).aroots ℂ).toFinset
    let Spos := S.filter fun γ : ℂ ↦ 0 < γ.im
    let Sneg := S.filter fun γ : ℂ ↦ γ.im < 0
    Sneg = Spos.image (starRingEnd ℂ) ∧
      S = insert (τ : ℂ) (insert (τ : ℂ)⁻¹ (Spos ∪ Sneg)) ∧ Spos.card = d - 1 := by
  intro S Spos Sneg
  have hS_card : S.card = 2 * d := by
    rw [card_aroots_minpoly_rat τ hτ.isIntegral.tower_top, hdeg]
  have hd2 : 2 ≤ d := by have := hτ.four_le_natDegree_minpoly; omega
  have hSneg_eq : Sneg = Spos.image (starRingEnd ℂ) := by
    ext γ
    simp only [Sneg, Spos, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hγS, hγ_im⟩
      refine ⟨starRingEnd ℂ γ, ⟨?_, by simpa using neg_pos.mpr hγ_im⟩, Complex.conj_conj γ⟩
      have hγ_mem : γ ∈ (minpoly ℚ τ).rootSet ℂ := by rwa [rootSet_minpoly_rat_eq_finset]
      have h_mem := starRingEnd_mem_rootSet_minpoly hγ_mem
      rwa [rootSet_minpoly_rat_eq_finset] at h_mem
    · rintro ⟨w, ⟨hwS, hw_im⟩, rfl⟩
      refine ⟨?_, by simpa using hw_im⟩
      have hw_mem : w ∈ (minpoly ℚ τ).rootSet ℂ := by rwa [rootSet_minpoly_rat_eq_finset]
      have h_mem := starRingEnd_mem_rootSet_minpoly hw_mem
      rwa [rootSet_minpoly_rat_eq_finset] at h_mem
  have hSneg_card : Sneg.card = Spos.card := by
    rw [hSneg_eq]; exact Finset.card_image_of_injective Spos (starRingEnd ℂ).injective
  have hτ_mem : (τ : ℂ) ∈ S := by
    rw [← Finset.mem_coe, ← rootSet_minpoly_rat_eq_finset]
    exact ofReal_mem_rootSet_minpoly hτ.isIntegral.tower_top.isAlgebraic
  have hτinv_mem : (τ : ℂ)⁻¹ ∈ S := by
    rw [← Finset.mem_coe, ← rootSet_minpoly_rat_eq_finset]
    exact hτ.inv_mem_rootSet_minpoly
      (ofReal_mem_rootSet_minpoly hτ.isIntegral.tower_top.isAlgebraic)
  have hτ_ne_inv : (τ : ℂ) ≠ (τ : ℂ)⁻¹ := fun h ↦ by
    have hR : τ = τ⁻¹ := Complex.ofReal_injective (by simpa using h)
    linarith [hτ.one_lt, inv_lt_one_of_one_lt₀ hτ.one_lt]
  have hdisj_pn : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; linarith
  have hS_eq : S = insert (τ : ℂ) (insert (τ : ℂ)⁻¹ (Spos ∪ Sneg)) := by
    ext γ
    simp only [Finset.mem_insert, Finset.mem_union, Spos, Sneg, Finset.mem_filter]
    constructor
    · intro hγS
      by_cases h1 : γ = (τ : ℂ)
      · exact Or.inl h1
      · by_cases h2 : γ = (τ : ℂ)⁻¹
        · exact Or.inr (Or.inl h2)
        · have hγ_mem : γ ∈ (minpoly ℚ τ).rootSet ℂ := by rwa [rootSet_minpoly_rat_eq_finset]
          rcases lt_or_gt_of_ne (salem_root_im_ne_zero_and_norm_one hτ hγ_mem h1 h2).1 with
            hlt | hgt
          · exact Or.inr (Or.inr (Or.inr ⟨hγS, hlt⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hγS, hgt⟩))
    · rintro (rfl | rfl | ⟨hγS, _⟩ | ⟨hγS, _⟩) <;> assumption
  have hS_card_eq : S.card = 2 + 2 * Spos.card := by
    rw [hS_eq, Finset.card_insert_of_notMem (by simp [hτ_ne_inv, Spos, Sneg]),
      Finset.card_insert_of_notMem (by simp [Spos, Sneg, ← Complex.ofReal_inv]),
      Finset.card_union_of_disjoint hdisj_pn, hSneg_card]
    omega
  exact ⟨hSneg_eq, hS_eq, by omega⟩

/-- Existence of a full upper-half-plane unit-circle conjugate family `z : Fin (d - 1) → ℂ` and
angle vector `ω : Fin (d - 1) → ℝ` for any Salem number `τ` of degree `2 * d`. -/
theorem exists_salem_upperHalfPlane_conjugates {τ : ℝ} {d : ℕ} (hτ : Real.IsSalem τ)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * d) :
    ∃ (z : Fin (d - 1) → ℂ) (ω : Fin (d - 1) → ℝ),
      Function.Injective z ∧ (∀ j, z j ∈ (minpoly ℚ τ).rootSet ℂ) ∧
        (∀ j, 0 < (z j).im) ∧ (∀ j, ‖z j‖ = 1) ∧
        (∀ j, z j = Complex.exp (2 * Real.pi * Complex.I * ω j)) := by
  let S := ((minpoly ℚ τ).aroots ℂ).toFinset
  let Spos : Finset ℂ := S.filter fun γ ↦ 0 < γ.im
  obtain ⟨_, _, hSpos_card⟩ := salem_upperHalfPlane_finset_decomp hτ hdeg
  let e : Spos ≃ Fin (d - 1) := Spos.equivFinOfCardEq hSpos_card
  let z : Fin (d - 1) → ℂ := fun j ↦ (e.symm j : ℂ)
  let ω : Fin (d - 1) → ℝ := fun j ↦ Real.arccos (z j).re / (2 * Real.pi)
  have hz_mem : ∀ j, z j ∈ (minpoly ℚ τ).rootSet ℂ := fun j ↦ by
    rw [rootSet_minpoly_rat_eq_finset]; exact (Finset.mem_filter.mp (e.symm j).2).1
  have hz_im : ∀ j, 0 < (z j).im := fun j ↦ (Finset.mem_filter.mp (e.symm j).2).2
  have hz_norm : ∀ j, ‖z j‖ = 1 := fun j ↦ by
    have hne1 : z j ≠ (τ : ℂ) := fun h ↦ by
      have him := hz_im j; rw [h, Complex.ofReal_im] at him; linarith
    have hne2 : z j ≠ (τ : ℂ)⁻¹ := fun h ↦ by
      have him := hz_im j; rw [h, ← Complex.ofReal_inv, Complex.ofReal_im] at him; linarith
    exact (salem_root_im_ne_zero_and_norm_one hτ (hz_mem j) hne1 hne2).2
  exact ⟨z, ω, Subtype.val_injective.comp e.symm.injective, hz_mem, hz_im, hz_norm,
    fun j ↦ exp_two_pi_mul_I_of_norm_one_im_pos (hz_norm j) (hz_im j)⟩

/-- Completeness of an injective upper-half-plane conjugate family `z : Fin (d - 1) → ℂ` for a
Salem number `τ` of degree `2 * d`. -/
theorem salem_rootSet_mem_of_upperHalfPlane {τ : ℝ} {d : ℕ} (hτ : Real.IsSalem τ)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * d) {z : Fin (d - 1) → ℂ}
    (hz_inj : Function.Injective z) (hz_mem : ∀ j, z j ∈ (minpoly ℚ τ).rootSet ℂ)
    (hz_im : ∀ j, 0 < (z j).im) :
    ∀ γ ∈ (minpoly ℚ τ).rootSet ℂ,
      γ = (τ : ℂ) ∨ γ = (τ : ℂ)⁻¹ ∨ ∃ j : Fin (d - 1), γ = z j ∨ γ = starRingEnd ℂ (z j) := by
  let S := ((minpoly ℚ τ).aroots ℂ).toFinset
  let Spos : Finset ℂ := S.filter fun γ ↦ 0 < γ.im
  obtain ⟨hSneg_eq, hS_eq, hSpos_card⟩ := salem_upperHalfPlane_finset_decomp hτ hdeg
  let Zimg : Finset ℂ := Finset.univ.image z
  have hZimg_sub : Zimg ⊆ Spos := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hz_im j⟩
    have hj := hz_mem j; rwa [rootSet_minpoly_rat_eq_finset] at hj
  have hZimg_eq : Zimg = Spos := Finset.eq_of_subset_of_card_le hZimg_sub <| by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin, hSpos_card]
  intro γ hγ
  have hγS : γ ∈ S := by rwa [rootSet_minpoly_rat_eq_finset] at hγ
  dsimp only [S] at hγS
  rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at hγS
  rcases hγS with rfl | rfl | hpos | hneg
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · change γ ∈ Spos at hpos
    rw [← hZimg_eq, Finset.mem_image] at hpos
    rcases hpos with ⟨j, _, rfl⟩
    exact Or.inr (Or.inr ⟨j, Or.inl rfl⟩)
  · rw [hSneg_eq, Finset.mem_image] at hneg
    rcases hneg with ⟨w, hw, rfl⟩
    change w ∈ Spos at hw
    rw [← hZimg_eq, Finset.mem_image] at hw
    rcases hw with ⟨j, _, rfl⟩
    exact Or.inr (Or.inr ⟨j, Or.inr rfl⟩)

/-- **Lemma 3.3 (powers and trace conjugates)**: for a Salem number `τ` of degree `2 * d` and
`n ≥ 1`, `τ ^ n` is a Salem number of degree `2 * d`, `τ ^ n + (τ ^ n)⁻¹` is a Salem trace number
of degree `d`, and every conjugate `γ ≠ τ ^ n + (τ ^ n)⁻¹` of `τ ^ n + (τ ^ n)⁻¹` has the form
`2 * Real.cos (2 * Real.pi * n * ω)` for a non-real conjugate `e^{2π i ω}` (`0 < Im`) of `τ`. -/
theorem lemma_3_3_salem_pow_trace {τ : ℝ} {d n : ℕ} (hτ : Real.IsSalem τ)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * d) (hn : 1 ≤ n) :
    Real.IsSalem (τ ^ n) ∧ (minpoly ℚ (τ ^ n)).natDegree = 2 * d ∧
      IsSalemTrace (τ ^ n + (τ ^ n)⁻¹) ∧ (minpoly ℚ (τ ^ n + (τ ^ n)⁻¹)).natDegree = d ∧
      ∀ γ ∈ (minpoly ℚ (τ ^ n + (τ ^ n)⁻¹)).rootSet ℂ, γ ≠ ((τ ^ n + (τ ^ n)⁻¹ : ℝ) : ℂ) →
        ∃ (z : ℂ) (ω : ℝ), z ∈ (minpoly ℚ τ).rootSet ℂ ∧ 0 < z.im ∧ ‖z‖ = 1 ∧
          z = Complex.exp (2 * Real.pi * Complex.I * ω) ∧
          γ = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) := by
  have hd2 : 2 ≤ d := by have := hτ.four_le_natDegree_minpoly; omega
  have hτn_gt : 1 < τ ^ n := one_lt_pow₀ hτ.one_lt (by omega)
  have hτn_int : IsIntegral ℤ (τ ^ n) := hτ.isIntegral.pow n
  have hτ_inv_int : IsIntegral ℤ (τ⁻¹) := by
    have hinv_root := hτ.inv_mem_rootSet_minpoly
      (ofReal_mem_rootSet_minpoly hτ.isIntegral.tower_top.isAlgebraic)
    have hev : aeval ((τ : ℂ)⁻¹) (minpoly ℤ τ) = 0 := by
      rw [hτ.isIntegral.rootSet_minpoly_rat_eq] at hinv_root
      exact aeval_eq_zero_of_mem_rootSet hinv_root
    have hevR : aeval (τ⁻¹) (minpoly ℤ τ) = 0 := Complex.ofReal_injective <| by
      have h1 : ((aeval τ⁻¹ (minpoly ℤ τ) : ℝ) : ℂ) = aeval ((τ : ℂ)⁻¹) (minpoly ℤ τ) := by
        rw [← Complex.ofReal_inv]
        exact (Polynomial.aeval_algebraMap_apply ℂ (τ⁻¹) (minpoly ℤ τ)).symm
      rw [h1, hev, Complex.ofReal_zero]
    exact ⟨minpoly ℤ τ, minpoly.monic hτ.isIntegral, by rwa [← aeval_def]⟩
  let βn : ℝ := τ ^ n + (τ ^ n)⁻¹
  have hβn_int : IsIntegral ℤ βn := hτn_int.add (by simpa [inv_pow] using hτ_inv_int.pow n)
  have hβn_gt : 2 < βn := by
    have hpos : 0 < τ ^ n := zero_lt_one.trans hτn_gt
    have hmul : (τ ^ n) * (τ ^ n)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    dsimp only [βn]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hτn_gt)]
  let L : IntermediateField ℚ ℝ := ℚ⟮τ⟯
  have _ : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional hτ.isIntegral.tower_top
  have _ : Algebra.IsAlgebraic ℚ L := inferInstance
  have hL_finrank : Module.finrank ℚ L = 2 * d := by
    rw [IntermediateField.adjoin.finrank hτ.isIntegral.tower_top, hdeg]
  let τL : L := IntermediateField.AdjoinSimple.gen ℚ τ
  let τnL : L := τL ^ n
  let βnL : L := τnL + τnL⁻¹
  have hmin_τL : minpoly ℚ τL = minpoly ℚ τ := (minpoly.algHom_eq L.val L.val.injective τL).symm
  have hmin_τn : minpoly ℚ τnL = minpoly ℚ (τ ^ n) :=
    (minpoly.algHom_eq L.val L.val.injective τnL).symm
  have hmin_βn : minpoly ℚ βnL = minpoly ℚ βn :=
    (minpoly.algHom_eq L.val L.val.injective βnL).symm
  let idL : L →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp L.val.toRingHom).toRatAlgHom
  have hidL_τ : idL τL = (τ : ℂ) := rfl
  have hidL_βn : idL βnL = (βn : ℂ) := by simp [idL, βnL, τnL, τL, βn]
  have htop_τL : ℚ⟮τL⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
    rw [IntermediateField.finrank_top', hL_finrank,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral τL), hmin_τL, hdeg]
  have hL_ext : ∀ σ₁ σ₂ : L →ₐ[ℚ] ℂ, σ₁ τL = σ₂ τL → σ₁ = σ₂ := fun σ₁ σ₂ heq ↦ by
    ext x
    have hx_sub : x ∈ (Algebra.adjoin ℚ {τL} : Subalgebra ℚ L) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic τL), htop_τL]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_sub
    obtain ⟨q, hq⟩ := hx_sub
    change aeval τL q = x at hq
    rw [← hq, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, heq]
  have hσ_root : ∀ σ : L →ₐ[ℚ] ℂ, σ τL ∈ (minpoly ℚ τ).rootSet ℂ := fun σ ↦ by
    have hev : aeval (σ τL) (minpoly ℚ τ) = 0 := by
      rw [← hmin_τL, Polynomial.aeval_algHom_apply σ, minpoly.aeval ℚ τL, map_zero]
    exact (mem_rootSet_of_ne (minpoly.ne_zero hτ.isIntegral.tower_top)).mpr hev
  have hτn_deg : (minpoly ℚ (τ ^ n)).natDegree = 2 * d := by
    let E : IntermediateField ℚ L := ℚ⟮τnL⟯
    let _ : Algebra L ℂ := idL.toRingHom.toAlgebra
    let _ : Algebra E ℂ := (idL.toRingHom.comp E.val.toRingHom).toAlgebra
    have _ : IsScalarTower E L ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Subsingleton (L →ₐ[E] ℂ) := ⟨fun σ₁ σ₂ ↦ by
      have huniq (σ : L →ₐ[E] ℂ) : σ.toRingHom.toRatAlgHom = idL := by
        apply hL_ext
        have hσ_τn : σ τnL = ((τ ^ n : ℝ) : ℂ) := by
          change σ (algebraMap E L ⟨τnL, IntermediateField.mem_adjoin_simple_self ℚ τnL⟩) = _
          rw [σ.commutes ⟨τnL, IntermediateField.mem_adjoin_simple_self ℚ τnL⟩]
          change idL τnL = _
          simp [idL, τnL, τL]
        let σQ : L →ₐ[ℚ] ℂ := σ.toRingHom.toRatAlgHom
        change σQ τL = (τ : ℂ)
        by_contra hne
        have h1 : ‖σQ τnL‖ ≤ 1 := by
          rw [show σQ τnL = (σQ τL) ^ n from map_pow σQ τL n, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hτ.norm_le_one (hσ_root σQ) hne)
        have h2 : ‖σQ τnL‖ = τ ^ n := by
          change ‖σ τnL‖ = τ ^ n
          rw [hσ_τn, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (zero_lt_one.trans hτn_gt)]
        linarith [hτn_gt]
      exact AlgHom.ext fun x ↦ RingHom.congr_fun
        (congrArg AlgHom.toRingHom ((huniq σ₁).trans (huniq σ₂).symm)) x⟩
    have hcard : Fintype.card (L →ₐ[E] ℂ) = Module.finrank E L := AlgHom.card E L ℂ
    have hfr_EL : Module.finrank E L = 1 :=
      hcard.symm.trans (Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
        (Nat.pos_of_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')))
    have hmul := Module.finrank_mul_finrank ℚ E L
    rw [hfr_EL, mul_one, hL_finrank,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral τnL), hmin_τn] at hmul
    exact hmul
  have hτn_conj_le : ∀ γ ∈ (minpoly ℚ (τ ^ n)).rootSet ℂ, γ ≠ ((τ ^ n : ℝ) : ℂ) → ‖γ‖ ≤ 1 := by
    intro γ hγ hne
    rw [← hmin_τn, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ τnL] at hγ
    obtain ⟨σ, rfl⟩ := hγ
    have hσ_τ_ne : σ τL ≠ (τ : ℂ) := fun heq ↦ by
      apply hne
      change σ (τL ^ n) = ((τ ^ n : ℝ) : ℂ)
      rw [map_pow, heq, ← Complex.ofReal_pow]
    dsimp only
    rw [show σ τnL = (σ τL) ^ n from map_pow σ τL n, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hτ.norm_le_one (hσ_root σ) hσ_τ_ne)
  have hτn_unit : ∃ γ ∈ (minpoly ℚ (τ ^ n)).rootSet ℂ, ‖γ‖ = 1 := by
    obtain ⟨w, hw_root, hw_norm⟩ := hτ.exists_norm_eq_one
    have hw_aroots : w ∈ (minpoly ℚ τL).aroots ℂ := by
      rw [hmin_τL]
      exact mem_aroots.mpr ⟨minpoly.ne_zero hτ.isIntegral.tower_top,
        aeval_eq_zero_of_mem_rootSet hw_root⟩
    obtain ⟨σ, hστ⟩ := exists_ratAlgHom_of_adjoin_eq_top htop_τL hw_aroots
    refine ⟨σ τnL, ?_, ?_⟩
    · rw [← hmin_τn, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ τnL]
      exact ⟨σ, rfl⟩
    · rw [show σ τnL = (σ τL) ^ n from map_pow σ τL n, hστ, norm_pow, hw_norm, one_pow]
  have hτn_salem : Real.IsSalem (τ ^ n) :=
    ⟨hτn_gt, ⟨hτn_int, hτn_conj_le⟩, hτn_unit⟩
  have hσ_βn_eval : ∀ σ : L →ₐ[ℚ] ℂ,
      (σ τL = (τ : ℂ) ∨ σ τL = (τ : ℂ)⁻¹ → σ βnL = (βn : ℂ)) ∧
      (σ τL ≠ (τ : ℂ) → σ τL ≠ (τ : ℂ)⁻¹ →
        ∃ (z : ℂ) (ω : ℝ), z ∈ (minpoly ℚ τ).rootSet ℂ ∧ 0 < z.im ∧ ‖z‖ = 1 ∧
          z = Complex.exp (2 * Real.pi * Complex.I * ω) ∧
          σ βnL = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) ∧
          |2 * Real.cos (2 * Real.pi * n * ω)| < 2) := by
    intro σ
    have hσβ : σ βnL = (σ τL) ^ n + ((σ τL) ^ n)⁻¹ := by
      change σ (τL ^ n + (τL ^ n)⁻¹) = _; rw [map_add, map_inv₀, map_pow]
    constructor
    · rintro (h1 | h2)
      · rw [hσβ, h1]; push_cast [βn]; rfl
      · rw [hσβ, h2, inv_pow, inv_inv]; push_cast [βn]; ring
    · intro hne1 hne2
      obtain ⟨him_w, hnorm_w⟩ := salem_root_im_ne_zero_and_norm_one hτ (hσ_root σ) hne1 hne2
      let z : ℂ := if 0 < (σ τL).im then σ τL else starRingEnd ℂ (σ τL)
      have hz_mem : z ∈ (minpoly ℚ τ).rootSet ℂ := by
        dsimp only [z]; split_ifs
        exacts [hσ_root σ, starRingEnd_mem_rootSet_minpoly (hσ_root σ)]
      have hz_im : 0 < z.im := by
        dsimp only [z]; split_ifs with hpos
        · exact hpos
        · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) him_w)
      have hz_norm : ‖z‖ = 1 := by dsimp only [z]; split_ifs <;> simp [hnorm_w]
      let ω : ℝ := Real.arccos z.re / (2 * Real.pi)
      have hz_exp : z = Complex.exp (2 * Real.pi * Complex.I * ω) :=
        exp_two_pi_mul_I_of_norm_one_im_pos hz_norm hz_im
      have hsum_z : z ^ n + (z ^ n)⁻¹ = (σ τL) ^ n + ((σ τL) ^ n)⁻¹ := by
        dsimp only [z]; split_ifs
        · rfl
        · have hw_ns : Complex.normSq (σ τL) = 1 := by
            rw [Complex.normSq_eq_norm_sq, hnorm_w, one_pow]
          have hw_conj : starRingEnd ℂ (σ τL) = (σ τL)⁻¹ := by
            rw [Complex.inv_def, hw_ns]; simp
          rw [hw_conj, inv_pow, inv_inv, add_comm]
      have hcos_eq : z ^ n + (z ^ n)⁻¹ = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) :=
        pow_add_inv_eq_two_mul_cos n hz_exp
      have hσβ_eq : σ βnL = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) := by
        rw [hσβ, ← hsum_z, hcos_eq]
      have hzn_root : z ^ n ∈ (minpoly ℚ (τ ^ n)).rootSet ℂ := by
        dsimp only [z]; split_ifs
        · rw [show (σ τL) ^ n = σ τnL from (map_pow σ τL n).symm, ← hmin_τn,
            ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ τnL]
          exact ⟨σ, rfl⟩
        · rw [show (starRingEnd ℂ (σ τL)) ^ n = starRingEnd ℂ (σ τnL) by
            rw [← map_pow, ← map_pow σ τL n]]
          apply starRingEnd_mem_rootSet_minpoly
          rw [← hmin_τn, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ τnL]
          exact ⟨σ, rfl⟩
      have hzn_norm : ‖z ^ n‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
      have hzn_ne1 : z ^ n ≠ (1 : ℚ) :=
        hτn_salem.ne_of_mem_rootSet_minpoly_of_le_one hzn_root (q := 1) (by norm_num)
      have hzn_nem1 : z ^ n ≠ (-1 : ℚ) :=
        hτn_salem.ne_of_mem_rootSet_minpoly_of_le_one hzn_root (q := -1) (by norm_num)
      have hre_lt1 : |(z ^ n).re| < 1 := by
        have hsq_re : (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using
            (Complex.normSq_eq_norm_sq (z ^ n)).trans (by rw [hzn_norm, one_pow])
        have hle1 : |(z ^ n).re| ≤ 1 := by
          rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (z ^ n).im]
        refine lt_of_le_of_ne hle1 fun heq ↦ ?_
        have him0 : (z ^ n).im = 0 := by nlinarith [sq_abs (z ^ n).re, heq]
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | hm1
        · exact hzn_ne1 (Complex.ext (by simpa using h1) (by simpa using him0))
        · exact hzn_nem1 (Complex.ext (by simpa using hm1) (by simpa using him0))
      have h2re : 2 * Real.cos (2 * Real.pi * n * ω) = 2 * (z ^ n).re := by
        have h := congrArg Complex.re hcos_eq.symm
        have hz_n_ns : Complex.normSq (z ^ n) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hzn_norm, one_pow]
        have hinv : ((z ^ n)⁻¹).re = (z ^ n).re := by
          let w : ℂ := z ^ n
          have hw : Complex.normSq w = 1 := hz_n_ns
          change (w⁻¹).re = w.re
          simp [Complex.inv_def, hw]
        rw [Complex.add_re, hinv] at h
        have hcos_re : (↑(2 * Real.cos (2 * Real.pi * ↑n * ω)) : ℂ).re =
            2 * Real.cos (2 * Real.pi * ↑n * ω) := Complex.ofReal_re _
        linarith
      have habs_lt2 : |2 * Real.cos (2 * Real.pi * n * ω)| < 2 := by
        rw [h2re, abs_mul, abs_of_pos two_pos]; linarith
      exact ⟨z, ω, hz_mem, hz_im, hz_norm, hz_exp, hσβ_eq, habs_lt2⟩
  have hβn_deg : (minpoly ℚ βn).natDegree = d := by
    classical
    let E : IntermediateField ℚ L := ℚ⟮βnL⟯
    let _ : Algebra L ℂ := idL.toRingHom.toAlgebra
    let _ : Algebra E ℂ := (idL.toRingHom.comp E.val.toRingHom).toAlgebra
    have _ : IsScalarTower E L ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hτinv_aroots : (τ : ℂ)⁻¹ ∈ (minpoly ℚ τL).aroots ℂ := by
      rw [hmin_τL]
      exact mem_aroots.mpr ⟨minpoly.ne_zero hτ.isIntegral.tower_top,
        aeval_eq_zero_of_mem_rootSet (hτ.inv_mem_rootSet_minpoly
          (ofReal_mem_rootSet_minpoly hτ.isIntegral.tower_top.isAlgebraic))⟩
    obtain ⟨σ_invQ, hσ_inv_τ⟩ := exists_ratAlgHom_of_adjoin_eq_top htop_τL hτinv_aroots
    have hσ_inv_βn : σ_invQ βnL = (βn : ℂ) := (hσ_βn_eval σ_invQ).1 (Or.inr hσ_inv_τ)
    let σ_id : L →ₐ[E] ℂ :=
      { toRingHom := idL.toRingHom
        commutes' := fun _ ↦ rfl }
    let σ_inv : L →ₐ[E] ℂ :=
      { toRingHom := σ_invQ.toRingHom
        commutes' := fun x ↦ by
          have hx_sub : (x : L) ∈ (Algebra.adjoin ℚ {βnL} : Subalgebra ℚ L) := by
            rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
              (Algebra.IsAlgebraic.isAlgebraic βnL)]
            exact x.2
          rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_sub
          obtain ⟨q, hq⟩ := hx_sub
          change aeval βnL q = (x : L) at hq
          change σ_invQ (x : L) = idL (x : L)
          rw [← hq, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
            hσ_inv_βn, hidL_βn] }
    have hpair_ne : σ_id ≠ σ_inv := fun h ↦ by
      have hτ_eq : (τ : ℂ) = σ_invQ τL := congrArg (fun f : L →ₐ[E] ℂ ↦ f τL) h
      rw [hσ_inv_τ] at hτ_eq
      have hR : τ = τ⁻¹ := Complex.ofReal_injective (by simpa using hτ_eq)
      linarith [hτ.one_lt, inv_lt_one_of_one_lt₀ hτ.one_lt]
    have huniv : (Finset.univ : Finset (L →ₐ[E] ℂ)) = {σ_id, σ_inv} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      let σQ : L →ₐ[ℚ] ℂ := σ.toRingHom.toRatAlgHom
      have hσ_βn : σQ βnL = (βn : ℂ) := by
        change σ (algebraMap E L ⟨βnL, IntermediateField.mem_adjoin_simple_self ℚ βnL⟩) = _
        rw [σ.commutes ⟨βnL, IntermediateField.mem_adjoin_simple_self ℚ βnL⟩]
        exact hidL_βn
      have hcases : σQ τL = (τ : ℂ) ∨ σQ τL = (τ : ℂ)⁻¹ := by
        by_contra hnot; rw [not_or] at hnot
        obtain ⟨_, ω, _, _, _, _, hcos, habs⟩ := (hσ_βn_eval σQ).2 hnot.1 hnot.2
        rw [hσ_βn] at hcos
        have hR : βn = 2 * Real.cos (2 * Real.pi * n * ω) :=
          Complex.ofReal_injective (by simpa using hcos)
        linarith [hβn_gt, (abs_lt.mp habs).2]
      rcases hcases with h1 | h2
      · left; exact AlgHom.ext fun x ↦ RingHom.congr_fun
          (congrArg AlgHom.toRingHom (hL_ext σQ idL (h1.trans hidL_τ.symm))) x
      · right; exact AlgHom.ext fun x ↦ RingHom.congr_fun
          (congrArg AlgHom.toRingHom (hL_ext σQ σ_invQ (h2.trans hσ_inv_τ.symm))) x
    have hfr_EL : Module.finrank E L = 2 := by
      rw [← AlgHom.card E L ℂ, ← Finset.card_univ, huniv, Finset.card_pair hpair_ne]
    have hmul := Module.finrank_mul_finrank ℚ E L
    rw [hfr_EL, hL_finrank,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral βnL), hmin_βn] at hmul
    omega
  have hβn_conj : ∀ γ ∈ (minpoly ℚ βn).rootSet ℂ, γ ≠ (βn : ℂ) →
      ∃ (z : ℂ) (ω : ℝ), z ∈ (minpoly ℚ τ).rootSet ℂ ∧ 0 < z.im ∧ ‖z‖ = 1 ∧
        z = Complex.exp (2 * Real.pi * Complex.I * ω) ∧
        γ = ((2 * Real.cos (2 * Real.pi * n * ω) : ℝ) : ℂ) ∧
        |2 * Real.cos (2 * Real.pi * n * ω)| < 2 := by
    intro γ hγ hne
    rw [← hmin_βn, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ βnL] at hγ
    obtain ⟨σ, rfl⟩ := hγ
    exact (hσ_βn_eval σ).2 (fun h1 ↦ hne ((hσ_βn_eval σ).1 (Or.inl h1)))
      (fun h2 ↦ hne ((hσ_βn_eval σ).1 (Or.inr h2)))
  have hβn_salemTrace : IsSalemTrace βn := by
    refine ⟨hβn_int, hβn_gt, hβn_deg ▸ hd2, fun γ hγ hne ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, rfl, habs⟩ := hβn_conj γ hγ hne
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact habs⟩
  refine ⟨hτn_salem, hτn_deg, hβn_salemTrace, hβn_deg, fun γ hγ hne ↦ ?_⟩
  obtain ⟨z, ω, hz_mem, hz_im, hz_norm, hz_exp, hcos, _⟩ := hβn_conj γ hγ hne
  exact ⟨z, ω, hz_mem, hz_im, hz_norm, hz_exp, hcos⟩

/-- For any upper-half-plane conjugate family `z : Fin (d - 1) → ℂ` with
`z j = Complex.exp (2 * Real.pi * Complex.I * ω j)` of a Salem number `τ`, each
`2 * Real.cos (2 * Real.pi * n * ω j)` (`1 ≤ n`) is a complex conjugate of `τ ^ n + (τ ^ n)⁻¹`
lying strictly in `(-2, 2)`, and the map `j ↦ 2 * Real.cos (2 * Real.pi * ω j)` is injective. -/
theorem salem_pow_trace_conjugate_mem_rootSet {τ : ℝ} {d : ℕ} (hτ : Real.IsSalem τ)
    (hdeg : (minpoly ℚ τ).natDegree = 2 * d) {z : Fin (d - 1) → ℂ} {ω : Fin (d - 1) → ℝ}
    (hz_inj : Function.Injective z) (hz_mem : ∀ j, z j ∈ (minpoly ℚ τ).rootSet ℂ)
    (hz_im : ∀ j, 0 < (z j).im) (hz_norm : ∀ j, ‖z j‖ = 1)
    (hz_exp : ∀ j, z j = Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    (∀ (n : ℕ), 1 ≤ n → ∀ j : Fin (d - 1),
      ((2 * Real.cos (2 * Real.pi * n * ω j) : ℝ) : ℂ) ∈
        (minpoly ℚ (τ ^ n + (τ ^ n)⁻¹)).rootSet ℂ ∧
      |2 * Real.cos (2 * Real.pi * n * ω j)| < 2) ∧
      Function.Injective (fun j : Fin (d - 1) ↦ 2 * Real.cos (2 * Real.pi * ω j)) := by
  let L : IntermediateField ℚ ℝ := ℚ⟮τ⟯
  have _ : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional hτ.isIntegral.tower_top
  let τL : L := IntermediateField.AdjoinSimple.gen ℚ τ
  have hmin_τL : minpoly ℚ τL = minpoly ℚ τ := (minpoly.algHom_eq L.val L.val.injective τL).symm
  have htop_τL : ℚ⟮τL⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank hτ.isIntegral.tower_top,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral τL), hmin_τL]
  have hcos_mem : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin (d - 1),
      ((2 * Real.cos (2 * Real.pi * n * ω j) : ℝ) : ℂ) ∈
        (minpoly ℚ (τ ^ n + (τ ^ n)⁻¹)).rootSet ℂ ∧
      |2 * Real.cos (2 * Real.pi * n * ω j)| < 2 := by
    intro n hn j
    have hj_aroots : z j ∈ (minpoly ℚ τL).aroots ℂ := by
      rw [hmin_τL]
      exact mem_aroots.mpr ⟨minpoly.ne_zero hτ.isIntegral.tower_top,
        aeval_eq_zero_of_mem_rootSet (hz_mem j)⟩
    obtain ⟨σ, hσ_τ⟩ := exists_ratAlgHom_of_adjoin_eq_top htop_τL hj_aroots
    let βnL : L := τL ^ n + (τL ^ n)⁻¹
    have hσ_βn : σ βnL = ((2 * Real.cos (2 * Real.pi * n * ω j) : ℝ) : ℂ) := by
      have h1 : σ βnL = (z j) ^ n + ((z j) ^ n)⁻¹ := by
        change σ (τL ^ n + (τL ^ n)⁻¹) = _
        rw [map_add, map_inv₀, map_pow, hσ_τ]
      exact h1.trans (pow_add_inv_eq_two_mul_cos n (hz_exp j))
    have hmin_βn : minpoly ℚ βnL = minpoly ℚ (τ ^ n + (τ ^ n)⁻¹) :=
      (minpoly.algHom_eq L.val L.val.injective βnL).symm
    have hroot : ((2 * Real.cos (2 * Real.pi * n * ω j) : ℝ) : ℂ) ∈
        (minpoly ℚ (τ ^ n + (τ ^ n)⁻¹)).rootSet ℂ := by
      rw [← hmin_βn, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ βnL]; exact ⟨σ, hσ_βn⟩
    have htrace := (lemma_3_3_salem_pow_trace hτ hdeg hn).2.2.1
    have hne : ((2 * Real.cos (2 * Real.pi * n * ω j) : ℝ) : ℂ) ≠
        ((τ ^ n + (τ ^ n)⁻¹ : ℝ) : ℂ) := fun heq ↦ by
      have hR : 2 * Real.cos (2 * Real.pi * n * ω j) = τ ^ n + (τ ^ n)⁻¹ :=
        Complex.ofReal_injective (by simpa using heq)
      linarith [Real.cos_le_one (2 * Real.pi * n * ω j), htrace.2.1]
    have hlt := (htrace.2.2.2 _ hroot hne).2
    rw [Complex.ofReal_re] at hlt
    exact ⟨hroot, hlt⟩
  refine ⟨hcos_mem, fun i j hij ↦ ?_⟩
  have hre_cos : ∀ k, (z k).re = Real.cos (2 * Real.pi * ω k) := fun k ↦ by
    have harg : 2 * Real.pi * Complex.I * (ω k : ℂ) =
        ((2 * Real.pi * ω k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz_exp k, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hre : (z i).re = (z j).re := by linarith [hre_cos i, hre_cos j, hij]
  have hi : (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using
      (Complex.normSq_eq_norm_sq (z i)).trans (by rw [hz_norm i, one_pow])
  have hj : (z j).re ^ 2 + (z j).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using
      (Complex.normSq_eq_norm_sq (z j)).trans (by rw [hz_norm j, one_pow])
  have him_sq : (z i).im ^ 2 = (z j).im ^ 2 := by rw [← hre] at hj; linarith
  have him : (z i).im = (z j).im := by
    rcases mul_eq_zero.mp (by linarith : ((z i).im - (z j).im) * ((z i).im + (z j).im) = 0) with
      h1 | h2
    · linarith
    · linarith [hz_im i, hz_im j]
  exact hz_inj (Complex.ext hre him)

/-- **Lemma 3.3 (density in `[-2, 2] ^ (d - 1)`)**: for any full upper-half-plane conjugate family
`z : Fin (d - 1) → ℂ` with `z j = Complex.exp (2 * Real.pi * Complex.I * ω j)` of a Salem number
`τ`, the sequence `n ↦ (fun j ↦ 2 * Real.cos (2 * Real.pi * n * ω j))` (`1 ≤ n`) is dense in
`Set.pi Set.univ (fun _ ↦ Set.Icc (-2 : ℝ) 2)`. -/
theorem lemma_3_3_salem_trace_dense {τ : ℝ} {d : ℕ} (hτ : Real.IsSalem τ)
    {z : Fin (d - 1) → ℂ} {ω : Fin (d - 1) → ℝ} (hz_inj : Function.Injective z)
    (hz_mem : ∀ j, z j ∈ (minpoly ℚ τ).rootSet ℂ) (hz_im : ∀ j, 0 < (z j).im)
    (hz_norm : ∀ j, ‖z j‖ = 1) (hz_exp : ∀ j, z j = Complex.exp (2 * Real.pi * Complex.I * ω j)) :
    ∀ r : Fin (d - 1) → ℝ, (∀ j, r j ∈ Set.Icc (-2 : ℝ) 2) → ∀ {ε : ℝ}, 0 < ε →
      ∃ n : ℕ, 1 ≤ n ∧ ∀ j, |2 * Real.cos (2 * Real.pi * n * ω j) - r j| < ε := by
  intro r hr ε hε
  have hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j) := fun i j heq ↦ by
    have h := congrArg Complex.im heq
    simp only [Complex.conj_im] at h; linarith [hz_im i, hz_im j]
  have hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j) :=
    fun j ↦ by rw [hz_norm j, Complex.ofReal_one, one_mul, hz_exp j]
  have hli := lemma_3_2_pisot_boyd_salem hτ hz_mem hz_inj hz_conj hz_polar
  let η : Fin (d - 1) → ℝ := fun j ↦ Real.arccos (r j / 2) / (2 * Real.pi)
  obtain ⟨p, n, hn_gt, hp⟩ := lemma_3_0_kronecker hli η 0 (by positivity : 0 < ε / (4 * Real.pi))
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn_gt
  refine ⟨n, hn1, fun j ↦ ?_⟩
  have hcos_arccos : Real.cos (Real.arccos (r j / 2)) = r j / 2 :=
    Real.cos_arccos (by linarith [(hr j).1]) (by linarith [(hr j).2])
  have hcos_shift : Real.cos (2 * Real.pi * (n : ℝ) * ω j) =
      Real.cos (2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ))) := by
    have heq : 2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ)) =
        2 * Real.pi * (n : ℝ) * ω j - (p j : ℤ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_sub_int_mul_two_pi]
  have hlip : |Real.cos (2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ))) -
        Real.cos (Real.arccos (r j / 2))| ≤
      |(2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ))) - Real.arccos (r j / 2)| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul
      (2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ))) (Real.arccos (r j / 2))
  have hdist_lt : |(2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ))) - Real.arccos (r j / 2)| <
      ε / 2 := by
    have hmul : 2 * Real.pi * ((n : ℝ) * ω j - (p j : ℝ)) - Real.arccos (r j / 2) =
        (2 * Real.pi) * ((n : ℝ) * ω j - (p j : ℝ) - η j) := by
      dsimp only [η]; field_simp [Real.pi_ne_zero]
    rw [hmul, abs_mul, abs_of_pos (by positivity)]
    have hpi_lt := mul_lt_mul_of_pos_left (hp j) (by positivity : (0 : ℝ) < 2 * Real.pi)
    have hsimp : 2 * Real.pi * (ε / (4 * Real.pi)) = ε / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hhalf : |Real.cos (2 * Real.pi * (n : ℝ) * ω j) - r j / 2| < ε / 2 := by
    rw [hcos_shift, ← hcos_arccos]; exact hlip.trans_lt hdist_lt
  have hfull : |2 * Real.cos (2 * Real.pi * n * ω j) - r j| =
      2 * |Real.cos (2 * Real.pi * (n : ℝ) * ω j) - r j / 2| := by
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring
  rw [hfull]; linarith

end Lemma3_3

end

end Papers.arxiv_2402_06182
