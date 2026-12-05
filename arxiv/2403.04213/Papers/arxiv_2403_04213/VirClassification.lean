module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v1), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2403_04213.VirPrelims
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Classification and Simplicity of Rank-One Virasoro Modules

Formalization of `lemm-12` and `lemm-13` from Section 2 of Chunguang Xia, Tianyu Ma, Xiao Dong,
and Mingjing Zhang, *Representations of non-finitely graded Lie algebras related to Virasoro
algebra* (`arXiv:2403.04213v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».lemm_12` (`\label{lemm-12}`): classification of free
  $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-modules of rank one over $\mathrm{Vir}$.
- `Papers.«arxiv-2403.04213».lemm_13` (`\label{lemm-13}`): simplicity iff $\alpha \ne 0$,
  unique proper submodule `OmegaVir.tSubmodule` ($t\,\Omega_{\mathrm{Vir}}(\lambda, 0) \cong
  \Omega_{\mathrm{Vir}}(\lambda, 1)$) with one-dimensional trivial quotient, and isomorphism
  criterion $\Omega_{\mathrm{Vir}}(\lambda_1, \alpha_1) \cong \Omega_{\mathrm{Vir}}(\lambda_2,
  \alpha_2) \iff \lambda_1 = \lambda_2 \wedge \alpha_1 = \alpha_2$.
- `Papers.«arxiv-2403.04213».omegaVir_witness`: concrete non-degenerate joint-hypothesis witness.

## Source correspondence

- `main.tex`: Section 2.1 (`L189–L225`), `\label{lemm-12}`,
  `\label{lemm-13}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### `lemm_12`: Classification of free rank-one `U(𝔥_Vir)`-modules over `Vir` -/

private lemma vir_action_eq_of_generators
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule Vir M] [LieModule ℂ Vir M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ)
    (hgen : ∀ (i : ℤ) (k : ℕ), φ ⁅Vir.gen i, φ.symm (Polynomial.X ^ k)⁆ =
      φ ⁅Vir.gen i, φ.symm 1⁆ * (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) (f : Polynomial ℂ) :
    φ ⁅Vir.gen i, φ.symm f⁆ =
      φ ⁅Vir.gen i, φ.symm 1⁆ * f.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, lie_add, map_add, hp, hq, Polynomial.add_comp, mul_add]
  | monomial n c =>
    have hm : Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n :=
      Polynomial.C_mul_X_pow_eq_monomial.symm
    have hsm : Polynomial.C c * Polynomial.X ^ n = c • (Polynomial.X ^ n : Polynomial ℂ) :=
      (Polynomial.smul_eq_C_mul (p := (Polynomial.X ^ n : Polynomial ℂ)) c).symm
    rw [hm, hsm, map_smul, lie_smul, map_smul, hgen i n]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp]
    ring

private lemma vir_relation_on_one
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule Vir M] [LieModule ℂ Vir M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ)
    (hX : ∀ f : Polynomial ℂ, φ ⁅Vir.gen 0, φ.symm f⁆ = Polynomial.X * f) :
    ∀ i : ℤ, ∀ k : ℕ,
      φ ⁅Vir.gen i, φ.symm (Polynomial.X ^ k)⁆ =
        φ ⁅Vir.gen i, φ.symm 1⁆ * (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  intro i k
  induction k with
  | zero => simp
  | succ n hn =>
    have hbr : ⁅Vir.gen 0, Vir.gen i⁆ = ((i : ℤ) : ℂ) • Vir.gen i := by simp
    have hleib :
        ⁅Vir.gen i, ⁅Vir.gen 0, φ.symm (Polynomial.X ^ n)⁆⁆ =
          ⁅⁅Vir.gen i, Vir.gen 0⁆, φ.symm (Polynomial.X ^ n)⁆ +
            ⁅Vir.gen 0, ⁅Vir.gen i, φ.symm (Polynomial.X ^ n)⁆⁆ :=
      leibniz_lie (Vir.gen i) (Vir.gen 0) (φ.symm (Polynomial.X ^ n))
    have hskew : ⁅Vir.gen i, Vir.gen 0⁆ = -((i : ℤ) : ℂ) • Vir.gen i := by
      calc
        ⁅Vir.gen i, Vir.gen 0⁆ = -⁅Vir.gen 0, Vir.gen i⁆ := (lie_skew _ _).symm
        _ = -(((i : ℤ) : ℂ) • Vir.gen i) := by rw [hbr]
        _ = -((i : ℤ) : ℂ) • Vir.gen i := by rw [neg_smul]
    have h0n : φ ⁅Vir.gen 0, φ.symm (Polynomial.X ^ n)⁆ = Polynomial.X ^ (n + 1) := by
      rw [hX, pow_succ']
    have h0n' : ⁅Vir.gen 0, φ.symm (Polynomial.X ^ n)⁆ = φ.symm (Polynomial.X ^ (n + 1)) := by
      apply φ.injective
      rw [φ.apply_symm_apply, h0n]
    have hL0 :
        φ ⁅Vir.gen 0, ⁅Vir.gen i, φ.symm (Polynomial.X ^ n)⁆⁆ =
          Polynomial.X * φ ⁅Vir.gen i, φ.symm (Polynomial.X ^ n)⁆ := by
      have h := hX (φ ⁅Vir.gen i, φ.symm (Polynomial.X ^ n)⁆)
      rw [φ.symm_apply_apply] at h
      exact h
    have hmap := congrArg φ hleib
    rw [h0n', hskew, map_add, neg_smul, neg_lie, map_neg, smul_lie, map_smul, hL0, hn] at hmap
    have heq :
        φ ⁅Vir.gen i, φ.symm (Polynomial.X ^ (n + 1))⁆ =
          (Polynomial.X - Polynomial.C (i : ℂ)) *
            (φ ⁅Vir.gen i, φ.symm 1⁆ * (Polynomial.X - Polynomial.C (i : ℂ)) ^ n) := by
      rw [hmap]
      simp only [Polynomial.smul_eq_C_mul]
      ring
    rw [heq, pow_succ']
    ring

private lemma coeff_mul_comp_X_sub_top_sub_one (p q : Polynomial ℂ) (a : ℂ)
    (hpos : 1 ≤ p.natDegree + q.natDegree) :
    (p * q.comp (Polynomial.X - Polynomial.C a)).coeff (p.natDegree + q.natDegree - 1) =
      (if p.natDegree = 0 then 0 else p.coeff (p.natDegree - 1) * q.coeff q.natDegree) +
        (if q.natDegree = 0 then 0 else
          p.coeff p.natDegree * (q.coeff (q.natDegree - 1) - (q.natDegree : ℂ) * a *
            q.coeff q.natDegree)) := by
  set d1 := p.natDegree
  set d2 := q.natDegree
  set qc := q.comp (Polynomial.X - Polynomial.C a)
  have hdegq : qc.natDegree = d2 := by
    dsimp [qc]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  have hqc_top : qc.coeff d2 = q.coeff d2 := by
    have hlead : qc.leadingCoeff = q.leadingCoeff := by
      dsimp [qc]
      rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; norm_num),
        Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdegq] at hlead
    exact hlead
  have hqc_sub : qc.coeff (d2 - 1) =
      if d2 = 0 then q.coeff 0 else q.coeff (d2 - 1) - (d2 : ℂ) * a * q.coeff d2 :=
    coeff_sub_one_comp_X_sub q a d2 le_rfl
  rw [Polynomial.coeff_mul]
  by_cases hd1 : d1 = 0 <;> by_cases hd2 : d2 = 0
  · exfalso; omega
  · simp only [hd1, ite_true, hd2, ite_false, zero_add]
    rw [Finset.sum_eq_single (0, d2 - 1)]
    · simp only [hqc_sub, hd2, ite_false]
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.mem_antidiagonal] at hxy
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exfalso; apply hne; ext <;> [rfl; omega]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal]; omega
  · simp only [hd1, ite_false, hd2, ite_true, add_zero]
    rw [Finset.sum_eq_single (d1 - 1, 0)]
    · have hqc0 : qc.coeff 0 = q.coeff 0 := by
        have hqC : q = Polynomial.C (q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_le_zero (by omega)
        have hqcC : qc = Polynomial.C (q.coeff 0) := by
          dsimp [qc]; conv_lhs => rw [hqC, Polynomial.C_comp]
        rw [hqcC, Polynomial.coeff_C_zero]
      rw [hqc0]
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.mem_antidiagonal] at hxy
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · exfalso; apply hne; ext <;> [omega; rfl]
      · have hyq : qc.coeff y = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hyq, mul_zero]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal]; omega
  · simp only [hd1, ite_false, hd2]
    have hne_pair : (d1 - 1, d2) ≠ (d1, d2 - 1) := by
      intro h; have := congrArg Prod.fst h; omega
    rw [Finset.sum_eq_add (d1 - 1, d2) (d1, d2 - 1) hne_pair]
    · rw [hqc_top, hqc_sub, ite_eq_right_iff.mpr (fun h ↦ absurd h hd2)]
    · rintro ⟨x, y⟩ hxy ⟨hne1, hne2⟩
      rw [Finset.mem_antidiagonal] at hxy
      by_cases hx_lt : d1 < x
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx_lt, zero_mul]
      · by_cases hy_lt : d2 < y
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : qc.natDegree < y), mul_zero]
        · exfalso
          rcases (by omega : x = d1 ∨ x = d1 - 1) with rfl | rfl
          · apply hne2; ext <;> [rfl; omega]
          · apply hne1; ext <;> [rfl; omega]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]; omega
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]; omega

private lemma coeff_add_sub_one_comp_bracket (p q : Polynomial ℂ) (a b : ℂ)
    (hpos : 1 ≤ p.natDegree + q.natDegree) :
    (p * q.comp (Polynomial.X - Polynomial.C a) -
      q * p.comp (Polynomial.X - Polynomial.C b)).coeff (p.natDegree + q.natDegree - 1) =
      (b * (p.natDegree : ℂ) - a * (q.natDegree : ℂ)) * p.leadingCoeff * q.leadingCoeff := by
  rw [Polynomial.coeff_sub]
  have h1 := coeff_mul_comp_X_sub_top_sub_one p q a hpos
  have h2 := coeff_mul_comp_X_sub_top_sub_one q p b (by omega)
  rw [add_comm q.natDegree p.natDegree] at h2
  rw [h1, h2]
  change _ = (b * (p.natDegree : ℂ) - a * (q.natDegree : ℂ)) *
    p.coeff p.natDegree * q.coeff q.natDegree
  by_cases hd1 : p.natDegree = 0 <;> by_cases hd2 : q.natDegree = 0
  · exfalso; omega
  · simp [hd1, hd2]; ring
  · simp [hd1, hd2]; ring
  · simp [hd1, hd2]; ring

private lemma neg_mul_sub_mul_ne_zero (i : ℤ) (hi : i ≠ 0) (m : ℤ) (hm : m < 0) (a b : ℕ)
    (hpos : 0 < a + b) :
    (((m * i : ℤ) : ℂ) * (a : ℂ) - (i : ℂ) * (b : ℂ)) ≠ 0 := by
  have heq : (((m * i : ℤ) : ℂ) * (a : ℂ) - (i : ℂ) * (b : ℂ)) =
      -((i : ℂ) * ((-m : ℂ) * (a : ℂ) + (b : ℂ))) := by
    push_cast; ring
  rw [heq]
  refine neg_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hi) fun h0 ↦ ?_)
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.intCast_re,
    Complex.natCast_re, Complex.natCast_im, Complex.zero_re] at hre
  have hmr : (1 : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by omega : 1 ≤ -m)
  have har : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hposr : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast hpos
  nlinarith

private lemma vir_classification_coeffs
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule Vir M] [LieModule ℂ Vir M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ)
    (hX : ∀ f : Polynomial ℂ, φ ⁅Vir.gen 0, φ.symm f⁆ = Polynomial.X * f) :
    ∃ (lam : ℂ) (α : ℂ), lam ≠ 0 ∧
      ∀ i : ℤ, φ ⁅Vir.gen i, φ.symm 1⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) := by
  let Y : ℤ → Polynomial ℂ := fun i ↦ φ ⁅Vir.gen i, φ.symm 1⁆
  have hact : ∀ (i : ℤ) (f : Polynomial ℂ),
      φ ⁅Vir.gen i, φ.symm f⁆ = Y i * f.comp (Polynomial.X - Polynomial.C (i : ℂ)) :=
    vir_action_eq_of_generators M φ (vir_relation_on_one M φ hX)
  have hY0 : Y 0 = Polynomial.X := by
    have h := hX 1
    rwa [mul_one] at h
  have hrel : ∀ i j : ℤ,
      Y i * (Y j).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
        Y j * (Y i).comp (Polynomial.X - Polynomial.C (j : ℂ)) =
      Polynomial.C ((j - i : ℤ) : ℂ) * Y (i + j) := by
    intro i j
    have h1 := leibniz_lie (Vir.gen i) (Vir.gen j) (φ.symm 1)
    rw [Vir.bracket_gen i j, smul_lie] at h1
    have hφ := congrArg φ h1
    rw [map_add, map_smul] at hφ
    have hji : φ ⁅Vir.gen i, ⁅Vir.gen j, φ.symm 1⁆⁆ =
        Y i * (Y j).comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
      have harg : ⁅Vir.gen j, φ.symm 1⁆ = φ.symm (Y j) := (φ.symm_apply_apply _).symm
      rw [harg, hact i (Y j)]
    have hij : φ ⁅Vir.gen j, ⁅Vir.gen i, φ.symm 1⁆⁆ =
        Y j * (Y i).comp (Polynomial.X - Polynomial.C (j : ℂ)) := by
      have harg : ⁅Vir.gen i, φ.symm 1⁆ = φ.symm (Y i) := (φ.symm_apply_apply _).symm
      rw [harg, hact j (Y i)]
    rw [hji, hij] at hφ
    change Y i * (Y j).comp (Polynomial.X - Polynomial.C (i : ℂ)) =
      ((j - i : ℤ) : ℂ) • Y (i + j) +
        Y j * (Y i).comp (Polynomial.X - Polynomial.C (j : ℂ)) at hφ
    rw [← Polynomial.smul_eq_C_mul]
    exact sub_eq_iff_eq_add.mpr hφ
  have hneg : ∀ i : ℤ, i ≠ 0 →
      Y i * (Y (-i)).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
        Y (-i) * (Y i).comp (Polynomial.X - Polynomial.C (-i : ℂ)) =
      Polynomial.C ((-2 * i : ℤ) : ℂ) * Polynomial.X := by
    intro i hi
    have hr := hrel i (-i)
    have hsum : i + -i = 0 := add_neg_cancel i
    have hcoeff : (-i - i : ℤ) = -2 * i := by ring
    rw [hsum, hY0, hcoeff] at hr
    simpa [Int.cast_neg] using hr
  have hYne : ∀ i : ℤ, Y i ≠ 0 := by
    intro i hi0
    by_cases h0 : i = 0
    · subst h0; rw [hY0] at hi0; exact Polynomial.X_ne_zero hi0
    · have hn := hneg i h0
      have hlhs0 : Y i * (Y (-i)).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
          Y (-i) * (Y i).comp (Polynomial.X - Polynomial.C (-(i : ℂ))) = 0 := by
        rw [hi0, zero_mul, Polynomial.zero_comp, mul_zero, sub_self]
      rw [hlhs0] at hn
      have hC0 : (Polynomial.C ((-2 * i : ℤ) : ℂ) * Polynomial.X).coeff 1 = 0 := by
        rw [← hn]; simp
      rw [Polynomial.coeff_C_mul_X] at hC0
      have hiC : ((-2 * i : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : (-2 * i : ℤ) ≠ 0)
      exact hiC hC0
  have hsum_deg_le : ∀ i : ℤ, i ≠ 0 → (Y i).natDegree + (Y (-i)).natDegree ≤ 2 := by
    intro i hi
    by_contra hgt
    have hge3 : 3 ≤ (Y i).natDegree + (Y (-i)).natDegree := by omega
    have hcoeff := coeff_add_sub_one_comp_bracket (Y i) (Y (-i)) (i : ℂ) ((-i : ℤ) : ℂ)
      (by omega)
    have hrhs : (Y i * (Y (-i)).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
        Y (-i) * (Y i).comp (Polynomial.X - Polynomial.C ((-i : ℤ) : ℂ))).coeff
          ((Y i).natDegree + (Y (-i)).natDegree - 1) = 0 := by
      have hn := hneg i hi
      simp only [Int.cast_neg] at hn ⊢
      rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      have hne1 : 1 ≠ (Y i).natDegree + (Y (-i)).natDegree - 1 := by omega
      simp [hne1]
    rw [hrhs] at hcoeff
    have hlc1 : (Y i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hYne i)
    have hlc2 : (Y (-i)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hYne (-i))
    have hfac := neg_mul_sub_mul_ne_zero i hi (-1) (by omega)
      (Y i).natDegree (Y (-i)).natDegree (by omega)
    rw [neg_one_mul] at hfac
    exact mul_ne_zero (mul_ne_zero hfac hlc1) hlc2 hcoeff.symm
  have hdeg_le : ∀ i : ℤ, (Y i).natDegree ≤ 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [hY0]
    · by_contra hgt
      have hge2 : 2 ≤ (Y i).natDegree := by omega
      have hr := hrel i (-2 * i)
      have hadd : i + (-2 * i) = -i := by ring
      have hc : (-2 * i - i : ℤ) = -3 * i := by ring
      rw [hadd, hc] at hr
      have hcoef := coeff_add_sub_one_comp_bracket (Y i) (Y (-2 * i)) (i : ℂ) ((-2 * i : ℤ) : ℂ)
        (by omega)
      have hlc1 : (Y i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hYne i)
      have hlc2 : (Y (-2 * i)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (hYne (-2 * i))
      have hfac := neg_mul_sub_mul_ne_zero i h0 (-2) (by omega)
        (Y i).natDegree (Y (-2 * i)).natDegree (by omega)
      have hnz : (Y i * (Y (-2 * i)).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
          Y (-2 * i) * (Y i).comp (Polynomial.X - Polynomial.C ((-2 * i : ℤ) : ℂ))).coeff
            ((Y i).natDegree + (Y (-2 * i)).natDegree - 1) ≠ 0 := by
        rw [hcoef]
        exact mul_ne_zero (mul_ne_zero hfac hlc1) hlc2
      rw [hr, Polynomial.coeff_C_mul] at hnz
      have hcnz : (Y (-i)).coeff ((Y i).natDegree + (Y (-2 * i)).natDegree - 1) ≠ 0 :=
        fun h0c ↦ hnz (by rw [h0c, mul_zero])
      have hle_deg := Polynomial.le_natDegree_of_ne_zero hcnz
      have hsum_le := hsum_deg_le i h0
      omega
  have hdeg_eq_one : ∀ i : ℤ, (Y i).natDegree = 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [hY0]
    · have hle1 := hdeg_le i
      have hle2 := hdeg_le (-i)
      have hn := hneg i h0
      by_contra hne1
      have hd0 : (Y i).natDegree = 0 := by omega
      by_cases hdm : (Y (-i)).natDegree = 0
      · have hp1 := Polynomial.eq_C_of_natDegree_le_zero (by omega : (Y i).natDegree ≤ 0)
        have hp2 := Polynomial.eq_C_of_natDegree_le_zero (by omega : (Y (-i)).natDegree ≤ 0)
        rw [hp1, hp2] at hn
        simp only [Polynomial.C_comp] at hn
        have hLHS0 : Polynomial.C ((Y i).coeff 0) * Polynomial.C ((Y (-i)).coeff 0) -
            Polynomial.C ((Y (-i)).coeff 0) * Polynomial.C ((Y i).coeff 0) = 0 := by ring
        rw [hLHS0] at hn
        have hC0 : (Polynomial.C ((-2 * i : ℤ) : ℂ) * Polynomial.X).coeff 1 = 0 := by
          rw [← hn]; simp
        rw [Polynomial.coeff_C_mul_X] at hC0
        simp only [ite_true] at hC0
        have hiC : ((-2 * i : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (-2 * i : ℤ) ≠ 0)
        exact hiC hC0
      · have hp1 := Polynomial.eq_C_of_natDegree_le_zero (by omega : (Y i).natDegree ≤ 0)
        have hp2 := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : (Y (-i)).natDegree ≤ 1)
        rw [hp1, hp2] at hn
        simp only [Polynomial.C_comp, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.X_comp] at hn
        have hC1 : (Polynomial.C ((Y i).coeff 0) *
            (Polynomial.C ((Y (-i)).coeff 1) * (Polynomial.X - Polynomial.C (i : ℂ)) +
              Polynomial.C ((Y (-i)).coeff 0)) -
            (Polynomial.C ((Y (-i)).coeff 1) * Polynomial.X + Polynomial.C ((Y (-i)).coeff 0)) *
              Polynomial.C ((Y i).coeff 0)).coeff 1 = 0 := by
          have hs : Polynomial.C ((Y i).coeff 0) *
              (Polynomial.C ((Y (-i)).coeff 1) * (Polynomial.X - Polynomial.C (i : ℂ)) +
                Polynomial.C ((Y (-i)).coeff 0)) -
              (Polynomial.C ((Y (-i)).coeff 1) * Polynomial.X + Polynomial.C ((Y (-i)).coeff 0)) *
                Polynomial.C ((Y i).coeff 0) =
              Polynomial.C (-((i : ℂ) * (Y i).coeff 0 * (Y (-i)).coeff 1)) := by
            simp only [map_neg, map_mul]; ring
          rw [hs, Polynomial.coeff_C_succ]
        have heq1 : (Polynomial.C ((Y i).coeff 0) *
            (Polynomial.C ((Y (-i)).coeff 1) * (Polynomial.X - Polynomial.C (i : ℂ)) +
              Polynomial.C ((Y (-i)).coeff 0)) -
            (Polynomial.C ((Y (-i)).coeff 1) * Polynomial.X + Polynomial.C ((Y (-i)).coeff 0)) *
              Polynomial.C ((Y i).coeff 0)).coeff 1 =
            (Polynomial.C ((-2 * i : ℤ) : ℂ) * Polynomial.X).coeff 1 := by
          rw [hn]
        rw [hC1, Polynomial.coeff_C_mul_X] at heq1
        simp only [ite_true] at heq1
        have hiC : ((-2 * i : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (-2 * i : ℤ) ≠ 0)
        exact hiC heq1.symm
  let a : ℤ → ℂ := fun i ↦ (Y i).coeff 1
  let d : ℤ → ℂ := fun i ↦ (Y i).coeff 0
  have ha_ne : ∀ i : ℤ, a i ≠ 0 := fun i ↦ by
    have := Polynomial.leadingCoeff_ne_zero.mpr (hYne i)
    rwa [Polynomial.leadingCoeff, hdeg_eq_one i] at this
  have hY_form : ∀ i : ℤ, Y i = Polynomial.C (a i) * Polynomial.X + Polynomial.C (d i) :=
    fun i ↦ Polynomial.eq_X_add_C_of_natDegree_le_one (hdeg_le i)
  have ha0 : a 0 = 1 := by simp [a, hY0]
  have hd0 : d 0 = 0 := by simp [d, hY0]
  have hrel_coeff : ∀ i j : ℤ,
      a i * a j * ((j - i : ℤ) : ℂ) = ((j - i : ℤ) : ℂ) * a (i + j) ∧
        ((j : ℂ) * a i * d j - (i : ℂ) * a j * d i) = ((j - i : ℤ) : ℂ) * d (i + j) := by
    intro i j
    have hr := hrel i j
    rw [hY_form i, hY_form j, hY_form (i + j)] at hr
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp] at hr
    have hrhs_form :
        Polynomial.C ((j - i : ℤ) : ℂ) *
            (Polynomial.C (a (i + j)) * Polynomial.X + Polynomial.C (d (i + j))) =
          Polynomial.C (((j - i : ℤ) : ℂ) * a (i + j)) * Polynomial.X +
            Polynomial.C (((j - i : ℤ) : ℂ) * d (i + j)) := by
      simp only [map_mul, mul_add]; ring
    have hlhs_form :
        (Polynomial.C (a i) * Polynomial.X + Polynomial.C (d i)) *
            (Polynomial.C (a j) * (Polynomial.X - Polynomial.C (i : ℂ)) + Polynomial.C (d j)) -
          (Polynomial.C (a j) * Polynomial.X + Polynomial.C (d j)) *
            (Polynomial.C (a i) * (Polynomial.X - Polynomial.C (j : ℂ)) + Polynomial.C (d i)) =
        Polynomial.C (a i * a j * ((j - i : ℤ) : ℂ)) * Polynomial.X +
          Polynomial.C ((j : ℂ) * a i * d j - (i : ℂ) * a j * d i) := by
      push_cast
      simp only [map_sub, map_mul]
      ring
    rw [hlhs_form, hrhs_form] at hr
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hr
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hr
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, ite_true, ite_false,
      zero_ne_one, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_C_zero, zero_add] at h1 h0
    exact ⟨h1, h0⟩
  have ha_mul : ∀ i j : ℤ, i ≠ j → a (i + j) = a i * a j := by
    intro i j hij
    have hc1 := (hrel_coeff i j).1
    have hne : ((j - i : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hij.symm)
    exact mul_left_cancel₀ hne (hc1.symm.trans (mul_comm _ _))
  have ha_neg : ∀ i : ℤ, a i * a (-i) = 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [ha0]
    · have := ha_mul i (-i) (by omega)
      rw [add_neg_cancel, ha0] at this
      exact this.symm
  let lam := a 1
  have hlam : lam ≠ 0 := ha_ne 1
  have ha2 : a 2 = lam ^ 2 := by
    have h21 := ha_mul 2 (-1) (by omega)
    have hadd21 : (2 : ℤ) + (-1 : ℤ) = 1 := by omega
    rw [hadd21] at h21
    have hneg1 := ha_neg 1
    apply mul_right_cancel₀ (ha_ne (-1))
    calc
      a 2 * a (-1) = a 1 := h21.symm
      _ = lam * (a 1 * a (-1)) := by simp [lam, hneg1]
      _ = lam ^ 2 * a (-1) := by simp [lam]; ring
  have ha_pow : ∀ i : ℤ, a i = lam ^ i := by
    have hpos : ∀ n : ℕ, a n = lam ^ n := by
      intro n
      induction n with
      | zero => simp [ha0]
      | succ n ih =>
        rcases n with _ | _ | r
        · simp [lam]
        · exact ha2
        · have h1 : ((r + 2 : ℕ) : ℤ) ≠ 1 := by omega
          have hm := ha_mul (r + 2 : ℕ) 1 h1
          have hadd : ((r + 2 : ℕ) : ℤ) + 1 = ((r + 3 : ℕ) : ℤ) := by omega
          rw [hadd] at hm
          have hnat : (r + 1 + 1 + 1 : ℕ) = r + 3 := by omega
          have hnat2 : (r + 1 + 1 : ℕ) = r + 2 := by omega
          rw [hnat]
          rw [hnat2] at ih
          rw [hm, ih]
          change lam ^ (r + 2) * lam = lam ^ (r + 3)
          ring
    intro i
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · simpa using hpos n
    · have hmn := ha_neg (n : ℤ)
      rw [hpos n] at hmn
      have hzpow : lam ^ (-(n : ℤ)) = (lam ^ n)⁻¹ := by simp [zpow_neg]
      rw [hzpow]
      exact eq_inv_of_mul_eq_one_right hmn
  let b : ℤ → ℂ := fun i ↦ d i / a i
  have hd_eq : ∀ k : ℤ, d k = a k * b k := fun k ↦ by
    dsimp [b]
    exact (mul_div_cancel₀ (d k) (ha_ne k)).symm
  have hb_rel : ∀ i j : ℤ, i ≠ j →
      (j : ℂ) * b j - (i : ℂ) * b i = ((j - i : ℤ) : ℂ) * b (i + j) := by
    intro i j hij
    have hc2 := (hrel_coeff i j).2
    have hm := ha_mul i j hij
    rw [hd_eq i, hd_eq j, hd_eq (i + j), hm] at hc2
    apply mul_left_cancel₀ (mul_ne_zero (ha_ne i) (ha_ne j))
    calc
      a i * a j * ((j : ℂ) * b j - (i : ℂ) * b i)
          = (j : ℂ) * a i * (a j * b j) - (i : ℂ) * a j * (a i * b i) := by ring
      _ = ((j - i : ℤ) : ℂ) * (a i * a j * b (i + j)) := hc2
      _ = a i * a j * (((j - i : ℤ) : ℂ) * b (i + j)) := by ring
  have hb0 : b 0 = 0 := by simp [b, hd0]
  have hb_neg1 : b (-1) = -b 1 := by
    have h := hb_rel 1 (-1) (by omega)
    have hadd : (1 : ℤ) + -1 = 0 := by omega
    rw [hadd, hb0] at h
    push_cast at h
    have h2 : (-1 : ℂ) * b (-1) - 1 * b 1 = 0 := by rw [h]; ring
    have h3 : (2 : ℂ) * b (-1) = 2 * (-b 1) := by
      calc
        (2 : ℂ) * b (-1) = -2 * ((-1 : ℂ) * b (-1) - 1 * b 1) - 2 * b 1 := by ring
        _ = -2 * 0 - 2 * b 1 := by rw [h2]
        _ = 2 * (-b 1) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h3
  have hb_two : b 2 = 2 * b 1 := by
    have h := hb_rel 2 (-1) (by omega)
    have hadd : (2 : ℤ) + -1 = 1 := by omega
    rw [hadd, hb_neg1] at h
    push_cast at h
    have h3 : (2 : ℂ) * b 2 = 2 * (2 * b 1) := by
      calc
        (2 : ℂ) * b 2 = -((-1 : ℂ) * (-b 1) - 2 * b 2) + b 1 := by ring
        _ = -((-3 : ℂ) * b 1) + b 1 := by rw [h]
        _ = 2 * (2 * b 1) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h3
  have hb_nat : ∀ n : ℕ, b n = (n : ℂ) * b 1 := by
    intro n
    induction n with
    | zero => simp [hb0]
    | succ k ih =>
      rcases k with _ | m
      · simp
      · rcases m with _ | r
        · exact hb_two
        · have hm : ((r + 2 : ℕ) : ℤ) ≠ 1 := by exact_mod_cast (by omega : r + 2 ≠ 1)
          have hr := hb_rel (r + 2 : ℕ) 1 hm
          have hadd : ((r + 2 : ℕ) : ℤ) + 1 = ((r + 3 : ℕ) : ℤ) := by omega
          rw [hadd, ih] at hr
          have hne : -((r : ℂ) + 1) ≠ 0 := by
            intro hz
            have hre := congrArg Complex.re hz
            simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
              Complex.zero_re] at hre
            have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            linarith
          apply mul_left_cancel₀ hne
          push_cast at hr ⊢
          have hstep : (1 - ((r : ℂ) + 2)) * b ((r : ℤ) + 3) =
              1 * b 1 - ((r : ℂ) + 2) * (((r : ℂ) + 2) * b 1) := by
            rw [← hr]; ring
          calc
            -((r : ℂ) + 1) * b (((r : ℤ) + 1 + 1 + 1))
                = (1 - ((r : ℂ) + 2)) * b ((r : ℤ) + 3) := by
                    have hz3 : ((r : ℤ) + 1 + 1 + 1) = (r : ℤ) + 3 := by omega
                    rw [hz3]; ring
            _ = 1 * b 1 - ((r : ℂ) + 2) * (((r : ℂ) + 2) * b 1) := hstep
            _ = -((r : ℂ) + 1) * (((r : ℂ) + 1 + 1 + 1) * b 1) := by ring
  have hb_all : ∀ i : ℤ, b i = (i : ℂ) * b 1 := by
    intro i
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · simpa using hb_nat n
    · rcases n with _ | m
      · simp [hb0]
      · have hne : ((m + 1 : ℕ) : ℤ) ≠ -((m + 1 : ℕ) : ℤ) := by omega
        have hr := hb_rel (m + 1 : ℕ) (-(m + 1 : ℕ)) hne
        have hadd : ((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = 0 := by omega
        rw [hadd, hb0, hb_nat (m + 1)] at hr
        have hmC : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
        apply mul_left_cancel₀ hmC
        push_cast at hr ⊢
        calc
          ((m : ℂ) + 1) * b (-((m : ℤ) + 1))
              = -((-((m : ℂ) + 1)) * b (-((m : ℤ) + 1)) -
                  ((m : ℂ) + 1) * (((m : ℂ) + 1) * b 1)) -
                ((m : ℂ) + 1) * (((m : ℂ) + 1) * b 1) := by ring
          _ = -((-((m : ℂ) + 1) - ((m : ℂ) + 1)) * 0) -
                ((m : ℂ) + 1) * (((m : ℂ) + 1) * b 1) := by rw [hr]
          _ = ((m : ℂ) + 1) * (-((m : ℂ) + 1) * b 1) := by ring
  refine ⟨lam, -b 1, hlam, fun i ↦ ?_⟩
  change Y i = _
  rw [hY_form i, ha_pow i, hd_eq i, ha_pow i, hb_all i]
  simp only [map_neg, map_mul]
  ring

/-- Any free $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-module of rank one over $\mathrm{Vir}$
is isomorphic to $\Omega_{\mathrm{Vir}}(\lambda, \alpha)$ for some $\lambda \in \mathbb{C}^*$ and
$\alpha \in \mathbb{C}$. -/
theorem lemm_12
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule Vir M] [LieModule ℂ Vir M]
    (hfree : IsFreeRankOne Vir Vir.cartanVir M) :
    ∃ (lam : ℂ) (α : ℂ) (hlam : lam ≠ 0),
      Nonempty (M ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam α hlam) := by
  obtain ⟨φ, hX⟩ := exists_polynomial_model_of_isFreeRankOne Vir.cartanVir (Vir.gen 0)
    Vir.gen_zero_mem_cartanVir (Vir.gen_ne_zero 0) Vir.cartanVir_toSubmodule M hfree
  obtain ⟨lam, α, hlam, hY⟩ := vir_classification_coeffs M φ hX
  have hact := vir_action_eq_of_generators M φ (vir_relation_on_one M φ hX)
  let eqLin := φ.trans (OmegaVir.toPolyLinearEquiv (lam := lam) (α := α) (hlam := hlam)).symm
  refine ⟨lam, α, hlam, ⟨{
    toFun := eqLin
    invFun := eqLin.symm
    left_inv := eqLin.left_inv
    right_inv := eqLin.right_inv
    map_add' := eqLin.map_add'
    map_smul' := eqLin.map_smul'
    map_lie' := fun {x m} ↦ ?_
  }⟩⟩
  have hm : m = φ.symm (φ m) := (φ.symm_apply_apply m).symm
  have hx : x = Finsupp.linearCombination ℂ Vir.basis (Vir.basis.repr x) :=
    (Vir.basis.linearCombination_repr x).symm
  rw [hx]
  induction (Vir.basis.repr x) using Finsupp.induction_linear with
  | zero => simp [zero_lie]
  | add a b ha hb =>
    simp only [map_add, add_lie]
    rw [ha, hb]
  | single i c =>
    simp only [Finsupp.linearCombination_single, Vir.basis_apply, smul_lie, map_smul]
    congr 1
    apply (OmegaVir.toPolyLinearEquiv (lam := lam) (α := α) (hlam := hlam)).injective
    have heq : eqLin ⁅Vir.gen i, m⁆ = ⁅Vir.gen i, eqLin m⁆ := by
      apply (OmegaVir.toPolyLinearEquiv (lam := lam) (α := α) (hlam := hlam)).injective
      change φ ⁅Vir.gen i, m⁆ = (⁅Vir.gen i, OmegaVir.ofPoly (φ m)⁆).toPoly
      rw [OmegaVir.toPoly_bracket_gen, OmegaVir.toPoly_ofPoly]
      conv_lhs => rw [hm, hact i (φ m), hY i]
    simpa [OmegaVir.toPolyLinearEquiv_apply] using
      congrArg (fun v : OmegaVir lam α hlam ↦ v.toPoly) heq

/-! ### `lemm_13`: Simplicity, unique proper submodule, and isomorphism classification -/

private lemma vir_shift_poly_invariant {lam α : ℂ} {hlam : lam ≠ 0}
    (S : LieSubmodule ℂ Vir (OmegaVir lam α hlam))
    (v : OmegaVir lam α hlam) (hv : v ∈ S) (p : Polynomial ℂ) :
    (⟨p * v.toPoly⟩ : OmegaVir lam α hlam) ∈ S := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    have heq : (⟨(a + b) * v.toPoly⟩ : OmegaVir lam α hlam) =
        ⟨a * v.toPoly⟩ + ⟨b * v.toPoly⟩ := by
      apply OmegaVir.ext; simp [add_mul]
    rw [heq]
    exact S.add_mem ha hb
  | monomial n c =>
    have heq : (⟨Polynomial.monomial n c * v.toPoly⟩ : OmegaVir lam α hlam) =
        c • ⟨Polynomial.X ^ n * v.toPoly⟩ := by
      apply OmegaVir.ext
      rw [OmegaVir.toPoly_smul, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul,
        mul_assoc]
    rw [heq]
    refine S.smul_mem c ?_
    clear heq
    induction n with
    | zero => simpa using hv
    | succ k hk =>
      have hl : ⁅Vir.gen 0, (⟨Polynomial.X ^ k * v.toPoly⟩ : OmegaVir lam α hlam)⁆ =
          ⟨Polynomial.X ^ (k + 1) * v.toPoly⟩ := by
        apply OmegaVir.ext
        rw [OmegaVir.toPoly_bracket_gen]
        simp only [zpow_zero, map_one, Int.cast_zero, zero_mul, one_mul, pow_succ']
        have hcomp0 : (Polynomial.X ^ k * v.toPoly).comp Polynomial.X =
            Polynomial.X ^ k * v.toPoly := by simp
        rw [map_zero, sub_zero, hcomp0]
        ring
      rw [← hl]
      exact S.lie_mem hk

private lemma vir_mul_X_sub_eval_mem (lam α : ℂ) (hlam : lam ≠ 0)
    (S : LieSubmodule ℂ Vir (OmegaVir lam α hlam)) (v : OmegaVir lam α hlam) (hv : v ∈ S)
    (i : ℤ) :
    (⟨(Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        v.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ))⟩ : OmegaVir lam α hlam) ∈ S := by
  have h1 : (⟨(Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
      v.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ))⟩ : OmegaVir lam α hlam) =
      (lam ^ (-i)) • ⁅Vir.gen i, v⁆ := by
    apply OmegaVir.ext
    rw [OmegaVir.toPoly_smul, OmegaVir.toPoly_bracket_gen, Polynomial.smul_eq_C_mul]
    have hp : lam ^ (-i) * lam ^ i = 1 := by
      rw [← zpow_add₀ hlam, neg_add_cancel, zpow_zero]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hp, map_one, one_mul]
  rw [h1]
  exact S.smul_mem _ (S.lie_mem hv)

private lemma omegaVir_eq_top_of_natDegree_zero {lam α : ℂ} {hlam : lam ≠ 0}
    (S : LieSubmodule ℂ Vir (OmegaVir lam α hlam))
    (v₀ : OmegaVir lam α hlam) (hv₀S : v₀ ∈ S) (hv₀ne : v₀ ≠ 0)
    (hd0 : v₀.toPoly.natDegree = 0) : S = ⊤ := by
  have hc0 : v₀.toPoly = Polynomial.C (v₀.toPoly.coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero (by omega)
  have hc0ne : v₀.toPoly.coeff 0 ≠ 0 := by
    intro h0
    apply hv₀ne
    apply OmegaVir.ext
    rw [hc0, h0, map_zero, OmegaVir.toPoly_zero]
  have h1mem : (⟨1⟩ : OmegaVir lam α hlam) ∈ S := by
    have hsm : (v₀.toPoly.coeff 0)⁻¹ • v₀ = (⟨1⟩ : OmegaVir lam α hlam) := by
      apply OmegaVir.ext
      rw [OmegaVir.toPoly_smul, Polynomial.smul_eq_C_mul]
      conv_lhs => rw [hc0]
      simp only [Polynomial.coeff_C_zero]
      rw [← map_mul, inv_mul_cancel₀ hc0ne, map_one]
    rw [← hsm]
    exact S.smul_mem _ hv₀S
  rw [eq_top_iff]
  intro v _
  have hv : v = ⟨v.toPoly * (⟨1⟩ : OmegaVir lam α hlam).toPoly⟩ := by
    apply OmegaVir.ext; simp
  rw [hv]
  exact vir_shift_poly_invariant S ⟨1⟩ h1mem v.toPoly

private lemma exists_min_natDegree_mem {lam α : ℂ} {hlam : lam ≠ 0}
    (S : LieSubmodule ℂ Vir (OmegaVir lam α hlam)) (hSbot : S ≠ ⊥) :
    ∃ v₀ ∈ S, v₀ ≠ 0 ∧ ∀ v ∈ S, v ≠ 0 → v₀.toPoly.natDegree ≤ v.toPoly.natDegree := by
  classical
  have hex : ∃ v ∈ S, v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hSbot
    rw [eq_bot_iff]
    intro v hv
    exact hnone v hv
  let degs : Set ℕ := {d | ∃ v ∈ S, v ≠ 0 ∧ v.toPoly.natDegree = d}
  have hdegs_ne : degs.Nonempty := by
    rcases hex with ⟨v, hv, hv0⟩
    exact ⟨v.toPoly.natDegree, v, hv, hv0, rfl⟩
  obtain ⟨v₀, hv₀S, hv₀ne, hd₀⟩ := Nat.find_spec hdegs_ne
  refine ⟨v₀, hv₀S, hv₀ne, fun v hv hvne ↦ ?_⟩
  rw [hd₀]
  exact Nat.find_min' hdegs_ne ⟨v, hv, hvne, rfl⟩

private lemma omegaVir_min_deg_zero {lam α : ℂ} {hlam : lam ≠ 0}
    (N : LieSubmodule ℂ Vir (OmegaVir lam α hlam)) (v₀ : OmegaVir lam α hlam)
    (hv₀N : v₀ ∈ N) (d₀ : ℕ) (hd₀ : v₀.toPoly.natDegree = d₀)
    (hmin : ∀ v ∈ N, v ≠ 0 → d₀ ≤ v.toPoly.natDegree) :
    ∀ n : ℤ, n ≠ 0 →
      d₀ = 0 ∨
        ((Polynomial.X - Polynomial.C ((n : ℂ) * α)) *
            v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ)) =
          (Polynomial.X - Polynomial.C ((n : ℂ) * ((d₀ : ℂ) + α))) * v₀.toPoly) := by
  intro n _
  by_cases hd0 : d₀ = 0
  · exact Or.inl hd0
  · refine Or.inr ?_
    let u : OmegaVir lam α hlam :=
      ⟨(Polynomial.X - Polynomial.C ((n : ℂ) * α)) *
          v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ))⟩
    let s : OmegaVir lam α hlam :=
      ⟨(Polynomial.X - Polynomial.C ((n : ℂ) * ((d₀ : ℂ) + α))) * v₀.toPoly⟩
    have huN : u ∈ N := vir_mul_X_sub_eval_mem lam α hlam N v₀ hv₀N n
    have hsN : s ∈ N := vir_shift_poly_invariant N v₀ hv₀N _
    let w : OmegaVir lam α hlam := u - s
    have hwN : w ∈ N := N.sub_mem huN hsN
    by_contra hneq
    have hwne : w ≠ 0 := by
      intro hw0
      apply hneq
      have := congrArg (fun x : OmegaVir lam α hlam ↦ x.toPoly) hw0
      simp only [w, OmegaVir.toPoly_sub, OmegaVir.toPoly_zero, sub_eq_zero, u, s] at this
      exact this
    have hcoeff_mul_X_sub : ∀ (p : Polynomial ℂ) (a : ℂ) (k : ℕ),
        ((Polynomial.X - Polynomial.C a) * p).coeff k =
          (if k = 0 then 0 else p.coeff (k - 1)) - a * p.coeff k := by
      intro p a k
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp [Polynomial.coeff_X_mul]
    have hcomp_deg : (v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ))).natDegree = d₀ := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hd₀]
    have hc_top : (v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ))).coeff d₀ =
        v₀.toPoly.coeff d₀ := by
      have hl := Polynomial.leadingCoeff_comp (p := v₀.toPoly)
        (q := Polynomial.X - Polynomial.C (n : ℂ))
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
      rw [Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one] at hl
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hcomp_deg, hd₀] at hl
      exact hl
    have htop : w.toPoly.coeff (d₀ + 1) = 0 := by
      change (u.toPoly - s.toPoly).coeff (d₀ + 1) = 0
      dsimp [u, s]
      rw [hcoeff_mul_X_sub, hcoeff_mul_X_sub]
      have hz1 : (v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ))).coeff (d₀ + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hz2 : v₀.toPoly.coeff (d₀ + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hne_top : d₀ + 1 ≠ 0 := Nat.succ_ne_zero d₀
      simp only [hne_top, ite_false, Nat.add_sub_cancel]
      rw [hc_top, hz1, hz2]
      ring
    have hsub : w.toPoly.coeff d₀ = 0 := by
      change (u.toPoly - s.toPoly).coeff d₀ = 0
      dsimp [u, s]
      have h1 := hcoeff_mul_X_sub (v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ)))
        ((n : ℂ) * α) d₀
      have h2 := hcoeff_mul_X_sub v₀.toPoly ((n : ℂ) * ((d₀ : ℂ) + α)) d₀
      simp only [h1, h2]
      have hc_sub : (v₀.toPoly.comp (Polynomial.X - Polynomial.C (n : ℂ))).coeff (d₀ - 1) =
          v₀.toPoly.coeff (d₀ - 1) - (d₀ : ℂ) * (n : ℂ) * v₀.toPoly.coeff d₀ := by
        rw [coeff_sub_one_comp_X_sub v₀.toPoly (n : ℂ) d₀ (le_of_eq hd₀),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
      have hne0 : d₀ ≠ 0 := hd0
      simp only [hne0, ite_false]
      rw [hc_sub, hc_top]
      ring
    have hu_deg : u.toPoly.natDegree ≤ d₀ + 1 := by
      dsimp [u]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X_sub_C, hcomp_deg]
      omega
    have hs_deg : s.toPoly.natDegree ≤ d₀ + 1 := by
      dsimp [s]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X_sub_C, hd₀]
      omega
    have hw_le : w.toPoly.natDegree ≤ d₀ + 1 := by
      change (u.toPoly - s.toPoly).natDegree ≤ d₀ + 1
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hu_deg hs_deg)
    have hlt_all : ∀ k : ℕ, d₀ ≤ k → w.toPoly.coeff k = 0 := by
      intro k hk
      by_cases hkd : k = d₀
      · subst hkd; exact hsub
      · by_cases hkd1 : k = d₀ + 1
        · subst hkd1; exact htop
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hw_deg_lt : w.toPoly.natDegree < d₀ := by
      by_contra hge
      have hge' : d₀ ≤ w.toPoly.natDegree := by omega
      have hwp_ne : w.toPoly ≠ 0 := fun h ↦ hwne (OmegaVir.ext h)
      have hnz : w.toPoly.coeff w.toPoly.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hwp_ne
      exact hnz (hlt_all w.toPoly.natDegree hge')
    exact absurd (hmin w hwN hwne) (by omega)

private lemma omegaVir_irreducible_of_ne_zero (lam α : ℂ) (hlam : lam ≠ 0) (hα : α ≠ 0) :
    LieModule.IsIrreducible ℂ Vir (OmegaVir lam α hlam) := by
  classical
  apply LieModule.IsIrreducible.mk
  intro N hNbot
  obtain ⟨v₀, hv₀N, hv₀ne, hmin⟩ := exists_min_natDegree_mem N hNbot
  set d₀ := v₀.toPoly.natDegree
  have hv₀poly_ne : v₀.toPoly ≠ 0 := fun h ↦ hv₀ne (OmegaVir.ext h)
  have hd0 : d₀ = 0 := by
    by_contra hdpos
    have hroots : ∀ n : ℕ, 1 ≤ n → v₀.toPoly.IsRoot ((n : ℂ) * α) := by
      intro n hn
      have hrel := (omegaVir_min_deg_zero N v₀ hv₀N d₀ rfl hmin (n : ℤ)
        (by exact_mod_cast (by omega : n ≠ 0))).resolve_left hdpos
      have heval := congrArg (fun p : Polynomial ℂ ↦ p.eval ((n : ℂ) * α)) hrel
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Int.cast_natCast, sub_self, zero_mul] at heval
      have hfac : ((n : ℂ) * α - (n : ℂ) * ((d₀ : ℂ) + α)) ≠ 0 := by
        have heq : (n : ℂ) * α - (n : ℂ) * ((d₀ : ℂ) + α) = -((n : ℂ) * (d₀ : ℂ)) := by ring
        rw [heq]
        exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr hdpos))
      exact (mul_eq_zero.mp heval.symm).resolve_left hfac
    let pts : Finset ℂ := (Finset.Icc 1 (d₀ + 1)).image (fun n : ℕ ↦ (n : ℂ) * α)
    have hcard : pts.card = d₀ + 1 := by
      rw [Finset.card_image_of_injective _ (fun x y hxy ↦ by
        exact_mod_cast (mul_right_cancel₀ hα hxy))]
      simp
    have hsub : ∀ z ∈ pts, z ∈ v₀.toPoly.roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨n, hn, rfl⟩
      rw [Finset.mem_Icc] at hn
      exact (Polynomial.mem_roots hv₀poly_ne).mpr (hroots n hn.1)
    have hle_roots := Finset.card_le_card (Finset.subset_iff.mpr fun z hz ↦
      Multiset.mem_toFinset.mpr (hsub z hz))
    have hcard_le : pts.card ≤ v₀.toPoly.natDegree := by
      calc pts.card ≤ v₀.toPoly.roots.toFinset.card := hle_roots
        _ ≤ v₀.toPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ v₀.toPoly.natDegree := Polynomial.card_roots' _
    omega
  exact omegaVir_eq_top_of_natDegree_zero N v₀ hv₀N hv₀ne hd0

private lemma omegaVir_unique_submodule_zero (lam : ℂ) (hlam : lam ≠ 0) :
    ∃! N : LieSubmodule ℂ Vir (OmegaVir lam 0 hlam), N ≠ ⊥ ∧ N ≠ ⊤ := by
  classical
  let N0 := OmegaVir.tSubmodule lam hlam
  refine ⟨N0, ⟨OmegaVir.tSubmodule_ne_bot lam hlam, OmegaVir.tSubmodule_ne_top lam hlam⟩, ?_⟩
  intro S ⟨hSbot, hStop⟩
  obtain ⟨v₀, hv₀S, hv₀ne, hmin⟩ := exists_min_natDegree_mem S hSbot
  set d₀ := v₀.toPoly.natDegree
  have hv₀p : v₀.toPoly ≠ 0 := fun h ↦ hv₀ne (OmegaVir.ext h)
  have hd₀_ne0 : d₀ ≠ 0 := fun hd0 ↦
    hStop (omegaVir_eq_top_of_natDegree_zero S v₀ hv₀S hv₀ne hd0)
  have hX_dvd_v₀ : Polynomial.X ∣ v₀.toPoly := by
    have h1 := (omegaVir_min_deg_zero S v₀ hv₀S d₀ rfl hmin 1 (by omega)).resolve_left
      hd₀_ne0
    have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h1
    simp only [Int.cast_one, mul_zero, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_C, map_zero, sub_zero, zero_mul, one_mul, add_zero,
      zero_sub] at hev
    have hne0 : -((d₀ : ℂ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd₀_ne0)
    have hv00 : v₀.toPoly.eval 0 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hne0
    exact Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hv00)
  have hd₀_eq1 : d₀ = 1 := by
    rcases hX_dvd_v₀ with ⟨g, hg⟩
    have hgne : g ≠ 0 := fun hg0 ↦ hv₀p (by rw [hg, hg0, mul_zero])
    by_contra hne1
    have hdge2 : 2 ≤ d₀ := by omega
    have hroots : ∀ n : ℕ, 1 ≤ n → g.IsRoot (n : ℂ) := by
      intro n hn
      have hrel := (omegaVir_min_deg_zero S v₀ hv₀S d₀ rfl hmin (n : ℤ)
        (by exact_mod_cast (by omega : n ≠ 0))).resolve_left hd₀_ne0
      rw [hg] at hrel
      have hrel' : Polynomial.X * ((Polynomial.X - Polynomial.C (n : ℂ)) *
          g.comp (Polynomial.X - Polynomial.C (n : ℂ))) =
          Polynomial.X * ((Polynomial.X - Polynomial.C ((n : ℂ) * (d₀ : ℂ))) * g) := by
        have hcompX : (Polynomial.X * g).comp (Polynomial.X - Polynomial.C (n : ℂ)) =
            (Polynomial.X - Polynomial.C (n : ℂ)) *
              g.comp (Polynomial.X - Polynomial.C (n : ℂ)) := by
          simp [Polynomial.mul_comp]
        simp only [Int.cast_natCast, mul_zero, add_zero] at hrel
        rw [map_zero, sub_zero, hcompX] at hrel
        calc
          Polynomial.X * ((Polynomial.X - Polynomial.C (n : ℂ)) *
              g.comp (Polynomial.X - Polynomial.C (n : ℂ)))
              = (Polynomial.X - Polynomial.C (0 : ℂ)) *
                  ((Polynomial.X - Polynomial.C (n : ℂ)) *
                    g.comp (Polynomial.X - Polynomial.C (n : ℂ))) := by simp
          _ = (Polynomial.X - Polynomial.C ((n : ℂ) * (d₀ : ℂ))) * (Polynomial.X * g) := by
              simpa using hrel
          _ = Polynomial.X * ((Polynomial.X - Polynomial.C ((n : ℂ) * (d₀ : ℂ))) * g) := by
              ring
      have hcancel := mul_left_cancel₀ Polynomial.X_ne_zero hrel'
      have heval := congrArg (fun p : Polynomial ℂ ↦ p.eval (n : ℂ)) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul] at heval
      have hfac : ((n : ℂ) - (n : ℂ) * (d₀ : ℂ)) ≠ 0 := by
        have hfc : (n : ℂ) - (n : ℂ) * (d₀ : ℂ) = (n : ℂ) * (1 - (d₀ : ℂ)) := by ring
        rw [hfc]
        refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) fun h1d ↦ ?_
        have hre := congrArg Complex.re h1d
        simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
        have hd2r : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hdge2
        linarith
      exact (mul_eq_zero.mp heval.symm).resolve_left hfac
    let pts : Finset ℂ := (Finset.Icc 1 (g.natDegree + 1)).image (fun n : ℕ ↦ (n : ℂ))
    have hcard : pts.card = g.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective]
      simp
    have hsub : ∀ z ∈ pts, z ∈ g.roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨n, hn, rfl⟩
      rw [Finset.mem_Icc] at hn
      exact (Polynomial.mem_roots hgne).mpr (hroots n hn.1)
    have hle_roots := Finset.card_le_card (Finset.subset_iff.mpr fun z hz ↦
      Multiset.mem_toFinset.mpr (hsub z hz))
    have hcard_le : pts.card ≤ g.natDegree := by
      calc pts.card ≤ g.roots.toFinset.card := hle_roots
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' _
    omega
  have hX_mem : (⟨Polynomial.X⟩ : OmegaVir lam 0 hlam) ∈ S := by
    rcases hX_dvd_v₀ with ⟨g, hg⟩
    have hgne : g ≠ 0 := fun hg0 ↦ hv₀p (by rw [hg, hg0, mul_zero])
    have hgdeg : g.natDegree = 0 := by
      have hgx := Polynomial.natDegree_X_mul hgne
      rw [← hg] at hgx
      change d₀ = g.natDegree + 1 at hgx
      omega
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero (by omega)
    have hg0ne : g.coeff 0 ≠ 0 := fun h0 ↦
      hv₀p (by rw [hg, hgC, h0, map_zero, mul_zero])
    have hsm : (g.coeff 0)⁻¹ • v₀ = (⟨Polynomial.X⟩ : OmegaVir lam 0 hlam) := by
      apply OmegaVir.ext
      rw [OmegaVir.toPoly_smul, Polynomial.smul_eq_C_mul, hg]
      conv_lhs => rw [hgC]
      simp only [Polynomial.coeff_C_zero]
      rw [mul_comm Polynomial.X (Polynomial.C (g.coeff 0)), ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hg0ne, map_one, one_mul]
    rw [← hsm]
    exact S.smul_mem _ hv₀S
  have hN0_le_S : N0 ≤ S := by
    intro v hvN0
    rw [OmegaVir.mem_tSubmodule_iff] at hvN0
    rcases hvN0 with ⟨q, hq⟩
    have hv_eq : v = ⟨q * (⟨Polynomial.X⟩ : OmegaVir lam 0 hlam).toPoly⟩ := by
      apply OmegaVir.ext; simp [hq, mul_comm]
    rw [hv_eq]
    exact vir_shift_poly_invariant S ⟨Polynomial.X⟩ hX_mem q
  have hS_le_N0 : S ≤ N0 := by
    intro v hvS
    by_contra hnot
    rw [OmegaVir.mem_tSubmodule_iff] at hnot
    have hc0ne : v.toPoly.coeff 0 ≠ 0 := fun h0 ↦ hnot (Polynomial.X_dvd_iff.mpr h0)
    have hdvd : Polynomial.X ∣ (v.toPoly - Polynomial.C (v.toPoly.coeff 0)) :=
      Polynomial.X_dvd_iff.mpr (by simp)
    have htail : (⟨v.toPoly - Polynomial.C (v.toPoly.coeff 0)⟩ : OmegaVir lam 0 hlam) ∈ S :=
      hN0_le_S (OmegaVir.mem_tSubmodule_iff.mpr hdvd)
    have hconst : (⟨Polynomial.C (v.toPoly.coeff 0)⟩ : OmegaVir lam 0 hlam) ∈ S := by
      have hsub : v - ⟨v.toPoly - Polynomial.C (v.toPoly.coeff 0)⟩ =
          (⟨Polynomial.C (v.toPoly.coeff 0)⟩ : OmegaVir lam 0 hlam) := by
        apply OmegaVir.ext; simp
      rw [← hsub]
      exact S.sub_mem hvS htail
    have h1mem : (⟨1⟩ : OmegaVir lam 0 hlam) ∈ S := by
      have hsm : (v.toPoly.coeff 0)⁻¹ •
          (⟨Polynomial.C (v.toPoly.coeff 0)⟩ : OmegaVir lam 0 hlam) = ⟨1⟩ := by
        apply OmegaVir.ext
        rw [OmegaVir.toPoly_smul, Polynomial.smul_eq_C_mul]
        change Polynomial.C (v.toPoly.coeff 0)⁻¹ * Polynomial.C (v.toPoly.coeff 0) = 1
        rw [← map_mul, inv_mul_cancel₀ hc0ne, map_one]
      rw [← hsm]
      exact S.smul_mem _ hconst
    have hS_top : S = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : w = ⟨w.toPoly * (⟨1⟩ : OmegaVir lam 0 hlam).toPoly⟩ := by
        apply OmegaVir.ext; simp
      rw [hw]
      exact vir_shift_poly_invariant S ⟨1⟩ h1mem w.toPoly
    exact hStop hS_top
  exact le_antisymm hS_le_N0 hN0_le_S

private lemma omegaVir_lie_mem_tSubmodule {lam : ℂ} {hlam : lam ≠ 0}
    (x : Vir) (v : OmegaVir lam 0 hlam) :
    ⁅x, v⁆ ∈ OmegaVir.tSubmodule lam hlam := by
  rw [OmegaVir.mem_tSubmodule_iff]
  have hx : x = Finsupp.linearCombination ℂ Vir.basis (Vir.basis.repr x) :=
    (Vir.basis.linearCombination_repr x).symm
  rw [hx]
  induction (Vir.basis.repr x) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, add_lie, OmegaVir.toPoly_add]
    exact dvd_add ha hb
  | single i c =>
    rw [Finsupp.linearCombination_single, Vir.basis_apply, smul_lie, OmegaVir.toPoly_smul,
      OmegaVir.toPoly_bracket_gen, Polynomial.smul_eq_C_mul]
    simp only [mul_zero, map_zero, sub_zero]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_refl (Polynomial.X : Polynomial ℂ)) _) _) _

private lemma omegaVir_zero_sub_iso_one (lam : ℂ) (hlam : lam ≠ 0) :
    let N := OmegaVir.tSubmodule lam hlam
    Nonempty (N ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam 1 hlam) ∧
      Module.rank ℂ (OmegaVir lam 0 hlam ⧸ N) = 1 ∧
      LieModule.IsTrivial Vir (OmegaVir lam 0 hlam ⧸ N) := by
  intro N
  have hmem : ∀ f : Polynomial ℂ,
      (⟨Polynomial.X * f⟩ : OmegaVir lam 0 hlam) ∈ N := fun f ↦
    OmegaVir.mem_tSubmodule_iff.mpr (dvd_mul_right _ _)
  let eInv : OmegaVir lam 1 hlam ≃ₗ[ℂ] N :=
    { toFun := fun w ↦ ⟨⟨Polynomial.X * w.toPoly⟩, hmem w.toPoly⟩
      invFun := fun v ↦ ⟨v.1.toPoly.divX⟩
      left_inv := fun w ↦ by
        apply OmegaVir.ext
        change (Polynomial.X * w.toPoly).divX = w.toPoly
        have hm := Polynomial.divX_mul_X_add (Polynomial.X * w.toPoly)
        have hc0 : (Polynomial.X * w.toPoly).coeff 0 = 0 := Polynomial.coeff_X_mul_zero _
        rw [hc0, map_zero, add_zero] at hm
        have hm' : Polynomial.X * (Polynomial.X * w.toPoly).divX = Polynomial.X * w.toPoly := by
          rw [mul_comm Polynomial.X]
          exact hm
        exact mul_left_cancel₀ Polynomial.X_ne_zero hm'
      right_inv := fun v ↦ by
        apply Subtype.ext
        apply OmegaVir.ext
        change Polynomial.X * v.1.toPoly.divX = v.1.toPoly
        have hm := Polynomial.divX_mul_X_add v.1.toPoly
        have hc0 : v.1.toPoly.coeff 0 = 0 :=
          Polynomial.X_dvd_iff.mp (OmegaVir.mem_tSubmodule_iff.mp v.2)
        rw [hc0, map_zero, add_zero, mul_comm v.1.toPoly.divX Polynomial.X] at hm
        exact hm
      map_add' := fun x y ↦ by
        apply Subtype.ext; apply OmegaVir.ext; simp [mul_add]
      map_smul' := fun c x ↦ by
        apply Subtype.ext; apply OmegaVir.ext
        change Polynomial.X * (c • x).toPoly = (c • (⟨⟨Polynomial.X * x.toPoly⟩,
          hmem x.toPoly⟩ : N)).1.toPoly
        rw [OmegaVir.toPoly_smul, LieSubmodule.coe_smul, OmegaVir.toPoly_smul,
          Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
        ring }
  have heIso : N ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam 1 hlam :=
    { toFun := eInv.symm
      invFun := eInv
      left_inv := eInv.symm.left_inv
      right_inv := eInv.symm.right_inv
      map_add' := eInv.symm.map_add'
      map_smul' := eInv.symm.map_smul'
      map_lie' := fun {x v} ↦ by
        apply eInv.injective
        simp only [LinearEquiv.apply_symm_apply]
        have hv : v = eInv (eInv.symm v) := (eInv.apply_symm_apply v).symm
        conv_lhs => rw [hv]
        set w := eInv.symm v
        have hx : x = Finsupp.linearCombination ℂ Vir.basis (Vir.basis.repr x) :=
          (Vir.basis.linearCombination_repr x).symm
        rw [hx]
        induction (Vir.basis.repr x) using Finsupp.induction_linear with
        | zero => simp [zero_lie]
        | add a b ha hb =>
          simp only [map_add, add_lie]
          rw [ha, hb]
        | single i c =>
          simp only [Finsupp.linearCombination_single, Vir.basis_apply, smul_lie, map_smul]
          congr 1
          apply Subtype.ext
          apply OmegaVir.ext
          change (⁅Vir.gen i, (eInv w : OmegaVir lam 0 hlam)⁆).toPoly =
            Polynomial.X * (⁅Vir.gen i, w⁆).toPoly
          have he : ((eInv w : N) : OmegaVir lam 0 hlam).toPoly = Polynomial.X * w.toPoly := rfl
          rw [OmegaVir.toPoly_bracket_gen, OmegaVir.toPoly_bracket_gen, he, Polynomial.mul_comp,
            Polynomial.X_comp]
          simp only [mul_zero, map_zero, sub_zero]
          calc
            Polynomial.C (lam ^ i) * Polynomial.X *
                ((Polynomial.X - Polynomial.C (i : ℂ)) *
                  w.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ)))
                = Polynomial.X *
                    (Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * 1)) *
                      w.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ))) := by
                  rw [mul_one]; ring }
  refine ⟨⟨heIso⟩, ?_, ?_⟩
  · let eval0 : OmegaVir lam 0 hlam →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v.toPoly.coeff 0
        map_add' := fun u v ↦ by simp
        map_smul' := fun c v ↦ by simp [Polynomial.smul_eq_C_mul] }
    have hker : LinearMap.ker eval0 = (N : Submodule ℂ (OmegaVir lam 0 hlam)) := by
      ext v
      change v.toPoly.coeff 0 = 0 ↔ v ∈ OmegaVir.tSubmodule lam hlam
      rw [OmegaVir.mem_tSubmodule_iff]
      exact Polynomial.X_dvd_iff.symm
    have hsurj : Function.Surjective eval0 := fun c ↦
      ⟨⟨Polynomial.C c⟩, Polynomial.coeff_C_zero⟩
    have hquot : (OmegaVir lam 0 hlam ⧸ N) ≃ₗ[ℂ] ℂ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (LinearMap.quotKerEquivOfSurjective eval0 hsurj)
    rw [hquot.rank_eq]
    exact CommSemiring.rank_self ℂ
  · constructor
    intro x q
    induction q using Quotient.inductionOn' with
    | h v =>
      rw [LieSubmodule.Quotient.is_quotient_mk]
      exact LieSubmodule.Quotient.mk_eq_zero'.mpr (omegaVir_lie_mem_tSubmodule x v)

private lemma omegaVir_iso_iff (lam₁ α₁ lam₂ α₂ : ℂ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    Nonempty (OmegaVir lam₁ α₁ h₁ ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam₂ α₂ h₂) ↔ lam₁ = lam₂ ∧ α₁ = α₂ := by
  constructor
  · rintro ⟨ψ⟩
    let u := MvPolynomial.uniqueAlgEquiv ℂ Unit
    let e₁ : OmegaVir lam₁ α₁ h₁ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaVir.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    let e₂ : OmegaVir lam₂ α₂ h₂ ≃ₗ[ℂ] MvPolynomial Unit ℂ :=
      OmegaVir.toPolyLinearEquiv.trans u.symm.toLinearEquiv
    have hXu : u.symm Polynomial.X = MvPolynomial.X () := by
      apply u.injective; simp [u]
    have he₁ : ∀ (k : Unit) (x : OmegaVir lam₁ α₁ h₁),
        e₁ ⁅Vir.gen 0, x⁆ = MvPolynomial.X k * e₁ x := fun k x ↦ by
      cases k
      have h0 : (⁅Vir.gen 0, x⁆).toPoly = Polynomial.X * x.toPoly := by
        rw [OmegaVir.toPoly_bracket_gen]; simp
      change u.symm (⁅Vir.gen 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    have he₂ : ∀ (k : Unit) (x : OmegaVir lam₂ α₂ h₂),
        e₂ ⁅Vir.gen 0, x⁆ = MvPolynomial.X k * e₂ x := fun k x ↦ by
      cases k
      have h0 : (⁅Vir.gen 0, x⁆).toPoly = Polynomial.X * x.toPoly := by
        rw [OmegaVir.toPoly_bracket_gen]; simp
      change u.symm (⁅Vir.gen 0, x⁆).toPoly = MvPolynomial.X () * u.symm x.toPoly
      rw [h0, map_mul, hXu]
    obtain ⟨c, -, hc⟩ := LieModule.exists_units_eq_smul_of_lieModuleEquiv he₁ he₂ ψ
    have hpoly : ∀ p : Polynomial ℂ,
        (ψ (⟨p⟩ : OmegaVir lam₁ α₁ h₁)).toPoly = (c : ℂ) • p := fun p ↦ by
      have hcp := hc (u.symm p)
      have hsym : e₁.symm (u.symm p) = (⟨p⟩ : OmegaVir lam₁ α₁ h₁) := by
        change OmegaVir.ofPoly (u (u.symm p)) = ⟨p⟩
        rw [u.apply_symm_apply]; rfl
      rw [hsym] at hcp
      change u.symm (ψ ⟨p⟩).toPoly = (c : ℂ) • u.symm p at hcp
      rw [← map_smul] at hcp
      exact u.symm.injective hcp
    have hpsi1 : (ψ (⟨1⟩ : OmegaVir lam₁ α₁ h₁)).toPoly = Polynomial.C (c : ℂ) := by
      rw [hpoly 1, Polynomial.smul_eq_C_mul, mul_one]
    have hlie := congrArg (fun v : OmegaVir lam₂ α₂ h₂ ↦ v.toPoly)
      (ψ.map_lie' (x := Vir.gen 1) (m := (⟨1⟩ : OmegaVir lam₁ α₁ h₁)))
    change (ψ ⁅Vir.gen 1, (⟨1⟩ : OmegaVir lam₁ α₁ h₁)⁆).toPoly =
      (⁅Vir.gen 1, ψ (⟨1⟩ : OmegaVir lam₁ α₁ h₁)⁆).toPoly at hlie
    have hbr1 : ⁅Vir.gen 1, (⟨1⟩ : OmegaVir lam₁ α₁ h₁)⁆ =
        ⟨(⁅Vir.gen 1, (⟨1⟩ : OmegaVir lam₁ α₁ h₁)⁆).toPoly⟩ := rfl
    rw [hbr1, hpoly, OmegaVir.toPoly_bracket_gen, OmegaVir.toPoly_bracket_gen, hpsi1] at hlie
    simp only [Int.cast_one, one_mul, zpow_one, Polynomial.one_comp, mul_one,
      Polynomial.C_comp, Polynomial.smul_eq_C_mul] at hlie
    have hmul : Polynomial.C (c : ℂ) *
        (Polynomial.C lam₁ * (Polynomial.X - Polynomial.C α₁)) =
        Polynomial.C (c : ℂ) *
        (Polynomial.C lam₂ * (Polynomial.X - Polynomial.C α₂)) := by
      rw [hlie]
      ring
    have hceq : Polynomial.C lam₁ * (Polynomial.X - Polynomial.C α₁) =
        Polynomial.C lam₂ * (Polynomial.X - Polynomial.C α₂) :=
      mul_left_cancel₀ (Polynomial.C_ne_zero.mpr c.ne_zero) hmul
    rw [mul_sub, mul_sub] at hceq
    have hlead := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hceq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, mul_zero, sub_zero] at hlead
    have hconst := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hceq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      zero_sub, Polynomial.coeff_C_zero, neg_inj] at hconst
    refine ⟨hlead, mul_left_cancel₀ h₁ ?_⟩
    rwa [← hlead] at hconst
  · rintro ⟨rfl, rfl⟩
    exact ⟨LieModuleEquiv.refl⟩

/-- Simplicity, unique proper submodule of $\Omega_{\mathrm{Vir}}(\lambda, 0)$, and isomorphism
classification of $\Omega_{\mathrm{Vir}}(\lambda, \alpha)$. -/
theorem lemm_13 :
    (∀ (lam α : ℂ) (hlam : lam ≠ 0),
      LieModule.IsIrreducible ℂ Vir (OmegaVir lam α hlam) ↔ α ≠ 0) ∧
    (∀ (lam : ℂ) (hlam : lam ≠ 0),
      ∃! N : LieSubmodule ℂ Vir (OmegaVir lam 0 hlam), N ≠ ⊥ ∧ N ≠ ⊤) ∧
    (∀ (lam : ℂ) (hlam : lam ≠ 0),
      let N := OmegaVir.tSubmodule lam hlam
      Nonempty (N ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam 1 hlam) ∧
        Module.rank ℂ (OmegaVir lam 0 hlam ⧸ N) = 1 ∧
        LieModule.IsTrivial Vir (OmegaVir lam 0 hlam ⧸ N)) ∧
    (∀ (lam₁ α₁ lam₂ α₂ : ℂ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0),
      Nonempty (OmegaVir lam₁ α₁ h₁ ≃ₗ⁅ℂ,Vir⁆ OmegaVir lam₂ α₂ h₂) ↔
        lam₁ = lam₂ ∧ α₁ = α₂) := by
  refine ⟨fun lam α hlam ↦ ⟨fun hirr h0 ↦ ?_, omegaVir_irreducible_of_ne_zero lam α hlam⟩,
    omegaVir_unique_submodule_zero, ?_, omegaVir_iso_iff⟩
  · subst h0
    obtain ⟨N, ⟨hbot, htop⟩, _⟩ := omegaVir_unique_submodule_zero lam hlam
    rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
    · exact hbot rfl
    · exact htop rfl
  · intro lam hlam
    exact omegaVir_zero_sub_iso_one lam hlam

/-- Non-degenerate concrete witness for `OmegaVir`: for `(λ, α) = (2, 3)` and `(2, 0)`,
`OmegaVir 2 3 _` is free of rank `1` over `U(cartanVir)`, irreducible over `Vir`, has nontrivial
`Vir`-action (`⁅Vir.gen 1, ⟨X⟩⁆ ≠ 0`), and at `α = 0` has the nontrivial proper submodule
`OmegaVir.tSubmodule 2 _` (`¬ LieModule.IsIrreducible ℂ Vir (OmegaVir 2 0 _)`). -/
theorem omegaVir_witness :
    let h2 : (2 : ℂ) ≠ 0 := by norm_num
    IsFreeRankOne Vir Vir.cartanVir (OmegaVir 2 3 h2) ∧
      LieModule.IsIrreducible ℂ Vir (OmegaVir 2 3 h2) ∧
      ⁅Vir.gen 1, (⟨Polynomial.X⟩ : OmegaVir 2 3 h2)⁆ ≠ 0 ∧
      (OmegaVir.tSubmodule 2 h2 ≠ ⊥ ∧ OmegaVir.tSubmodule 2 h2 ≠ ⊤) ∧
      ¬ LieModule.IsIrreducible ℂ Vir (OmegaVir 2 0 h2) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  refine ⟨OmegaVir.isFreeRankOne, (lemm_13.1 2 3 h2).mpr (by norm_num), ?_,
    ⟨OmegaVir.tSubmodule_ne_bot 2 h2, OmegaVir.tSubmodule_ne_top 2 h2⟩, ?_⟩
  · intro h0
    have hev := congrArg (fun v : OmegaVir 2 3 h2 ↦ v.toPoly.eval 0) h0
    rw [OmegaVir.toPoly_bracket_gen] at hev
    simp only [Int.cast_one, one_mul, zpow_one, OmegaVir.toPoly_zero, Polynomial.eval_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_comp, zero_sub] at hev
    norm_num at hev
  · rw [lemm_13.1]
    simp

end Papers.arxiv_2403_04213
