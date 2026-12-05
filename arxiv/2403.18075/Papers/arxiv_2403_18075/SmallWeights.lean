module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.PrimewiseHelpers

/-!
# Depth-$1$ and Depth-$2$ Evaluations of Finite Euler Sums and Finite Multiple $T$- and $S$-Values

This module formalizes the depth-$1$ evaluations (`\eqref{equ:FESdepth1odd}`, lines 600--609) and
odd-weight depth-$2$ evaluations (`\eqref{equ:DblFMSTVs}`, lines 613--615) of Jianqiang Zhao,
*Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values*
(`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

private lemma zmodOf_eq_ratCast {p : ℕ} [Fact p.Prime] (x : ℚ) :
    Rat.zmodOf p x = (x : ZMod p) := by
  rw [Rat.zmodOf_def, Rat.cast_def, div_eq_mul_inv]

/-! ### Section 1: Depth-1 Evaluations (`\eqref{equ:FESdepth1odd}`) -/

section DepthOneEvaluations

/-- Depth-$1$ vanishing of finite Euler sums at positive indices (`\eqref{equ:FESdepth1odd}`):
$\zeta_{\mathcal{A}}(s) = 0$ for all $s \in \mathbb{N}_+$. -/
@[simp, grind =]
theorem finiteEulerSum_singleton_pos (s : ℕ+) : finiteEulerSum [.pos s] = 0 := by
  have hmap : finiteEulerSum [.pos s] = finiteEulerSum ([s].map SignedIndex.pos) := rfl
  rw [hmap, finiteEulerSum_map_pos_eq_finiteMultipleZetaList]
  simp only [List.map_cons, List.map_nil, List.reverse_singleton,
    finiteMultipleZetaList_singleton]
  exact finiteMultipleZeta_depth_one_of_pos ![s.1] s.2

/-- Depth-$1$ evaluation at $\overline{1}$ (`\eqref{equ:FESdepth1odd}`):
$\zeta_{\mathcal{A}}(\overline{1}) = -2\mathtt{q}_2$. -/
theorem finiteEulerSum_singleton_neg_one :
    finiteEulerSum [.neg 1] = (-2 : ℚ) • fermatQuotientTwo := by
  rw [finiteEulerSum_def, fermatQuotientTwo_eq_mkKanekoZagier_rat, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp2 ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp2 ⊢
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp1_eq : p - 1 = 2 * ((p - 1) / 2) := by omega
  simp only [hp3, ↓reduceIte]
  rw [descTruncatedEulerSum_singleton (ZMod p) hp.pos, hp1_eq]
  simp only [signedIndexRingSign_def, SignedIndex.neg_abs, PNat.val_ofNat, pow_one, div_eq_mul_inv]
  rw [sum_Icc_two_mul_neg_one_pow ((p - 1) / 2) (fun k ↦ ((k : ZMod p)⁻¹))]
  have hfull : (∑ k ∈ Finset.Icc 1 (2 * ((p - 1) / 2)), ((k : ZMod p)⁻¹)) = 0 := by
    have h0 := truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero (p := p) ![1]
      (by simp) (by simp; omega)
    rw [truncatedMultipleHarmonicSum_depth_one, Matrix.cons_val_zero, hp1_eq] at h0
    simpa using h0
  have hev : 2 * (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (((2 * j : ℕ) : ZMod p)⁻¹)) =
      ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((j : ZMod p)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd; omega
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  rw [hfull, sub_zero, hev]
  have hharmQ : Rat.zmodOf p (harmonic ((p - 1) / 2)) =
      ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((j : ZMod p)⁻¹) := by
    rw [harmonic, Rat.zmodOf_sum, Finset.range_eq_Ico]
    · symm
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := (Finset.mem_Icc.mp hj₁).1; have := (Finset.mem_Icc.mp hj₂).1; omega)
        (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Ico.mp hm; omega⟩,
          Nat.add_sub_cancel m 1⟩)
        (fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
      have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      have hjcop : j.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hj1 hd; omega).symm
      rw [hsub, Rat.zmodOf_natCast_inv (by omega) hjcop]
    · intro i hi
      have hip : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hcop : (i + 1).Coprime p :=
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop (a := 1) (by simp)).1
  rw [← hharmQ]
  have hq2_nat : ∃ q : ℕ, NumberTheory.fermatQuotientRat p 2 = (q : ℚ) := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
      have hflt := ZMod.pow_card_sub_one_eq_one (p := p) (a := (2 : ZMod p)) (by
        intro h0
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hd; omega)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hflt, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    rw [NumberTheory.fermatQuotientRat_def, div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hnat : ((2 ^ (p - 1) - 1 : ℕ) : ℚ) = ((p * q : ℕ) : ℚ) := congrArg Nat.cast hq
    simpa [Nat.cast_sub h1, mul_comm] using hnat
  obtain ⟨q, hq_eq⟩ := hq2_nat
  have hlehmer := (NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient
    (p := p) (by omega)).of_dvd (dvd_pow_self p two_ne_zero)
  have hq2_int : Rat.IsModIntegral p (NumberTheory.fermatQuotientRat p 2) :=
    hq_eq ▸ Rat.isModIntegral_natCast p q
  have hm2_int : Rat.IsModIntegral p (-2 : ℚ) := by
    simp
  have hrhs_int : Rat.IsModIntegral p (-2 * NumberTheory.fermatQuotientRat p 2 +
      (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) :=
    (hm2_int.mul hq2_int).add ((Rat.isModIntegral_natCast p p).mul (hq2_int.pow 2))
  have hqeq : Rat.zmodOf p (harmonic ((p - 1) / 2)) =
      Rat.zmodOf p (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) :=
    (Rat.qModEq_iff_zmodOf_eq
      (NumberTheory.isModIntegral_harmonic_of_lt hp (by omega)) hrhs_int).mp hlehmer
  have hm2 : Rat.zmodOf p (-2 : ℚ) = (-2 : ZMod p) := by
    simpa using Rat.zmodOf_intCast p (-2)
  rw [hqeq, Rat.zmodOf_add (hm2_int.mul hq2_int)
      ((Rat.isModIntegral_natCast p p).mul (hq2_int.pow 2)),
    zmodOf_mul hm2_int hq2_int,
    zmodOf_mul (Rat.isModIntegral_natCast p p) (hq2_int.pow 2),
    hm2, Rat.zmodOf_natCast, ZMod.natCast_self, zero_mul, add_zero, hq_eq,
    Rat.zmodOf_natCast, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast]

/-- Depth-$1$ evaluation at $\overline{s}$ for $s \ge 2$ (`\eqref{equ:FESdepth1odd}`):
$\zeta_{\mathcal{A}}(\overline{s}) = 2(2^{1 - s} - 1)\beta_s$. -/
theorem finiteEulerSum_singleton_neg_of_two_le {s : ℕ+} (hs : 2 ≤ (s : ℕ)) :
    finiteEulerSum [.neg s] =
      (2 * ((2 : ℚ) / (2 : ℚ) ^ (s : ℕ) - 1)) • bernoulliKanekoZagier s := by
  rw [finiteEulerSum_def, bernoulliKanekoZagier_def, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_gt ((s : ℕ) + 1) fun p hp_gt ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp_gt
  have hs_lt : (s : ℕ) < p := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp1_eq : p - 1 = 2 * ((p - 1) / 2) := by omega
  have h2_ndvd : ¬ (p ∣ 2) := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ h2_ndvd ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
  rw [descTruncatedEulerSum_singleton (ZMod p) hp.pos, hp1_eq]
  simp only [signedIndexRingSign_def, SignedIndex.neg_abs, div_eq_mul_inv]
  rw [sum_Icc_two_mul_neg_one_pow ((p - 1) / 2) (fun k ↦ (((k : ZMod p) ^ (s : ℕ))⁻¹))]
  have hfull :
      (∑ k ∈ Finset.Icc 1 (2 * ((p - 1) / 2)), (((k : ZMod p) ^ (s : ℕ))⁻¹)) = 0 := by
    have h0 := truncatedMultipleHarmonicSum_zmod_depth_one_eq_zero (p := p) ![s.1]
      (by simp only [Fin.isValue, Matrix.cons_val_fin_one]; exact s.2)
      (by simp only [Fin.isValue, Matrix.cons_val_fin_one]; exact hp_gt)
    rw [truncatedMultipleHarmonicSum_depth_one, Matrix.cons_val_zero, hp1_eq] at h0
    exact h0
  rw [hfull, sub_zero]
  set m : ℕ := p - 1 - (s : ℕ)
  have hm1 : 1 ≤ m := by omega
  have hmp : m + 1 < p := by omega
  have h2m_inv : (((2 : ZMod p) ^ (s : ℕ))⁻¹) = (2 : ZMod p) ^ m := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show (s : ℕ) + m = p - 1 by dsimp [m]; omega,
      ZMod.pow_card_sub_one_eq_one h2ne]
  have hhalf_pow :
      (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((((2 * j : ℕ) : ZMod p) ^ (s : ℕ))⁻¹)) =
      (2 : ZMod p) ^ m * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ m := by
    rw [← h2m_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjp : j < p := by have := (Finset.mem_Icc.mp hj).2; omega
    have hjne : (j : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
      have := Nat.le_of_dvd hj1 hd; omega
    have hjinv : (((j : ZMod p) ^ (s : ℕ))⁻¹) = (j : ZMod p) ^ m := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show (s : ℕ) + m = p - 1 by dsimp [m]; omega,
        ZMod.pow_card_sub_one_eq_one hjne]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv, hjinv]
  rw [hhalf_pow]
  have h2m_sum :
      (2 : ZMod p) ^ m * (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ m) =
      (((2 ^ m : ℕ) : ZMod p) *
        (((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
          (Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ZMod p)) /
        ((m + 1 : ℕ) : ZMod p) := by
    have hfilt : (∑ x ∈ (Finset.range p).filter (fun x : ℕ ↦ (x : ℤ) ≡ 0 [ZMOD (2 : ℤ)]),
        (x : ℚ) ^ m) =
        (((2 ^ m * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), j ^ m : ℕ) : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum]
      let S := (Finset.range p).filter (fun x : ℕ ↦ (x : ℤ) ≡ 0 [ZMOD (2 : ℤ)])
      have h0mem : (0 : ℕ) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.pos, by simp [Int.ModEq]⟩
      have hsplit0 : ∑ x ∈ S, (x : ℚ) ^ m = ∑ x ∈ S.erase 0, (x : ℚ) ^ m := by
        rw [← Finset.add_sum_erase S _ h0mem, Nat.cast_zero, zero_pow (by omega : m ≠ 0), zero_add]
      rw [hsplit0]
      symm
      refine Finset.sum_bij (fun j _ ↦ 2 * j)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by have := (Finset.mem_Icc.mp hj).2; omega),
            by rw [Int.ModEq]; push_cast; omega⟩⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun x hx ↦ ?_)
        (fun j _ ↦ by rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring)
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
      rw [Finset.mem_filter, Finset.mem_range] at hxS
      have hx2 : x % 2 = 0 := by
        have hZ : (x : ℤ) % 2 = 0 := by simpa [Int.ModEq] using hxS.2
        omega
      refine ⟨x / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hsun := Bernoulli.sum_filter_modEq_pow m p (by decide : 0 < 2) 0
    simp only [Nat.cast_ofNat, Int.cast_zero] at hsun
    rw [hfilt] at hsun
    have hfract0 : Int.fract ((0 : ℚ) / 2) = 0 := by norm_num
    have hfractp : Int.fract (((0 - (p : ℤ) : ℤ) : ℚ) / 2) = 1 / 2 := by
      have hf := Rat.fract_intCast_div_natCast (0 - (p : ℤ)) (by decide : 0 < 2)
      have hmod2 : ((0 - (p : ℤ)) % (2 : ℤ)).toNat = 1 := by omega
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl, hmod2] at hf
      simpa using hf
    rw [hfract0, hfractp] at hsun
    have harg : (p : ℚ) / 2 + 1 / 2 = (p + 1 : ℚ) / 2 := by ring
    rw [harg] at hsun
    have hden_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hcross : (((m + 1) * (2 ^ m * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), j ^ m) : ℕ) : ℚ) =
        ((2 ^ m : ℕ) : ℚ) * ((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
          (Polynomial.bernoulli (m + 1)).eval 0) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hsun]
      field_simp [hden_ne]
    have hcast := congr_arg (Rat.zmodOf p) hcross
    have hB_half_int : Rat.IsModIntegral p
        ((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
          (Polynomial.bernoulli (m + 1)).eval 0) := by
      have hcr : Rat.IsModIntegral p
          (((2 ^ m : ℕ) : ℚ) * ((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
            (Polynomial.bernoulli (m + 1)).eval 0)) :=
        hcross ▸ Rat.isModIntegral_natCast p _
      have h2m_unit : Nat.Coprime (2 ^ m) p :=
        ((hp.coprime_iff_not_dvd.mpr h2_ndvd).symm).pow_left m
      have hinv_int : Rat.IsModIntegral p (((2 ^ m : ℕ) : ℚ)⁻¹) :=
        (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero m two_ne_zero) h2m_unit
          (a := 1) (by simp)).1
      have hmul_eq : ((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
          (Polynomial.bernoulli (m + 1)).eval 0) =
          (((2 ^ m : ℕ) : ℚ)⁻¹) *
            (((2 ^ m : ℕ) : ℚ) * ((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
              (Polynomial.bernoulli (m + 1)).eval 0)) := by
        have h2mQ : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [h2mQ]
      rw [hmul_eq]; exact hinv_int.mul hcr
    rw [Rat.zmodOf_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sum, zmodOf_mul (Rat.isModIntegral_natCast p (2 ^ m)) hB_half_int,
      Rat.zmodOf_natCast, zmodOf_eq_ratCast] at hcast
    simp only [Nat.cast_pow] at hcast
    have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h0
      have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega
    rw [eq_div_iff hm1_ne, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_comm ((2 : ZMod p) ^ m * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p) ^ m)
      ((m + 1 : ℕ) : ZMod p)).trans hcast
  have hbern_half :
      ((2 ^ m : ℕ) : ZMod p) *
        (((Polynomial.bernoulli (m + 1)).eval ((p + 1 : ℚ) / 2) -
          (Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ZMod p) =
      (1 - (2 : ZMod p) ^ (m + 1)) * (_root_.bernoulli (m + 1) : ZMod p) := by
    have hdup := bernoulliFun_duplication (m + 1) 0
    rw [zero_div, zero_add, bernoulliFun_eval_zero, bernoulliFun,
      show (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2 : ℚ) by norm_num,
      Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hdup
    have hBhalfQ : (2 : ℚ) ^ m * (Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ) =
        (1 - (2 : ℚ) ^ m) * _root_.bernoulli (m + 1) := by
      have h2m1 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hR : (((2 : ℚ) ^ m * (Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
          (((1 - (2 : ℚ) ^ m) * _root_.bernoulli (m + 1) : ℚ) : ℝ) := by
        push_cast
        simp only [RingHom.algebraMap_toAlgebra, eq_ratCast] at hdup
        have hlin : (((Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
            (2 - (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ (m + 1) * (_root_.bernoulli (m + 1) : ℝ) := by
          field_simp [h2m1] at hdup ⊢; linarith
        rw [hlin, pow_succ (2 : ℝ) m]; field_simp [h2m1]
      exact Rat.cast_injective hR
    have hsplit_arg : (p + 1 : ℚ) / 2 = (1 / 2 : ℚ) + ((p : ℚ) / 2) := by ring
    have happ := Polynomial.aeval_bernoulli_add (R := ℚ) (m + 1) (1 / 2 : ℚ) ((p : ℚ) / 2)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at happ
    rw [hsplit_arg, happ, Polynomial.bernoulli_eval_zero, Finset.sum_range_succ, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    have hB_idx : m + 1 = p - (s : ℕ) := by dsimp [m]; omega
    have hB_ndvd : ¬ (p ∣ (_root_.bernoulli (m + 1)).den) := by
      rw [hB_idx]; exact not_dvd_den_bernoulli_of_lt (by omega)
    have hBeval_int : Rat.IsModIntegral p ((Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ)) :=
      isModIntegral_bernoulli_eval_half p (m + 1) (by omega) (by omega)
    have hB0_int : Rat.IsModIntegral p (_root_.bernoulli (m + 1)) :=
      Rat.isModIntegral_iff.mpr ((hp.coprime_iff_not_dvd.mpr hB_ndvd).symm)
    have h2_unit : (2 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr h2_ndvd).symm
    have hhalf_int : Rat.IsModIntegral p (1 / 2 : ℚ) :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div two_ne_zero h2_unit (a := 1) (by simp)).1
    have hBhalfZ :
        ((2 ^ m : ℕ) : ZMod p) *
          (((Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ) : ℚ) : ZMod p) =
        (1 - (2 : ZMod p) ^ m) * (_root_.bernoulli (m + 1) : ZMod p) := by
      set B_eval : ℚ := (Polynomial.bernoulli (m + 1)).eval (1 / 2 : ℚ)
      have hBeval_cast := ratCast_zmod_of_mul_natCast
        (p := p) (n := 2 ^ m * (_root_.bernoulli (m + 1)).den)
        (q := B_eval) (a := (1 - (2 : ℤ) ^ m) * (_root_.bernoulli (m + 1)).num)
        (hp.prime.not_dvd_mul (fun hd ↦ h2_ndvd (hp.prime.dvd_of_dvd_pow hd)) hB_ndvd) (by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, mul_comm B_eval,
            hBhalfQ, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
            mul_assoc, Rat.mul_den_eq_num])
      rw [hBeval_cast, ratCast_zmod_eq_num_mul_den_inv p (_root_.bernoulli (m + 1)),
        Nat.cast_mul, mul_inv, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
        Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have h2m_ne : (2 : ZMod p) ^ m ≠ 0 := pow_ne_zero m h2ne
      field_simp [h2m_ne]
    have htail_int : Rat.IsModIntegral p (∑ x ∈ Finset.range (m + 1),
        ((m + 1).choose x : ℚ) * (Polynomial.bernoulli x).eval (1 / 2 : ℚ) *
          ((p : ℚ) / 2) ^ (m + 1 - x)) := by
      refine Rat.isModIntegral_sum _ _ fun x hx ↦ ?_
      have hx_lt : x < m + 1 := Finset.mem_range.mp hx
      have hp2_int : Rat.IsModIntegral p ((p : ℚ) / 2) := by
        rw [div_eq_mul_inv, ← one_div]; exact (Rat.isModIntegral_natCast p p).mul hhalf_int
      exact ((Rat.isModIntegral_natCast p _).mul
        (isModIntegral_bernoulli_eval_half p x (by omega) (by omega))).mul (hp2_int.pow _)
    have htail_x :
        Rat.zmodOf p (∑ x ∈ Finset.range (m + 1),
          ((m + 1).choose x : ℚ) * (Polynomial.bernoulli x).eval (1 / 2 : ℚ) *
            ((p : ℚ) / 2) ^ (m + 1 - x)) = 0 := by
      have hterm_eq : ∀ x ∈ Finset.range (m + 1),
          ((m + 1).choose x : ℚ) * (Polynomial.bernoulli x).eval (1 / 2 : ℚ) *
            ((p : ℚ) / 2) ^ (m + 1 - x) =
          (p : ℚ) * (((m + 1).choose x : ℚ) *
            (Polynomial.bernoulli x).eval (1 / 2 : ℚ) *
            ((p : ℚ) ^ (m - x) / (2 : ℚ) ^ (m + 1 - x))) := by
        intro x hx
        have hx_lt : x < m + 1 := Finset.mem_range.mp hx
        rw [div_pow, show m + 1 - x = (m - x) + 1 by omega, pow_succ]
        ring
      have hfactor_int : Rat.IsModIntegral p (∑ x ∈ Finset.range (m + 1),
          ((m + 1).choose x : ℚ) * (Polynomial.bernoulli x).eval (1 / 2 : ℚ) *
            ((p : ℚ) ^ (m - x) / (2 : ℚ) ^ (m + 1 - x))) := by
        refine Rat.isModIntegral_sum _ _ fun x hx ↦ ?_
        have hx_lt : x < m + 1 := Finset.mem_range.mp hx
        have hdiv_int : Rat.IsModIntegral p ((p : ℚ) ^ (m - x) / (2 : ℚ) ^ (m + 1 - x)) := by
          rw [div_eq_mul_inv, ← inv_pow, show (2 : ℚ)⁻¹ = 1 / 2 by norm_num]
          exact ((Rat.isModIntegral_natCast p p).pow _).mul (hhalf_int.pow _)
        exact ((Rat.isModIntegral_natCast p _).mul
          (isModIntegral_bernoulli_eval_half p x (by omega) (by omega))).mul hdiv_int
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
        zmodOf_mul (Rat.isModIntegral_natCast p p) hfactor_int,
        Rat.zmodOf_natCast, ZMod.natCast_self, zero_mul]
    change ((2 ^ m : ℕ) : ZMod p) * Rat.zmodOf p _ = _
    rw [zmodOf_sub (htail_int.add hBeval_int) hB0_int,
      Rat.zmodOf_add htail_int hBeval_int, htail_x, zero_add,
      zmodOf_eq_ratCast, zmodOf_eq_ratCast, mul_sub, hBhalfZ,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring
  have hm1_zmod : ((m + 1 : ℕ) : ZMod p) = -((s : ℕ) : ZMod p) := by
    have hp_eq : (m + 1) + (s : ℕ) = p := by dsimp [m]; omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hp_eq
    rw [Nat.cast_add, ZMod.natCast_self] at hcast
    linear_combination hcast
  have hB_idx : m + 1 = p - (s : ℕ) := by dsimp [m]; omega
  rw [h2m_sum, hbern_half, hm1_zmod, pow_succ, ← h2m_inv, hB_idx]
  have hs_ne : ((s : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ (s : ℕ) := (ZMod.natCast_eq_zero_iff (s : ℕ) p).mp h0
    have hle := Nat.le_of_dvd s.2 hd
    exact Nat.not_lt_of_ge hle hs_lt
  have h2s_ne : (2 : ZMod p) ^ (s : ℕ) ≠ 0 := pow_ne_zero (s : ℕ) h2ne
  have hcoeff1 :
      (((2 * (2 * ((2 : ℚ) ^ (s : ℕ))⁻¹ - 1) : ℚ) : ZMod p)) =
      2 * (2 * (((2 : ZMod p) ^ (s : ℕ))⁻¹) - 1) := by
    have h2s_ndvd : ¬ (p ∣ 2 ^ (s : ℕ)) := fun hd ↦
      h2_ndvd (hp.prime.dvd_of_dvd_pow hd)
    have hc := ratCast_zmod_of_mul_natCast (p := p) (n := 2 ^ (s : ℕ))
      (q := 2 * (2 * ((2 : ℚ) ^ (s : ℕ))⁻¹ - 1))
      (a := 2 * (2 - (2 : ℤ) ^ (s : ℕ))) h2s_ndvd (by
        have h2sQ : (2 : ℚ) ^ (s : ℕ) ≠ 0 := by positivity
        push_cast; field_simp [h2sQ])
    rw [hc, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_ofNat, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2s_ne]
  rw [hcoeff1]
  field_simp [hs_ne, h2s_ne]
  ring

/-- Depth-$1$ finite multiple $S$-value evaluation (`\eqref{equ:FESdepth1odd}`):
$S_{\mathcal{A}}(s) = \frac{1}{2}\zeta_{\mathcal{A}}(\overline{s})$ for all $s \in \mathbb{N}_+$. -/
theorem finiteMultipleS_singleton (s : ℕ+) :
    finiteMultipleS [(s : ℕ)] = (1 / 2 : ℚ) • finiteEulerSum [.neg s] := by
  have hmap : finiteMultipleS [(s : ℕ)] = finiteMultipleS ([s].map PNat.val) := rfl
  rw [hmap, finiteMultipleS_eq_sum_signs [s]]
  change (1 / 2 ^ 1 : ℚ) • ∑ σ : Fin 1 → Bool, _ = _
  let e1 := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e1
    (fun σ ↦ sSignWeight σ • finiteEulerSum (signedListOfSigns [s] σ))
    (fun b : Bool ↦ sSignWeight (e1.symm b) • finiteEulerSum (signedListOfSigns [s] (e1.symm b)))
    (fun σ ↦ by simp [Equiv.symm_apply_apply]),
    Fintype.sum_bool]
  have h1 : ∀ b : Bool, sSignWeight (e1.symm b) = 1 :=
    fun b ↦ by cases b <;> simp [sSignWeight_def]
  have h2 : ∀ b : Bool, signedListOfSigns [s] (e1.symm b) =
      [if b then .neg s else .pos s] :=
    fun b ↦ by cases b <;> simp [signedListOfSigns_def, e1]
  simp [h1, h2]

/-- Depth-$1$ finite multiple $T$-value evaluation (`\eqref{equ:FESdepth1odd}`):
$T_{\mathcal{A}}(s) = -\frac{1}{2}\zeta_{\mathcal{A}}(\overline{s}) = -S_{\mathcal{A}}(s)$
for all $s \in \mathbb{N}_+$. -/
theorem finiteMultipleT_singleton (s : ℕ+) :
    finiteMultipleT [(s : ℕ)] = -(1 / 2 : ℚ) • finiteEulerSum [.neg s] := by
  have hmap : finiteMultipleT [(s : ℕ)] = finiteMultipleT ([s].map PNat.val) := rfl
  rw [hmap, finiteMultipleT_eq_sum_signs [s]]
  change (1 / 2 ^ 1 : ℚ) • ∑ σ : Fin 1 → Bool, _ = _
  let e1 := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e1
    (fun σ ↦ tSignWeight σ • finiteEulerSum (signedListOfSigns [s] σ))
    (fun b : Bool ↦ tSignWeight (e1.symm b) • finiteEulerSum (signedListOfSigns [s] (e1.symm b)))
    (fun σ ↦ by simp [Equiv.symm_apply_apply]),
    Fintype.sum_bool]
  have h1 : ∀ b : Bool, tSignWeight (e1.symm b) = if b then -1 else 1 :=
    fun b ↦ by cases b <;> simp [tSignWeight_def, e1]
  have h2 : ∀ b : Bool, signedListOfSigns [s] (e1.symm b) =
      [if b then .neg s else .pos s] :=
    fun b ↦ by cases b <;> simp [signedListOfSigns_def, e1]
  simp [h1, h2, neg_smul]

/-- Explicit piecewise evaluations of $S_{\mathcal{A}}(s)$ and $T_{\mathcal{A}}(s)$ at depth $1$
(`\eqref{equ:FESdepth1odd}`): $S_{\mathcal{A}}(1) = -T_{\mathcal{A}}(1) = -\mathtt{q}_2$ and
$S_{\mathcal{A}}(s) = -T_{\mathcal{A}}(s) = (2^{1 - s} - 1)\beta_s$ for $s \ge 2$. -/
theorem finiteMultipleS_singleton_one : finiteMultipleS [1] = -fermatQuotientTwo := by
  have h := finiteMultipleS_singleton 1
  rw [PNat.val_ofNat, finiteEulerSum_singleton_neg_one, smul_smul] at h
  norm_num at h
  exact h

theorem finiteMultipleT_singleton_one : finiteMultipleT [1] = fermatQuotientTwo := by
  have h := finiteMultipleT_singleton 1
  rw [PNat.val_ofNat, finiteEulerSum_singleton_neg_one, smul_smul] at h
  norm_num at h
  exact h

theorem finiteMultipleS_singleton_of_two_le {s : ℕ+} (hs : 2 ≤ (s : ℕ)) :
    finiteMultipleS [(s : ℕ)] =
      ((2 : ℚ) / (2 : ℚ) ^ (s : ℕ) - 1) • bernoulliKanekoZagier s := by
  rw [finiteMultipleS_singleton, finiteEulerSum_singleton_neg_of_two_le hs, smul_smul]
  congr 1; ring

theorem finiteMultipleT_singleton_of_two_le {s : ℕ+} (hs : 2 ≤ (s : ℕ)) :
    finiteMultipleT [(s : ℕ)] =
      -((2 : ℚ) / (2 : ℚ) ^ (s : ℕ) - 1) • bernoulliKanekoZagier s := by
  rw [finiteMultipleT_singleton, finiteEulerSum_singleton_neg_of_two_le hs, smul_smul]
  congr 1; ring

end DepthOneEvaluations

/-! ### Section 2: Depth-2 Evaluations (`\eqref{equ:DblFMSTVs}`) -/

section DepthTwoEvaluations

/-- Depth-$2$ mixed-sign finite Euler sum evaluation when $a + b$ is odd:
$\zeta_{\mathcal{A}}(\overline{a}, b) = -\frac{1}{2}\zeta_{\mathcal{A}}(\overline{a + b})$. -/
private theorem finiteEulerSum_neg_pos_of_odd_add {a b : ℕ+}
    (hab : Odd ((a : ℕ) + (b : ℕ))) :
    finiteEulerSum [.neg a, .pos b] =
      -(1 / 2 : ℚ) • finiteEulerSum [.neg ⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩] := by
  have hst := finiteEulerSum_singleton_mul_singleton (.neg a) (.pos b)
  rw [finiteEulerSum_singleton_pos, mul_zero] at hst
  have hrev := finiteEulerSum_pair_reverse (.pos b) (.neg a)
  simp only [signedIndexRingSign_def, SignedIndex.pos_abs, SignedIndex.neg_abs, one_mul, neg_mul,
    Nat.add_comm (b : ℕ) (a : ℕ), hab.neg_one_pow, neg_neg, one_smul] at hrev
  rw [hrev] at hst
  change 0 = finiteEulerSum [.neg a, .pos b] + finiteEulerSum [.neg a, .pos b] +
    finiteEulerSum [.neg ⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩] at hst
  have h2 : (2 : ℚ) • finiteEulerSum [.neg a, .pos b] =
      -finiteEulerSum [.neg ⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩] := by
    rw [two_smul]
    exact eq_neg_of_add_eq_zero_left (by linear_combination -hst)
  calc
    finiteEulerSum [.neg a, .pos b]
        = ((1 / 2 : ℚ) * (2 : ℚ)) • finiteEulerSum [.neg a, .pos b] := by norm_num
    _ = (1 / 2 : ℚ) • ((2 : ℚ) • finiteEulerSum [.neg a, .pos b]) :=
        (smul_smul (1 / 2 : ℚ) (2 : ℚ) _).symm
    _ = -(1 / 2 : ℚ) • finiteEulerSum [.neg ⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩] := by
        rw [h2, smul_neg, neg_smul]

/-- Depth-$2$ mixed-sign finite Euler sum evaluation when $a + b$ is odd:
$\zeta_{\mathcal{A}}(a, \overline{b}) = -\frac{1}{2}\zeta_{\mathcal{A}}(\overline{a + b})$. -/
private theorem finiteEulerSum_pos_neg_of_odd_add {a b : ℕ+}
    (hab : Odd ((a : ℕ) + (b : ℕ))) :
    finiteEulerSum [.pos a, .neg b] =
      -(1 / 2 : ℚ) • finiteEulerSum [.neg ⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩] := by
  have hba : Odd ((b : ℕ) + (a : ℕ)) := Nat.add_comm (a : ℕ) (b : ℕ) ▸ hab
  have hrev := finiteEulerSum_pair_reverse (.pos a) (.neg b)
  simp only [signedIndexRingSign_def, SignedIndex.pos_abs, SignedIndex.neg_abs, one_mul, neg_mul,
    hab.neg_one_pow, neg_neg, one_smul] at hrev
  rw [hrev, finiteEulerSum_neg_pos_of_odd_add hba]
  have hab_eq :
      (⟨(a : ℕ) + (b : ℕ), Nat.add_pos_left a.2 _⟩ : ℕ+) =
        ⟨(b : ℕ) + (a : ℕ), Nat.add_pos_left b.2 _⟩ :=
    Subtype.ext (Nat.add_comm (a : ℕ) (b : ℕ))
  rw [hab_eq]

/-- Symmetry $S_{\mathcal{A}}(a, b) = T_{\mathcal{A}}(a, b)$ at depth $2$ when $a + b$ is odd
(`\eqref{equ:DblFMSTVs}`). -/
theorem finiteMultipleS_pair_eq_finiteMultipleT_of_odd_add {a b : ℕ+}
    (hab : Odd ((a : ℕ) + (b : ℕ))) :
    finiteMultipleS [(a : ℕ), (b : ℕ)] = finiteMultipleT [(a : ℕ), (b : ℕ)] := by
  have hT := finiteMultipleT_eq_sum_signs [a, b]
  have hS := finiteMultipleS_eq_sum_signs [a, b]
  have hmapT : finiteMultipleT [(a : ℕ), (b : ℕ)] = finiteMultipleT ([a, b].map PNat.val) := rfl
  have hmapS : finiteMultipleS [(a : ℕ), (b : ℕ)] = finiteMultipleS ([a, b].map PNat.val) := rfl
  rw [hmapT, hT, hmapS, hS]
  congr 1
  have hlen : [a, b].length = 2 := rfl
  let e2 : (Fin [a, b].length → Bool) ≃ Bool × Bool :=
    { toFun := fun σ ↦ (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)
      invFun := fun p j ↦ if j.1 = 0 then p.1 else p.2
      left_inv := fun σ ↦ by
        ext j
        have hj : j.1 < 2 := by omega
        fin_cases j <;> rfl
      right_inv := fun p ↦ by cases p; rfl }
  have ht : ∀ p : Bool × Bool, tSignWeight (e2.symm p) = if p.2 then -1 else 1 := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [tSignWeight_def, Fin.prod_univ_two, e2]
  have hs : ∀ p : Bool × Bool, sSignWeight (e2.symm p) = if p.1 then -1 else 1 := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [sSignWeight_def, Fin.prod_univ_two, e2]
  have hl : ∀ p : Bool × Bool, signedListOfSigns [a, b] (e2.symm p) =
      [if p.1 then .neg a else .pos a, if p.2 then .neg b else .pos b] := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [signedListOfSigns_def, e2]
  rw [Fintype.sum_equiv e2
      (fun σ ↦ tSignWeight σ • finiteEulerSum (signedListOfSigns [a, b] σ))
      (fun p : Bool × Bool ↦
        tSignWeight (e2.symm p) • finiteEulerSum (signedListOfSigns [a, b] (e2.symm p)))
      (fun σ ↦ by simp [Equiv.symm_apply_apply]),
    Fintype.sum_equiv e2
      (fun σ ↦ sSignWeight σ • finiteEulerSum (signedListOfSigns [a, b] σ))
      (fun p : Bool × Bool ↦
        sSignWeight (e2.symm p) • finiteEulerSum (signedListOfSigns [a, b] (e2.symm p)))
      (fun σ ↦ by simp [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ht, hs, hl, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]
  rw [finiteEulerSum_neg_pos_of_odd_add hab, finiteEulerSum_pos_neg_of_odd_add hab]
  abel

/-- Depth-$2$ evaluation of $T_{\mathcal{A}}(a, b)$ when $w = a + b$ is odd
(`\eqref{equ:DblFMSTVs}`):
$$T_{\mathcal{A}}(a, b) = \frac{(-1)^a}{2}\left(1 - 2^{-w}\right)\binom{w}{a}\beta_w.$$ -/
theorem finiteMultipleT_pair_of_odd_add {a b : ℕ+} (hab : Odd ((a : ℕ) + (b : ℕ))) :
    finiteMultipleT [(a : ℕ), (b : ℕ)] =
      (((-1 : ℚ) ^ (a : ℕ) / 2) * (1 - 1 / (2 : ℚ) ^ ((a : ℕ) + (b : ℕ))) *
        (Nat.choose ((a : ℕ) + (b : ℕ)) (a : ℕ) : ℚ)) •
        bernoulliKanekoZagier ((a : ℕ) + (b : ℕ)) := by
  set w : ℕ := (a : ℕ) + (b : ℕ)
  have hw3 : 3 ≤ w := by
    have ha1 : 1 ≤ (a : ℕ) := a.2
    have hb1 : 1 ≤ (b : ℕ) := b.2
    rcases hab with ⟨r, hr⟩; omega
  rw [finiteMultipleT_def, bernoulliKanekoZagier_def, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_gt (w + 1) fun p hp_gt ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp_gt
  have ha_pos : 1 ≤ (a : ℕ) := a.2
  have hb_pos : 1 ≤ (b : ℕ) := b.2
  have hab_lt : (a : ℕ) + (b : ℕ) + 1 < p := hp_gt
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2_ndvd : ¬ (p ∣ 2) := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ h2_ndvd ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
  set N : ℕ := (p - 1) / 2 with hN_def
  have hp1_eq : p - 1 = 2 * N := by rw [hN_def]; omega
  rw [descTruncatedMultipleT_def]
  let idx0 : Fin [(a : ℕ), (b : ℕ)].length := ⟨0, by simp⟩
  let idx1 : Fin [(a : ℕ), (b : ℕ)].length := ⟨1, by simp⟩
  let ePair : {n : DescBoundedTuple p [(a : ℕ), (b : ℕ)].length // IsMultipleTParity n.1} ≃
      Σ k₀ : Finset.Icc 1 N, Finset.range k₀.1 :=
    { toFun := fun n ↦
        have hn0_ev : n.1.1 idx0 % 2 = 0 := by
          simpa [IsMultipleTParity_def, idx0] using n.2 idx0
        have hn1_odd : n.1.1 idx1 % 2 = 1 := by
          simpa [IsMultipleTParity_def, idx1] using n.2 idx1
        have hn_lt : n.1.1 idx1 < n.1.1 idx0 :=
          n.1.2.1 (show idx0 < idx1 by simp [idx0, idx1])
        have hn0_pos : 0 < n.1.1 idx0 := (n.1.2.2 idx0).1
        have hn0_hi : n.1.1 idx0 < p := (n.1.2.2 idx0).2
        let k₀ : Finset.Icc 1 N := ⟨n.1.1 idx0 / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        ⟨k₀, ⟨n.1.1 idx1 / 2, Finset.mem_range.mpr (by dsimp [k₀]; omega)⟩⟩
      invFun := fun q ↦
        have hk0_lo : 1 ≤ q.1.1 := (Finset.mem_Icc.mp q.1.2).1
        have hk0_hi : q.1.1 ≤ N := (Finset.mem_Icc.mp q.1.2).2
        have hk1_lt : q.2.1 < q.1.1 := Finset.mem_range.mp q.2.2
        ⟨⟨fun j ↦ if j.1 = 0 then 2 * q.1.1 else 2 * q.2.1 + 1,
          fun i j hij ↦ by
            have hi : i.1 < 2 := by have := i.2; simp at this; omega
            have hj : j.1 < 2 := by have := j.2; simp at this; omega
            have hij' : i.1 < j.1 := hij
            have hi0 : i.1 = 0 := by omega
            have hj1 : j.1 ≠ 0 := by omega
            dsimp only
            rw [ite_eq_left hi0, ite_eq_right hj1]
            omega,
          fun i ↦ by
            have hi : i.1 < 2 := by have := i.2; simp at this; omega
            dsimp only
            split_ifs <;> omega⟩,
         fun j ↦ by
           have hj : j.1 < 2 := by have := j.2; simp at this; omega
           dsimp only [IsMultipleTParity_def, List.length_cons, List.length_nil]
           split_ifs with hj0 <;> omega⟩
      left_inv := fun n ↦ by
        have hn0_ev : n.1.1 idx0 % 2 = 0 := by
          simpa [IsMultipleTParity_def, idx0] using n.2 idx0
        have hn1_odd : n.1.1 idx1 % 2 = 1 := by
          simpa [IsMultipleTParity_def, idx1] using n.2 idx1
        have h0 : 2 * (n.1.1 idx0 / 2) = n.1.1 idx0 := by omega
        have h1 : 2 * (n.1.1 idx1 / 2) + 1 = n.1.1 idx1 := by omega
        ext j
        have hj : j.1 < 2 := by have := j.2; simp at this; omega
        by_cases hj0 : j.1 = 0
        · have hjeq : j = idx0 := Fin.ext hj0
          subst hjeq; dsimp only [idx0]; rw [ite_eq_left rfl]; exact h0
        · have h1eq : (1 : ℕ) = idx1.1 := rfl
          have hjeq : j = idx1 := Fin.ext (by omega)
          subst hjeq; dsimp only [idx1]; rw [ite_eq_right (by decide)]; exact h1
      right_inv := fun q ↦ by
        ext <;> dsimp only [idx0, idx1] <;> simp; omega }
  rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) _,
    Fintype.sum_equiv ePair
      (fun n : {n : DescBoundedTuple p [(a : ℕ), (b : ℕ)].length // IsMultipleTParity n.1} ↦
        ∏ j : Fin [(a : ℕ), (b : ℕ)].length, (((n.1.1 j : ZMod p) ^ [(a : ℕ), (b : ℕ)][j])⁻¹))
      (fun q : Σ k₀ : Finset.Icc 1 N, Finset.range k₀.1 ↦
        (((2 * q.1.1 : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ *
          (((2 * q.2.1 + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹)
      (fun n ↦ by
        have hn0_ev : n.1.1 idx0 % 2 = 0 := by
          simpa [IsMultipleTParity_def, idx0] using n.2 idx0
        have hn1_odd : n.1.1 idx1 % 2 = 1 := by
          simpa [IsMultipleTParity_def, idx1] using n.2 idx1
        have h0 : 2 * (n.1.1 idx0 / 2) = n.1.1 idx0 := by omega
        have h1 : 2 * (n.1.1 idx1 / 2) + 1 = n.1.1 idx1 := by omega
        simp only [List.length_cons, List.length_nil]
        rw [Fin.prod_univ_two]
        change (((n.1.1 idx0 : ZMod p) ^ (a : ℕ))⁻¹) * (((n.1.1 idx1 : ZMod p) ^ (b : ℕ))⁻¹) =
          (((2 * (n.1.1 idx0 / 2) : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ *
            (((2 * (n.1.1 idx1 / 2) + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹
        rw [h0, h1]),
    Fintype.sum_sigma]
  set A : ℕ := p - 1 - (a : ℕ)
  set B : ℕ := p - 1 - (b : ℕ)
  have hB1 : 1 ≤ B := by have := a.2; simp only [B, w] at *; omega
  have hBp : B + 1 < p := by
    have := a.2; have := b.2; simp only [B, w] at *; omega
  have hB1_ne : ((B + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ B + 1 := (ZMod.natCast_eq_zero_iff (B + 1) p).mp h0
    have := Nat.le_of_dvd (Nat.succ_pos B) hd
    have := hBp; omega
  have hinner : ∀ k₀ ∈ Finset.Icc 1 N,
      ((B + 1 : ℕ) : ZMod p) *
        (∑ k₁ ∈ Finset.range k₀, (((2 * k₁ + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹) =
      (2 : ZMod p) ^ B *
        ∑ j ∈ Finset.range (B + 1),
          ((B + 1).choose j : ZMod p) *
            (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
            (k₀ : ZMod p) ^ (B + 1 - j) := by
    intro k₀ hk₀
    have hk0_hi : k₀ ≤ N := (Finset.mem_Icc.mp hk₀).2
    have hpow_rewrite :
        (∑ k₁ ∈ Finset.range k₀, (((2 * k₁ + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹) =
        ∑ k₁ ∈ Finset.range k₀, ((2 * k₁ + 1 : ℕ) : ZMod p) ^ B := by
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      have hk1_lt : k₁ < k₀ := Finset.mem_range.mp hk₁
      have hne : ((2 * k₁ + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 2 * k₁ + 1 := (ZMod.natCast_eq_zero_iff (2 * k₁ + 1) p).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos _) hd; omega
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show (b : ℕ) + B = p - 1 by dsimp [B]; omega,
        ZMod.pow_card_sub_one_eq_one hne]
    rw [hpow_rewrite]
    have hQ := Polynomial.sum_range_add_pow (R := ℚ) k₀ B (1 / 2 : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      RingHom.id_apply] at hQ
    have happ := Polynomial.aeval_bernoulli_add (R := ℚ) (B + 1) (1 / 2 : ℚ) (k₀ : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at happ
    rw [add_comm (k₀ : ℚ) (1 / 2 : ℚ), happ, Finset.sum_range_succ, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right] at hQ
    have hB1Q : ((B : ℚ) + 1) ≠ 0 := by positivity
    have hmul2B :
        (((B + 1) * ∑ k₁ ∈ Finset.range k₀, (2 * k₁ + 1) ^ B : ℕ) : ℚ) =
        ((2 ^ B : ℕ) : ℚ) *
          ∑ j ∈ Finset.range (B + 1),
            ((B + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
              (k₀ : ℚ) ^ (B + 1 - j) := by
      have hlhs : (((B + 1) * ∑ k₁ ∈ Finset.range k₀, (2 * k₁ + 1) ^ B : ℕ) : ℚ) =
          ((2 ^ B : ℕ) : ℚ) * (((B : ℚ) + 1) * ∑ k₁ ∈ Finset.range k₀, (1 / 2 + (k₁ : ℚ)) ^ B) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        push_cast
        have hlin : (2 : ℚ) * (k₁ : ℚ) + 1 = 2 * (1 / 2 + (k₁ : ℚ)) := by ring
        rw [hlin, mul_pow]; ring
      rw [hlhs, hQ]; field_simp [hB1Q]
    have hcast := congr_arg (Rat.zmodOf p) hmul2B
    have hBj_int : ∀ j ∈ Finset.range (B + 1),
        Rat.IsModIntegral p ((Polynomial.bernoulli j).eval (1 / 2 : ℚ)) := fun j hj ↦ by
      have hj_lt : j < B + 1 := Finset.mem_range.mp hj
      exact isModIntegral_bernoulli_eval_half p j (by omega) (by omega)
    have hsum_int : Rat.IsModIntegral p (∑ j ∈ Finset.range (B + 1),
        ((B + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          (k₀ : ℚ) ^ (B + 1 - j)) :=
      Rat.isModIntegral_sum _ _ fun j hj ↦
        ((Rat.isModIntegral_natCast p _).mul (hBj_int j hj)).mul
          ((Rat.isModIntegral_natCast p k₀).pow _)
    rw [Rat.zmodOf_natCast, Nat.cast_mul, Nat.cast_sum,
      zmodOf_mul (Rat.isModIntegral_natCast p (2 ^ B)) hsum_int,
      Rat.zmodOf_natCast, Rat.zmodOf_sum _ _ (fun j hj ↦
        ((Rat.isModIntegral_natCast p _).mul (hBj_int j hj)).mul
          ((Rat.isModIntegral_natCast p k₀).pow _))] at hcast
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast ⊢
    rw [hcast]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hterm : ((B + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
        (k₀ : ℚ) ^ (B + 1 - j) =
        (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          (((B + 1).choose j * k₀ ^ (B + 1 - j) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow]; ring
    rw [hterm, zmodOf_mul (hBj_int j hj) (Rat.isModIntegral_natCast p _),
      Rat.zmodOf_natCast, Nat.cast_mul, Nat.cast_pow, zmodOf_eq_ratCast]
    ring
  apply mul_left_cancel₀ hB1_ne
  rw [Finset.mul_sum]
  have houter : ∀ k₀ ∈ Finset.Icc 1 N,
      ((B + 1 : ℕ) : ZMod p) *
        ∑ k₁ ∈ Finset.range k₀,
          (((2 * k₀ : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ *
            (((2 * k₁ + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹ =
      (2 : ZMod p) ^ (A + B) *
        ∑ j ∈ Finset.range (B + 1),
          ((B + 1).choose j : ZMod p) *
            (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
            (k₀ : ZMod p) ^ (A + B + 1 - j) := by
    intro k₀ hk₀
    have hk0_lo : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
    have hk0_hi : k₀ ≤ N := (Finset.mem_Icc.mp hk₀).2
    have hk0_ne : (k₀ : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ k₀ := (ZMod.natCast_eq_zero_iff k₀ p).mp h0
      have := Nat.le_of_dvd hk0_lo hd; omega
    have hk0_inv :
        (((2 * k₀ : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ = (2 : ZMod p) ^ A * (k₀ : ZMod p) ^ A := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_inv]
      congr 1
      · apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, show (a : ℕ) + A = p - 1 by dsimp [A]; omega,
          ZMod.pow_card_sub_one_eq_one h2ne]
      · apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, show (a : ℕ) + A = p - 1 by dsimp [A]; omega,
          ZMod.pow_card_sub_one_eq_one hk0_ne]
    rw [← Finset.mul_sum, mul_left_comm, hinner k₀ hk₀, hk0_inv]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < B + 1 := Finset.mem_range.mp hj
    have hexp : A + (B + 1 - j) = A + B + 1 - j := by omega
    rw [pow_add (2 : ZMod p) A B, ← hexp, pow_add (k₀ : ZMod p) A (B + 1 - j)]
    ring
  have houter' : ∀ k₀ : Finset.Icc 1 N,
      ((B + 1 : ℕ) : ZMod p) *
        ∑ k₁ : Finset.range k₀.1,
          (((2 * k₀.1 : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ *
            (((2 * k₁.1 + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹ =
      (2 : ZMod p) ^ (A + B) *
        ∑ j ∈ Finset.range (B + 1),
          ((B + 1).choose j : ZMod p) *
            (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
            (k₀.1 : ZMod p) ^ (A + B + 1 - j) := by
    intro k₀
    rw [Finset.sum_coe_sort (Finset.range k₀.1)
      (fun k₁ ↦ (((2 * k₀.1 : ℕ) : ZMod p) ^ (a : ℕ))⁻¹ *
        (((2 * k₁ + 1 : ℕ) : ZMod p) ^ (b : ℕ))⁻¹)]
    exact houter k₀.1 k₀.2
  rw [Finset.sum_congr rfl fun k₀ _ ↦ houter' k₀,
    Finset.sum_coe_sort (Finset.Icc 1 N)
      (fun k₀ ↦ (2 : ZMod p) ^ (A + B) *
        ∑ j ∈ Finset.range (B + 1),
          ((B + 1).choose j : ZMod p) *
            (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
            (k₀ : ZMod p) ^ (A + B + 1 - j)),
    ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsingle : ∀ j ∈ Finset.range (B + 1),
      ((B + 1).choose j : ZMod p) *
        (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
        (∑ k₀ ∈ Finset.Icc 1 N, (k₀ : ZMod p) ^ (A + B + 1 - j)) =
      if j = p - w then
        ((B + 1).choose (p - w) : ZMod p) *
          (((Polynomial.bernoulli (p - w)).eval (1 / 2 : ℚ) : ℚ) : ZMod p) *
          (-((2 : ZMod p)⁻¹))
      else 0 := by
    intro j hj
    have hj_lt : j < B + 1 := Finset.mem_range.mp hj
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have he1 : 1 ≤ A + B + 1 - (r + r) := by simp only [A, B, w] at *; omega
      have he2 : A + B + 1 - (r + r) < 2 * (p - 1) := by simp only [A, B, w] at *; omega
      have he_ev : Even (A + B + 1 - (r + r)) := by
        obtain ⟨k, hk⟩ := hab
        refine ⟨p - 1 - k - r, ?_⟩
        simp only [A, B, w] at *
        have hkr : 1 + (k + r) ≤ p := by omega
        have hr_le : r + r ≤ p - (1 + (a : ℕ)) + (p - (1 + (b : ℕ))) + 1 := by
          rw [← Nat.sub_sub, ← Nat.sub_sub]; omega
        have ha1 : 1 + (a : ℕ) ≤ p := by omega
        have hb1 : 1 + (b : ℕ) ≤ p := by omega
        rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
        zify at hk ⊢
        simp only [Nat.cast_sub hkr, Nat.cast_sub hr_le, Nat.cast_sub ha1, Nat.cast_sub hb1,
          Nat.cast_add, Nat.cast_one] at hk ⊢
        ring_nf at hk ⊢
        linarith [hk]
      rw [sum_Icc_half_pow_zmod (by omega) he1 he2]
      by_cases hj_eq : r + r = p - w
      · have he_eq : A + B + 1 - (r + r) = p - 1 := by simp only [A, B, w] at *; omega
        rw [ite_eq_left hj_eq, ite_eq_left he_eq, hj_eq]
      · have he_ne : A + B + 1 - (r + r) ≠ p - 1 := by simp only [A, B, w] at *; omega
        rw [ite_eq_right hj_eq, ite_eq_right he_ne, ite_eq_left he_ev, mul_zero]
    · have hj_ne : 2 * r + 1 ≠ p - w := by
        obtain ⟨k, hk⟩ := hab
        simp only [w] at *; omega
      rw [ite_eq_right hj_ne, bernoulli_eval_half_odd r, Rat.cast_zero, mul_zero, zero_mul]
  have hpw_mem : p - w ∈ Finset.range (B + 1) :=
    Finset.mem_range.mpr (by simp only [B, w] at *; omega)
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left hpw_mem]
  have hB1_zmod : ((B + 1 : ℕ) : ZMod p) = -((b : ℕ) : ZMod p) := by
    have hp_eq : (B + 1) + (b : ℕ) = p := by simp only [B, w] at *; omega
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hp_eq
    rw [Nat.cast_add, ZMod.natCast_self] at hcast
    linear_combination hcast
  have hb_ne : ((b : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ (b : ℕ) := (ZMod.natCast_eq_zero_iff (b : ℕ) p).mp h0
    have := Nat.le_of_dvd hb_pos hd; simp only [w] at *; omega
  have hw_ne : (w : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ w := (ZMod.natCast_eq_zero_iff w p).mp h0
    have := Nat.le_of_dvd (by omega) hd; omega
  have h2w_ne : (2 : ZMod p) ^ w ≠ 0 := pow_ne_zero w h2ne
  have h2AB : (2 : ZMod p) ^ (A + B) = ((2 : ZMod p) ^ w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show A + B + w = (p - 1) * 2 by simp only [A, B, w] at *; omega, pow_mul,
      ZMod.pow_card_sub_one_eq_one h2ne, one_pow]
  have hchoose_zmod : ((B + 1).choose (p - w) : ZMod p) =
      (-1 : ZMod p) ^ (a : ℕ) * ((w - 1).choose (a : ℕ) : ZMod p) := by
    have hB1_eq : B + 1 = p - (b : ℕ) := by have := b.2; simp only [B, w] at *; omega
    have hsymm : (p - (b : ℕ)).choose (p - w) = (p - (b : ℕ)).choose (a : ℕ) := by
      rw [← Nat.choose_symm (by simp only [w] at *; omega : p - w ≤ p - (b : ℕ))]
      congr 1; simp only [w] at *; omega
    rw [hB1_eq, hsymm, choose_sub_prime_zmod (p := p) (a := (a : ℕ)) (b := (b : ℕ))
      b.2 (by simp only [w] at *; omega)]
    congr 3; simp only [w] at *; omega
  have hBpw_even : ∃ k : ℕ, p - w = 2 * k := by
    obtain ⟨r, hr⟩ := hab
    exact ⟨(p - 1) / 2 - r, by simp only [w] at *; omega⟩
  have hB_ndvd : ¬ (p ∣ (_root_.bernoulli (p - w)).den) :=
    not_dvd_den_bernoulli_of_lt (by omega)
  have hBhalf_pw :
      (((Polynomial.bernoulli (p - w)).eval (1 / 2 : ℚ) : ℚ) : ZMod p) =
      ((2 : ZMod p) ^ w - 1) * (_root_.bernoulli (p - w) : ZMod p) := by
    obtain ⟨k, hk⟩ := hBpw_even
    have h2k_ne : (2 : ZMod p) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) h2ne
    have h2k_inv : ((2 : ZMod p) ^ (2 * k))⁻¹ = (2 : ZMod p) ^ (w - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, ← hk, show p - w + (w - 1) = p - 1 by
          have := a.2; simp only [w] at *; omega,
        ZMod.pow_card_sub_one_eq_one h2ne]
    have hc := ratCast_zmod_of_mul_natCast
      (p := p) (n := 2 ^ (2 * k) * (_root_.bernoulli (2 * k)).den)
      (q := (Polynomial.bernoulli (2 * k)).eval (1 / 2 : ℚ))
      (a := (2 - (2 : ℤ) ^ (2 * k)) * (_root_.bernoulli (2 * k)).num)
      (hp.prime.not_dvd_mul (fun hd ↦ h2_ndvd (hp.prime.dvd_of_dvd_pow hd)) (hk ▸ hB_ndvd)) (by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          mul_comm ((Polynomial.bernoulli (2 * k)).eval (1 / 2 : ℚ)),
          two_pow_mul_bernoulli_eval_half_even, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
          Int.cast_pow, Int.cast_ofNat, mul_assoc, Rat.mul_den_eq_num])
    rw [hk, hc, ratCast_zmod_eq_num_mul_den_inv p (_root_.bernoulli (2 * k)), Nat.cast_mul,
      mul_inv, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
    have hcalc :
        ((2 - (2 : ZMod p) ^ (2 * k)) * ((_root_.bernoulli (2 * k)).num : ZMod p)) *
          (((2 : ZMod p) ^ (2 * k))⁻¹ * (((_root_.bernoulli (2 * k)).den : ZMod p)⁻¹)) =
        (2 * ((2 : ZMod p) ^ (2 * k))⁻¹ - 1) *
          (((_root_.bernoulli (2 * k)).num : ZMod p) *
            (((_root_.bernoulli (2 * k)).den : ZMod p)⁻¹)) := by
      field_simp [h2k_ne]
    rw [hcalc, h2k_inv, ← pow_succ', show w - 1 + 1 = w by have := a.2; simp only [w]; omega]
  have hrhs_cast :
      (((((-1 : ℚ) ^ (a : ℕ) / 2) * (1 - 1 / (2 : ℚ) ^ w) * (w.choose (a : ℕ) : ℚ) : ℚ) : ZMod p)) =
      ((-1 : ZMod p) ^ (a : ℕ) * ((2 : ZMod p)⁻¹)) * (1 - ((2 : ZMod p) ^ w)⁻¹) *
        (w.choose (a : ℕ) : ZMod p) := by
    have h2w1_ndvd : ¬ (p ∣ 2 * 2 ^ w) :=
      hp.prime.not_dvd_mul h2_ndvd (fun hd ↦ h2_ndvd (hp.prime.dvd_of_dvd_pow hd))
    have hc1 := ratCast_zmod_of_mul_natCast
      (p := p) (n := 2 * 2 ^ w)
      (q := ((-1 : ℚ) ^ (a : ℕ) / 2) * (1 - 1 / (2 : ℚ) ^ w) * (w.choose (a : ℕ) : ℚ))
      (a := (-1 : ℤ) ^ (a : ℕ) * ((2 : ℤ) ^ w - 1) * (w.choose (a : ℕ) : ℤ)) h2w1_ndvd (by
        have h2wQ : (2 : ℚ) ^ w ≠ 0 := by positivity
        push_cast; field_simp [h2wQ])
    rw [hc1, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub,
      Int.cast_pow, Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat, mul_inv]
    field_simp [h2ne, h2w_ne]
  have hcho_rel : ((b : ℕ) : ZMod p) * (w.choose (a : ℕ) : ZMod p) =
      (w : ZMod p) * ((w - 1).choose (a : ℕ) : ZMod p) := by
    have hnat : (b : ℕ) * w.choose (a : ℕ) = w * (w - 1).choose (a : ℕ) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (a : ℕ))
      have h1 : (a : ℕ).factorial * ((b : ℕ) * w.choose (a : ℕ)) =
          w.descFactorial (a : ℕ) * (w - (a : ℕ)) := by
        rw [← mul_assoc, mul_comm (a : ℕ).factorial (b : ℕ), mul_assoc,
          ← Nat.descFactorial_eq_factorial_mul_choose,
          show w - (a : ℕ) = (b : ℕ) by simp only [w]; omega, mul_comm]
      have h2 : (a : ℕ).factorial * (w * (w - 1).choose (a : ℕ)) =
          w * (w - 1).descFactorial (a : ℕ) := by
        rw [← mul_assoc, mul_comm (a : ℕ).factorial w, mul_assoc,
          ← Nat.descFactorial_eq_factorial_mul_choose]
      rw [h1, h2, mul_comm (w.descFactorial (a : ℕ)), ← Nat.descFactorial_succ]
      have hw1 : w - 1 + 1 = w := by have := a.2; simp only [w]; omega
      have hds := Nat.succ_descFactorial_succ (w - 1) (a : ℕ)
      rw [hw1] at hds
      exact hds
    simpa [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) hnat
  have hcho_cast : ((w - 1).choose (a : ℕ) : ZMod p) =
      ((b : ℕ) : ZMod p) * (w.choose (a : ℕ) : ZMod p) * (w : ZMod p)⁻¹ := by
    apply mul_right_cancel₀ hw_ne
    calc
      ((w - 1).choose (a : ℕ) : ZMod p) * (w : ZMod p)
          = (w : ZMod p) * ((w - 1).choose (a : ℕ) : ZMod p) := mul_comm _ _
      _ = ((b : ℕ) : ZMod p) * (w.choose (a : ℕ) : ZMod p) := hcho_rel.symm
      _ = ((b : ℕ) : ZMod p) * (w.choose (a : ℕ) : ZMod p) * (w : ZMod p)⁻¹ * (w : ZMod p) := by
          rw [mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
  rw [hB1_zmod, h2AB, hchoose_zmod, hBhalf_pw, hrhs_cast, div_eq_mul_inv, hcho_cast]
  field_simp [h2ne, h2w_ne, hw_ne]

/-- Depth-$2$ evaluation of $S_{\mathcal{A}}(a, b)$ when $w = a + b$ is odd
(`\eqref{equ:DblFMSTVs}`):
$$S_{\mathcal{A}}(a, b) = \frac{(-1)^a}{2}\left(1 - 2^{-w}\right)\binom{w}{a}\beta_w.$$ -/
theorem finiteMultipleS_pair_of_odd_add {a b : ℕ+} (hab : Odd ((a : ℕ) + (b : ℕ))) :
    finiteMultipleS [(a : ℕ), (b : ℕ)] =
      (((-1 : ℚ) ^ (a : ℕ) / 2) * (1 - 1 / (2 : ℚ) ^ ((a : ℕ) + (b : ℕ))) *
        (Nat.choose ((a : ℕ) + (b : ℕ)) (a : ℕ) : ℚ)) •
        bernoulliKanekoZagier ((a : ℕ) + (b : ℕ)) := by
  rw [finiteMultipleS_pair_eq_finiteMultipleT_of_odd_add hab,
    finiteMultipleT_pair_of_odd_add hab]

end DepthTwoEvaluations

end Papers.arxiv_2403_18075
