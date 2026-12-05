module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02080.SignedBlockLog

/-!
# Positive Power-Support GCD Bound and Multi-Block Bilinear Factorizations

Establishes the Rankin/totient upper bound for `powerSupport P m₀` and multi-block
factorizations of the GCD bilinear sum and its logarithmic variants over `factoredProdFinset`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_02080.wWeight_mul_le`,
  `Papers.arxiv_2412_02080.sum_powerSupport_inv_mul_wWeight`.
- `Papers.arxiv_2412_02080.powerGcdSum`, `Papers.arxiv_2412_02080.powerGcdSum_le`.
- `Papers.arxiv_2412_02080.gcd_prod_eq_prod_gcd`,
  `Papers.arxiv_2412_02080.factoredProd_gcd_sum_eq_prod`,
  `Papers.arxiv_2412_02080.factoredProd_gcd_log_num_eq`,
  `Papers.arxiv_2412_02080.factoredProd_gcd_log_gcd_eq`.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.4 (`Proof of Proposition \ref{Prop6}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

/-- Submultiplicativity `wWeight d * wWeight n ≤ wWeight (d * n)` for nonzero `d` and `n`. -/
theorem wWeight_mul_le {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    wWeight d * wWeight n ≤ wWeight (d * n) := by
  classical
  rw [wWeight_apply_of_ne_zero hd, wWeight_apply_of_ne_zero hn,
    wWeight_apply_of_ne_zero (mul_ne_zero hd hn), Nat.factorization_mul hd hn]
  set S := d.factorization.support ∪ n.factorization.support
  have hd_eq : d.factorization.prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (d.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]
  have hn_eq : n.factorization.prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (n.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]
  have hdn_eq : (d.factorization + n.factorization).prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (d.factorization p + n.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finsupp.support_add fun p _ hp ↦ by
      have hp_add := Finsupp.notMem_support_iff.mp hp
      simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hp_add
      simp [hp_add.1, hp_add.2]
  rw [hd_eq, hn_eq, hdn_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d.factorization p)
    (n.factorization p))
  have hc1 : 1 ≤ (d.factorization p + n.factorization p).choose (d.factorization p) :=
    Nat.choose_pos (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hc
  calc (d.factorization p).factorial * (n.factorization p).factorial
      ≤ (d.factorization p + n.factorization p).choose (d.factorization p) *
          ((d.factorization p).factorial * (n.factorization p).factorial) :=
        Nat.le_mul_of_pos_left _ hc1
    _ = (d.factorization p + n.factorization p).factorial := hc

/-- Exact identity `∑ n ∈ powerSupport P r, 1 / (n * wWeight n) = (∑ p ∈ P, 1 / p)^r / r!`. -/
theorem sum_powerSupport_inv_mul_wWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    ∑ n ∈ powerSupport P r, (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)) =
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (r.factorial : ℝ) := by
  have h := primeSum_pow_eq_sum_powerSupport hP r (f := fun n : ℕ ↦
    if n = 0 then 0 else ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ)) (by simp) (fun {a b} ha hb ↦ by
    rw [ite_eq_right (mul_ne_zero ha.ne' hb.ne'), ite_eq_right ha.ne', ite_eq_right hb.ne']
    push_cast
    rw [Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul])
  have hre := congrArg Complex.re h
  have hlhs : ((∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        if p = 0 then 0 else (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ^ r).re =
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r := by
    have hsum_c : ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (if p = 0 then 0 else (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (((∑ p ∈ P, (1 : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp0 : p ≠ 0 := (hP p hp).ne_zero
      rw [ite_eq_right hp0, ← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr (hP p hp).pos)]
      norm_num [Real.rpow_neg_one]
    rw [hsum_c, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : (∑ n ∈ powerSupport P r,
        ((((r.factorial : ℝ) / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (if n = 0 then 0 else (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))).re =
      (r.factorial : ℝ) * ∑ n ∈ powerSupport P r, (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn).1
    rw [ite_eq_right hn0, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    calc (r.factorial : ℝ) / (wWeight n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (r.factorial : ℝ) / (wWeight n : ℝ) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (r.factorial : ℝ) / (wWeight n : ℝ) * (n : ℝ)⁻¹ := by
            rw [← Real.rpow_add hn_pos]; norm_num [Real.rpow_neg_one]
      _ = (r.factorial : ℝ) * ((1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ))) := by ring
  rw [hlhs, hrhs] at hre
  rw [eq_div_iff (by positivity)]
  linarith

/-- Positive GCD bilinear sum over `powerSupport P m₀` weighted by `(m₀!)^2`. -/
noncomputable def powerGcdSum (P : Finset ℕ) (m₀ : ℕ) : ℝ :=
  ∑ m₁ ∈ powerSupport P m₀, ∑ m₂ ∈ powerSupport P m₀,
    gcdKernel 1 m₁ m₂ * (m₀.factorial : ℝ) ^ 2

/-- Definitional formula for `powerGcdSum`. -/
theorem powerGcdSum_def (P : Finset ℕ) (m₀ : ℕ) :
    powerGcdSum P m₀ = ∑ m₁ ∈ powerSupport P m₀, ∑ m₂ ∈ powerSupport P m₀,
      gcdKernel 1 m₁ m₂ * (m₀.factorial : ℝ) ^ 2 := rfl

/-- Rankin/totient upper bound for `powerGcdSum P m₀` whenever `∑ p ∈ P, 1 / p ≤ m₀`:
`powerGcdSum P m₀ ≤ (Real.exp 1 * m₀ * ∑ p ∈ P, 1 / p) ^ m₀`. -/
theorem powerGcdSum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {m₀ : ℕ}
    (hs : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (m₀ : ℝ)) :
    powerGcdSum P m₀ ≤ (Real.exp 1 * (m₀ : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m₀ := by
  by_cases hm₀ : m₀ = 0
  · subst hm₀
    have hsupp : powerSupport P 0 = {1} := by
      ext n; rw [mem_powerSupport, Finset.mem_singleton]
      constructor
      · intro ⟨hn_fact, hΩ⟩
        exact (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left
          (Nat.ne_zero_of_mem_factoredNumbers hn_fact)
      · rintro rfl
        exact ⟨Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp), by simp⟩
    simp [powerGcdSum, hsupp]
  set s : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ by positivity
  set D := (∏ p ∈ P, p ^ m₀).divisors
  have hsub : powerSupport P m₀ ⊆ D := fun n hn ↦
    (powerSupport_subset_blockSupport le_rfl).trans (blockSupport_subset_divisors_prod_pow hP m₀) hn
  have hsum_tot := sum_subset_gcdKernel_eq_sum_totient_sq hP (fun _ ↦ m₀) 1 hsub
  have hrew : powerGcdSum P m₀ =
      ∑ d ∈ D, (d.totient : ℝ) *
        (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
          (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
    have h2 : ∑ m₁ ∈ powerSupport P m₀, ∑ m₂ ∈ powerSupport P m₀,
          gcdKernel 1 m₁ m₂ * (m₀.factorial : ℝ) ^ 2 =
        (m₀.factorial : ℝ) ^ 2 * ∑ m₁ ∈ powerSupport P m₀, ∑ m₂ ∈ powerSupport P m₀,
          gcdKernel 1 m₁ m₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [powerGcdSum_def, h2, hsum_tot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (m₀.factorial : ℝ) ^ 2 * ((d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (1 : ℝ) ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2) =
        (d.totient : ℝ) * ((m₀.factorial : ℝ) *
          ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            1 / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 by simp; ring,
      Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfil_empty : ∀ d ∈ D, d ∉ blockSupport P m₀ →
      (powerSupport P m₀).filter (fun m ↦ d ∣ m) = ∅ := fun d hd hnot ↦ by
    rw [Finset.filter_eq_empty_iff]
    intro m hm hdm
    have hm_mem := mem_powerSupport.mp hm
    have hd_fact : d ∈ Nat.factoredNumbers P := Nat.mem_factoredNumbers_of_dvd hm_mem.1 hdm
    obtain ⟨n, hn⟩ := hdm
    have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm_mem.1
    have hd0 : d ≠ 0 := left_ne_zero_of_mul (hn ▸ hm0)
    have hn0 : n ≠ 0 := right_ne_zero_of_mul (hn ▸ hm0)
    have hΩ : Ω d ≤ m₀ := by
      have hmul := ArithmeticFunction.cardFactors_mul hd0 hn0
      rw [← hn, hm_mem.2] at hmul; omega
    exact hnot (mem_blockSupport.mpr ⟨hd_fact, hΩ⟩)
  have hB_eq : blockSupport P m₀ =
      (Finset.range (m₀ + 1)).biUnion (powerSupport P) := by
    ext n; rw [Finset.mem_biUnion, mem_blockSupport]
    constructor
    · intro ⟨hf, hΩ⟩; exact ⟨Ω n, Finset.mem_range.mpr (Nat.lt_succ_of_le hΩ),
        mem_powerSupport.mpr ⟨hf, rfl⟩⟩
    · rintro ⟨r, hr, hn⟩; have h1 := mem_powerSupport.mp hn
      exact ⟨h1.1, h1.2 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
  have hB_disj : (Finset.range (m₀ + 1) : Set ℕ).PairwiseDisjoint (powerSupport P) := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun n hn1 hn2 ↦
      hne ((mem_powerSupport.mp hn1).2.symm.trans (mem_powerSupport.mp hn2).2)
  have hd_inner : ∀ r ∈ Finset.range (m₀ + 1), ∀ d ∈ powerSupport P r,
      ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
          (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ)) ≤
        (m₀ : ℝ) ^ r * s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ)) := by
    intro r hr d hd
    have hr_le : r ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hd_mem := mem_powerSupport.mp hd
    have hd0 : d ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hd_mem.1
    have hdiv_inj : Set.InjOn (fun m : ℕ ↦ m / d)
        (((powerSupport P m₀).filter (fun m ↦ d ∣ m) : Finset ℕ) : Set ℕ) := by
      intro m₁ hm1 m₂ hm2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hm1 hm2
      have := congrArg (· * d) heq
      rwa [Nat.div_mul_cancel hm1.2, Nat.div_mul_cancel hm2.2] at this
    have himg_sub : ((powerSupport P m₀).filter (fun m ↦ d ∣ m)).image (fun m ↦ m / d) ⊆
        powerSupport P (m₀ - r) := by
      intro n hn
      rw [Finset.mem_image] at hn
      rcases hn with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter] at hm
      have hm_mem := mem_powerSupport.mp hm.1
      have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm_mem.1
      have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hm.2
      have hdiv0 : m / d ≠ 0 := right_ne_zero_of_mul (hm_eq ▸ hm0)
      have hfact : m / d ∈ Nat.factoredNumbers P :=
        Nat.mem_factoredNumbers_of_dvd hm_mem.1 ⟨d, by rw [mul_comm, hm_eq]⟩
      have hΩ : Ω (m / d) = m₀ - r := by
        have hmul := ArithmeticFunction.cardFactors_mul hd0 hdiv0
        rw [hm_eq, hm_mem.2, hd_mem.2] at hmul
        omega
      exact mem_powerSupport.mpr ⟨hfact, hΩ⟩
    have hterm : ∀ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
        (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ)) ≤
          ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
            ((1 : ℝ) / (((m / d : ℕ) : ℝ) * (wWeight (m / d) : ℝ))) := fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      have hm_mem := mem_powerSupport.mp hm.1
      have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm_mem.1
      have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hm.2
      have hdiv0 : m / d ≠ 0 := right_ne_zero_of_mul (hm_eq ▸ hm0)
      have hw : wWeight d * wWeight (m / d) ≤ wWeight m := by
        simpa [hm_eq] using wWeight_mul_le hd0 hdiv0
      have hw_r : (wWeight d : ℝ) * (wWeight (m / d) : ℝ) ≤ (wWeight m : ℝ) := by exact_mod_cast hw
      have hm_r : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hm_eq.symm
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hdiv_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdiv0)
      have hwd_pos : (0 : ℝ) < (wWeight d : ℝ) := Nat.cast_pos.mpr (wWeight_pos hd0)
      have hwdiv_pos : (0 : ℝ) < (wWeight (m / d) : ℝ) := Nat.cast_pos.mpr (wWeight_pos hdiv0)
      calc (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))
          ≤ (m₀.factorial : ℝ) /
              (((d : ℝ) * ((m / d : ℕ) : ℝ)) * ((wWeight d : ℝ) * (wWeight (m / d) : ℝ))) := by
            rw [← hm_r]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hw_r (Nat.cast_nonneg m))
        _ = ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
              ((1 : ℝ) / (((m / d : ℕ) : ℝ) * (wWeight (m / d) : ℝ))) := by ring
    have himg_sum :
        ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (1 : ℝ) / (((m / d : ℕ) : ℝ) * (wWeight (m / d) : ℝ)) =
          ∑ n ∈ ((powerSupport P m₀).filter (fun m ↦ d ∣ m)).image (fun m ↦ m / d),
            (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)) :=
      (Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)))
        (fun a ha b hb h ↦ hdiv_inj ha hb h)).symm
    have hfact_le : (m₀.factorial : ℝ) / ((m₀ - r).factorial : ℝ) ≤ (m₀ : ℝ) ^ r := by
      rw [div_le_iff₀ (by positivity)]
      have hdesc : m₀.descFactorial r * (m₀ - r).factorial = m₀.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r.factorial),
          Nat.choose_mul_factorial_mul_factorial hr_le]
      have hdesc_le : m₀.descFactorial r ≤ m₀ ^ r := Nat.descFactorial_le_pow m₀ r
      exact_mod_cast hdesc ▸ Nat.mul_le_mul_right (m₀ - r).factorial hdesc_le
    calc ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))
        ≤ ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
              ((1 : ℝ) / (((m / d : ℕ) : ℝ) * (wWeight (m / d) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
            ∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
              (1 : ℝ) / (((m / d : ℕ) : ℝ) * (wWeight (m / d) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
            ∑ n ∈ ((powerSupport P m₀).filter (fun m ↦ d ∣ m)).image (fun m ↦ m / d),
              (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)) := by rw [himg_sum]
      _ ≤ ((m₀.factorial : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) *
            ∑ n ∈ powerSupport P (m₀ - r), (1 : ℝ) / ((n : ℝ) * (wWeight n : ℝ)) := by gcongr
      _ = ((m₀.factorial : ℝ) / ((m₀ - r).factorial : ℝ)) *
            (s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ))) := by
          rw [sum_powerSupport_inv_mul_wWeight hP (m₀ - r)]; ring
      _ ≤ (m₀ : ℝ) ^ r * (s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ))) := by
          gcongr
      _ = (m₀ : ℝ) ^ r * s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ)) := by ring
  have hr_sum : ∀ r ∈ Finset.range (m₀ + 1),
      ∑ d ∈ powerSupport P r, (d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 ≤
        ((m₀ : ℝ) * s) ^ m₀ * ((m₀ : ℝ) ^ r / (r.factorial : ℝ)) := fun r hr ↦ by
    have hr_le : r ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hterm_d : ∀ d ∈ powerSupport P r, (d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 ≤
        (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) *
          ((1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) := fun d hd ↦ by
      have hd_mem := mem_powerSupport.mp hd
      have hd0 : d ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hd_mem.1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hwd_ge1 : (1 : ℝ) ≤ (wWeight d : ℝ) := by exact_mod_cast wWeight_pos hd0
      have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have hsq_d : (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 ≤
          ((m₀ : ℝ) ^ r * s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (hd_inner r hr d hd) 2
      have hw_sq : (1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ) ^ 2) ≤
          (1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ)) := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        calc (d : ℝ) * (wWeight d : ℝ) = (d : ℝ) * ((wWeight d : ℝ) * 1) := by ring
          _ ≤ (d : ℝ) * ((wWeight d : ℝ) * (wWeight d : ℝ)) := by gcongr
          _ = (d : ℝ) * (wWeight d : ℝ) ^ 2 := by ring
      calc (d.totient : ℝ) * (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
              (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2
          ≤ (d : ℝ) * ((m₀ : ℝ) ^ r * s ^ (m₀ - r) / ((d : ℝ) * (wWeight d : ℝ))) ^ 2 :=
            mul_le_mul htot_le hsq_d (sq_nonneg _) hd_pos.le
        _ = (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) *
              ((1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ) ^ 2)) := by
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2,
              mul_comm (m₀ - r) 2, sq (d : ℝ)]
            field_simp [hd_pos.ne']
        _ ≤ (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) *
              ((1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) := by gcongr
    calc ∑ d ∈ powerSupport P r, (d.totient : ℝ) *
            (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
              (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2
        ≤ ∑ d ∈ powerSupport P r, (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) *
            ((1 : ℝ) / ((d : ℝ) * (wWeight d : ℝ))) := Finset.sum_le_sum hterm_d
      _ = (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) * (s ^ r / (r.factorial : ℝ)) := by
          rw [← Finset.mul_sum, sum_powerSupport_inv_mul_wWeight hP r]
      _ = ((m₀ : ℝ) ^ r * s ^ m₀ * s ^ (m₀ - r)) * ((m₀ : ℝ) ^ r / (r.factorial : ℝ)) := by
          have h2mr : 2 * (m₀ - r) + r = m₀ + (m₀ - r) := by omega
          rw [show (m₀ : ℝ) ^ (2 * r) * s ^ (2 * (m₀ - r)) * (s ^ r / (r.factorial : ℝ)) =
              ((m₀ : ℝ) ^ r * (s ^ (2 * (m₀ - r)) * s ^ r)) * ((m₀ : ℝ) ^ r / (r.factorial : ℝ))
              by rw [show 2 * r = r + r by ring, pow_add]; ring,
            ← pow_add, h2mr, pow_add]
          ring
      _ ≤ ((m₀ : ℝ) ^ r * s ^ m₀ * (m₀ : ℝ) ^ (m₀ - r)) *
            ((m₀ : ℝ) ^ r / (r.factorial : ℝ)) := by
          gcongr
      _ = ((m₀ : ℝ) * s) ^ m₀ * ((m₀ : ℝ) ^ r / (r.factorial : ℝ)) := by
          rw [mul_pow, show (m₀ : ℝ) ^ r * s ^ m₀ * (m₀ : ℝ) ^ (m₀ - r) =
            ((m₀ : ℝ) ^ r * (m₀ : ℝ) ^ (m₀ - r)) * s ^ m₀ by ring, ← pow_add,
            Nat.add_sub_of_le hr_le]
  calc powerGcdSum P m₀
      = ∑ d ∈ D, (d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := hrew
    _ = ∑ d ∈ blockSupport P m₀, (d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
        symm
        exact Finset.sum_subset (blockSupport_subset_divisors_prod_pow hP m₀) fun d hd hnot ↦ by
          simp [hfil_empty d hd hnot]
    _ = ∑ r ∈ Finset.range (m₀ + 1), ∑ d ∈ powerSupport P r, (d.totient : ℝ) *
          (∑ m ∈ (powerSupport P m₀).filter (fun m ↦ d ∣ m),
            (m₀.factorial : ℝ) / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
        rw [hB_eq, Finset.sum_biUnion hB_disj]
    _ ≤ ∑ r ∈ Finset.range (m₀ + 1), ((m₀ : ℝ) * s) ^ m₀ * ((m₀ : ℝ) ^ r / (r.factorial : ℝ)) :=
        Finset.sum_le_sum hr_sum
    _ = ((m₀ : ℝ) * s) ^ m₀ * ∑ r ∈ Finset.range (m₀ + 1), (m₀ : ℝ) ^ r / (r.factorial : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((m₀ : ℝ) * s) ^ m₀ * Real.exp (m₀ : ℝ) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m₀) _
    _ = (Real.exp 1 * (m₀ : ℝ) * s) ^ m₀ := by
        rw [show Real.exp (m₀ : ℝ) = (Real.exp 1) ^ m₀ by
          rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
        congr 1; ring

/-! ### Multi-Block Factorizations Over `factoredProdFinset` -/

/-- For pairwise disjoint prime blocks `P j`, `Nat.gcd` of products equals the product of
blockwise `Nat.gcd`s. -/
theorem gcd_prod_eq_prod_gcd {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    {f g : ι → ℕ} (hf : ∀ j ∈ J, f j ∈ Nat.factoredNumbers (P j))
    (hg : ∀ j ∈ J, g j ∈ Nat.factoredNumbers (P j)) :
    (∏ j ∈ J, f j).gcd (∏ j ∈ J, g j) = ∏ j ∈ J, (f j).gcd (g j) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert i J' hiJ' ih =>
    have hdisj' : ∀ a ∈ J', ∀ b ∈ J', a ≠ b → Disjoint (P a) (P b) :=
      fun a ha b hb ↦ hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hf' : ∀ j ∈ J', f j ∈ Nat.factoredNumbers (P j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hg' : ∀ j ∈ J', g j ∈ Nat.factoredNumbers (P j) :=
      fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hf_prod := prod_mem_factoredNumbers_biUnion J' P hf'
    have hg_prod := prod_mem_factoredNumbers_biUnion J' P hg'
    have hdisj_i : Disjoint (P i) (J'.biUnion P) := Finset.disjoint_right.mpr fun x hx hxi ↦ by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp
        (hdisj i (Finset.mem_insert_self i J') j (Finset.mem_insert_of_mem hj)
          (fun h ↦ hiJ' (h ▸ hj))) hxi hxj
    have hfi := hf i (Finset.mem_insert_self i J')
    have hgi := hg i (Finset.mem_insert_self i J')
    have hcop : (f i * g i).Coprime ((∏ j ∈ J', f j) * (∏ j ∈ J', g j)) := by
      have h1 : (f i * g i) ∈ Nat.factoredNumbers (P i) :=
        Nat.mul_mem_factoredNumbers hfi hgi
      have h2 : (∏ j ∈ J', f j) * (∏ j ∈ J', g j) ∈ Nat.factoredNumbers (J'.biUnion P) :=
        Nat.mul_mem_factoredNumbers hf_prod hg_prod
      exact coprime_of_mem_factoredNumbers_disjoint hdisj_i h1 h2
    rw [Finset.prod_insert hiJ', Finset.prod_insert hiJ', Finset.prod_insert hiJ',
      gcd_mul_mul_of_coprime hcop, ih hdisj' hf' hg']

private lemma factoredProd_gcd_term_eq_prod {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (c : ι → ℕ → ℝ)
    {m₁ m₂ : ℕ} (hm1 : m₁ ∈ factoredProdFinset J P supp)
    (hm2 : m₂ ∈ factoredProdFinset J P supp) :
    ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
        (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) =
      ∏ j ∈ J, (((blockPart (P j) m₁).gcd (blockPart (P j) m₂) : ℝ) /
          (((blockPart (P j) m₁ : ℕ) : ℝ) * ((blockPart (P j) m₂ : ℕ) : ℝ))) *
        c j (blockPart (P j) m₁) * c j (blockPart (P j) m₂) := by
  have h1m := (mem_factoredProdFinset hdisj).mp hm1
  have h2m := (mem_factoredProdFinset hdisj).mp hm2
  have hm1_eq : m₁ = ∏ j ∈ J, blockPart (P j) m₁ := (prod_blockPart_eq_self hdisj h1m.1).symm
  have hm2_eq : m₂ = ∏ j ∈ J, blockPart (P j) m₂ := (prod_blockPart_eq_self hdisj h2m.1).symm
  have hgcd : m₁.gcd m₂ = ∏ j ∈ J, (blockPart (P j) m₁).gcd (blockPart (P j) m₂) := by
    conv_lhs => rw [hm1_eq, hm2_eq]
    exact gcd_prod_eq_prod_gcd hdisj
      (fun j hj ↦ hsupp j hj _ (h1m.2 j hj)) (fun j hj ↦ hsupp j hj _ (h2m.2 j hj))
  have hnum_cast : (m₁.gcd m₂ : ℝ) =
      ∏ j ∈ J, ((blockPart (P j) m₁).gcd (blockPart (P j) m₂) : ℝ) := by
    rw [hgcd, Nat.cast_prod]
  have hm1_cast : (m₁ : ℝ) = ∏ j ∈ J, (blockPart (P j) m₁ : ℝ) := by
    conv_lhs => rw [hm1_eq, Nat.cast_prod]
  have hm2_cast : (m₂ : ℝ) = ∏ j ∈ J, (blockPart (P j) m₂ : ℝ) := by
    conv_lhs => rw [hm2_eq, Nat.cast_prod]
  rw [hnum_cast, hm1_cast, hm2_cast, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]

private lemma factoredProd_double_sum_prod {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (g : ι → ℕ → ℕ → ℝ) :
    ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ∏ j ∈ J, g j (blockPart (P j) m₁) (blockPart (P j) m₂) =
      ∏ j ∈ J, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j, g j n₁ n₂ := by
  have hstep2 : ∀ m₁ ∈ factoredProdFinset J P supp,
      ∑ m₂ ∈ factoredProdFinset J P supp, ∏ j ∈ J, g j (blockPart (P j) m₁) (blockPart (P j) m₂) =
        ∏ j ∈ J, ∑ n₂ ∈ supp j, g j (blockPart (P j) m₁) n₂ := fun m₁ _ ↦
    (prod_sum_factoredNumbers_eq_sum_base hdisj hsupp
      (fun j n₂ ↦ g j (blockPart (P j) m₁) n₂)).symm
  rw [Finset.sum_congr rfl hstep2]
  exact (prod_sum_factoredNumbers_eq_sum_base hdisj hsupp
    (fun j n₁ ↦ ∑ n₂ ∈ supp j, g j n₁ n₂)).symm

/-- Multi-block factorization of the GCD bilinear form over `factoredProdFinset`. -/
theorem factoredProd_gcd_sum_eq_prod {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (c : ι → ℕ → ℝ) :
    ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) =
      ∏ j ∈ J, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
        ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂ := by
  calc ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂))
      = ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp, ∏ j ∈ J,
          (((blockPart (P j) m₁).gcd (blockPart (P j) m₂) : ℝ) /
            (((blockPart (P j) m₁ : ℕ) : ℝ) * ((blockPart (P j) m₂ : ℕ) : ℝ))) *
          c j (blockPart (P j) m₁) * c j (blockPart (P j) m₂) :=
        Finset.sum_congr rfl fun m₁ hm1 ↦ Finset.sum_congr rfl fun m₂ hm2 ↦
          factoredProd_gcd_term_eq_prod hdisj hsupp c hm1 hm2
    _ = ∏ j ∈ J, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂ :=
        factoredProd_double_sum_prod hdisj hsupp
          (fun j n₁ n₂ ↦ ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂)

private theorem factoredProd_gcd_mul_additive_eq {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {P : ι → Finset ℕ} {supp : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (c : ι → ℕ → ℝ)
    (W : ℕ → ℕ → ℝ) (w : ι → ℕ → ℕ → ℝ)
    (hW : ∀ m₁ ∈ factoredProdFinset J P supp, ∀ m₂ ∈ factoredProdFinset J P supp,
      W m₁ m₂ = ∑ j₀ ∈ J, w j₀ (blockPart (P j₀) m₁) (blockPart (P j₀) m₂)) :
    ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) * W m₁ m₂ =
      ∑ j₀ ∈ J,
        (∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j₀ n₁ * c j₀ n₂ * w j₀ n₁ n₂) *
        ∏ j ∈ J.erase j₀, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂ := by
  let F := factoredProdFinset J P supp
  let ker : ι → ℕ → ℕ → ℝ := fun j n₁ n₂ ↦
    ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂
  have hterm : ∀ m₁ ∈ F, ∀ m₂ ∈ F,
      ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) * W m₁ m₂ =
        ∑ j₀ ∈ J, ∏ j ∈ J, (if j = j₀ then
            ker j (blockPart (P j) m₁) (blockPart (P j) m₂) *
              w j (blockPart (P j) m₁) (blockPart (P j) m₂)
          else ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) := fun m₁ hm1 m₂ hm2 ↦ by
    rw [factoredProd_gcd_term_eq_prod hdisj hsupp c hm1 hm2, hW m₁ hm1 m₂ hm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    rw [← Finset.mul_prod_erase J (fun j ↦ ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) hj₀,
      ← Finset.mul_prod_erase J _ hj₀, ite_eq_left rfl]
    have hprod_eq : ∏ j ∈ J.erase j₀,
          (if j = j₀ then
            ker j (blockPart (P j) m₁) (blockPart (P j) m₂) *
              w j (blockPart (P j) m₁) (blockPart (P j) m₂)
          else ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) =
        ∏ j ∈ J.erase j₀, ker j (blockPart (P j) m₁) (blockPart (P j) m₂) :=
      Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
    rw [hprod_eq]
    ring
  calc ∑ m₁ ∈ F, ∑ m₂ ∈ F,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) * W m₁ m₂
      = ∑ m₁ ∈ F, ∑ m₂ ∈ F, ∑ j₀ ∈ J, ∏ j ∈ J, (if j = j₀ then
            ker j (blockPart (P j) m₁) (blockPart (P j) m₂) *
              w j (blockPart (P j) m₁) (blockPart (P j) m₂)
          else ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) :=
        Finset.sum_congr rfl fun m₁ hm1 ↦ Finset.sum_congr rfl fun m₂ hm2 ↦ hterm m₁ hm1 m₂ hm2
    _ = ∑ m₁ ∈ F, ∑ j₀ ∈ J, ∑ m₂ ∈ F, ∏ j ∈ J, (if j = j₀ then
            ker j (blockPart (P j) m₁) (blockPart (P j) m₂) *
              w j (blockPart (P j) m₁) (blockPart (P j) m₂)
          else ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j₀ ∈ J, ∑ m₁ ∈ F, ∑ m₂ ∈ F, ∏ j ∈ J, (if j = j₀ then
            ker j (blockPart (P j) m₁) (blockPart (P j) m₂) *
              w j (blockPart (P j) m₁) (blockPart (P j) m₂)
          else ker j (blockPart (P j) m₁) (blockPart (P j) m₂)) := Finset.sum_comm
    _ = ∑ j₀ ∈ J,
          (∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀, ker j₀ n₁ n₂ * w j₀ n₁ n₂) *
          ∏ j ∈ J.erase j₀, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j, ker j n₁ n₂ := by
        refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
        rw [factoredProd_double_sum_prod hdisj hsupp (fun j n₁ n₂ ↦
          if j = j₀ then ker j n₁ n₂ * w j n₁ n₂ else ker j n₁ n₂),
          ← Finset.mul_prod_erase J _ hj₀]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ite_eq_left rfl
        · refine Finset.prod_congr rfl fun j hj ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              ite_eq_right (Finset.mem_erase.mp hj).1

/-- Multi-block expansion of the `log m₁`-weighted GCD bilinear form over `factoredProdFinset`. -/
theorem factoredProd_gcd_log_num_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {P : ι → Finset ℕ}
    {supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (c : ι → ℕ → ℝ) :
    ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) *
          Real.log (m₁ : ℝ) =
      ∑ j₀ ∈ J,
        (∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j₀ n₁ * c j₀ n₂ * Real.log (n₁ : ℝ)) *
        ∏ j ∈ J.erase j₀, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂ := by
  refine factoredProd_gcd_mul_additive_eq hdisj hsupp c (fun m₁ _ ↦ Real.log (m₁ : ℝ))
    (fun _ n₁ _ ↦ Real.log (n₁ : ℝ)) fun m₁ hm1 _ _ ↦ ?_
  have h1m := (mem_factoredProdFinset hdisj).mp hm1
  have hm1_eq : m₁ = ∏ j₀ ∈ J, blockPart (P j₀) m₁ := (prod_blockPart_eq_self hdisj h1m.1).symm
  conv_lhs => rw [hm1_eq, Nat.cast_prod]
  exact Real.log_prod fun j₀ _ ↦ Nat.cast_ne_zero.mpr (blockPart_pos _ _).ne'

/-- Multi-block expansion of the `log (gcd m₁ m₂)`-weighted GCD bilinear form over
`factoredProdFinset`. -/
theorem factoredProd_gcd_log_gcd_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {P : ι → Finset ℕ}
    {supp : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hsupp : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (P j)) (c : ι → ℕ → ℝ) :
    ∑ m₁ ∈ factoredProdFinset J P supp, ∑ m₂ ∈ factoredProdFinset J P supp,
        ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
          (∏ j ∈ J, c j (blockPart (P j) m₁)) * (∏ j ∈ J, c j (blockPart (P j) m₂)) *
          Real.log (m₁.gcd m₂ : ℝ) =
      ∑ j₀ ∈ J,
        (∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j₀ n₁ * c j₀ n₂ *
            Real.log (n₁.gcd n₂ : ℝ)) *
        ∏ j ∈ J.erase j₀, ∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c j n₁ * c j n₂ := by
  refine factoredProd_gcd_mul_additive_eq hdisj hsupp c (fun m₁ m₂ ↦ Real.log (m₁.gcd m₂ : ℝ))
    (fun _ n₁ n₂ ↦ Real.log (n₁.gcd n₂ : ℝ)) fun m₁ hm1 m₂ hm2 ↦ ?_
  have h1m := (mem_factoredProdFinset hdisj).mp hm1
  have h2m := (mem_factoredProdFinset hdisj).mp hm2
  have hm1_eq : m₁ = ∏ j₀ ∈ J, blockPart (P j₀) m₁ := (prod_blockPart_eq_self hdisj h1m.1).symm
  have hm2_eq : m₂ = ∏ j₀ ∈ J, blockPart (P j₀) m₂ := (prod_blockPart_eq_self hdisj h2m.1).symm
  have hgcd : m₁.gcd m₂ = ∏ j₀ ∈ J, (blockPart (P j₀) m₁).gcd (blockPart (P j₀) m₂) := by
    conv_lhs => rw [hm1_eq, hm2_eq]
    exact gcd_prod_eq_prod_gcd hdisj
      (fun j hj ↦ hsupp j hj _ (h1m.2 j hj)) (fun j hj ↦ hsupp j hj _ (h2m.2 j hj))
  conv_lhs => rw [hgcd, Nat.cast_prod]
  exact Real.log_prod fun j₀ _ ↦ Nat.cast_ne_zero.mpr
    (Nat.gcd_pos_of_pos_left _ (blockPart_pos _ _)).ne'

end Papers.arxiv_2412_02080
