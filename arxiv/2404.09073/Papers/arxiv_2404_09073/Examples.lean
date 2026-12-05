module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.ModelCStar
public import Papers.arxiv_2404_09073.UniversalModel

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Bergman and Dirichlet Examples of Free Holomorphic Functions

Formalization of Examples 1.6 and 1.7 from Gelu Popescu, *Noncommutative domains, universal
operator models, and operator algebras, II* (`arXiv:2404.09073v1`), verified under standard
Lean axioms:

* **Example 1.6**: the Bergman-type free holomorphic functions
  $g_s = 1 + \sum_{k=1}^\infty \binom{s+k-1}{k}(Z_1 + \cdots + Z_n)^k$ for $s > 0$, their exact
  formal inverse $a_\alpha = (-1)^{|\alpha|}\binom{s}{|\alpha|}$, regularity for $0 < s \le 1$,
  absolute summability and operator-norm convergence of the defect series for $s \ge 1$, and
  admissibility for all $s > 0$.
* **Example 1.7**: the Dirichlet-type free holomorphic functions
  $\xi_s = 1 + \sum_{|\alpha| \ge 1} (|\alpha|+1)^s Z_\alpha$ for $s \in \mathbb{R}$, regularity
  and admissibility for $s \le 0$ via Kaluza's log-convexity criterion, admissibility for $s = 1$
  and $s = 2$, and a counterexample showing that $\xi_3$ is not admissible for any $n \ge 1$.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ENNReal NNReal lp

/-! ### Radial Series and Diagonal Norm Helpers -/

section RadialHelpers

variable {n : ℕ}

/-- Word length tends to infinity along the cofinite filter on `FreeMonoid (Fin n)`. -/
theorem tendsto_length_cofinite (n : ℕ) :
    Tendsto (fun γ : FreeMonoid (Fin n) ↦ γ.toList.length) cofinite atTop := by
  refine tendsto_atTop.mpr fun N ↦ eventually_cofinite.mpr ?_
  have hsub : {γ : FreeMonoid (Fin n) | ¬ N ≤ γ.toList.length} ⊆
      ⋃ k ∈ (Finset.range N : Set ℕ), (wordsOfLength n k : Set (FreeMonoid (Fin n))) := by
    intro γ hγ
    simp only [Set.mem_ofPred_eq, not_le] at hγ
    exact Set.mem_biUnion (Finset.mem_range.mpr hγ) (mem_wordsOfLength_iff.mpr rfl)
  exact ((Finset.range N).finite_toSet.biUnion fun k _ ↦ (wordsOfLength n k).finite_toSet).subset
    hsub

/-- Exact Cauchy product formula for two radial formal power series. -/
theorem seriesMul_radial (a b : ℕ → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul (fun α ↦ a α.toList.length) (fun α ↦ b α.toList.length) γ =
      ∑ j ∈ Finset.range (γ.toList.length + 1), a j * b (γ.toList.length - j) := by
  rw [seriesMul_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ γ.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [List.length_take_of_le hjl, List.length_drop]

/-- Commutativity of the Cauchy product for radial formal power series. -/
theorem seriesMul_radial_comm (a b : ℕ → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul (fun α ↦ a α.toList.length) (fun α ↦ b α.toList.length) γ =
      seriesMul (fun α ↦ b α.toList.length) (fun α ↦ a α.toList.length) γ := by
  rw [seriesMul_radial, seriesMul_radial, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ γ.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Nat.sub_sub_self hjl, mul_comm]

/-- Explicit identification of `formalInv` for a radial sequence from its scalar Cauchy inverse. -/
theorem formalInv_radial_eq {a f : ℕ → ℝ} (hf0 : f 0 = 1)
    (hconv : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), a j * f (m - j) = if m = 0 then 1 else 0)
    (γ : FreeMonoid (Fin n)) :
    formalInv (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) γ = a γ.toList.length := by
  symm
  refine formalInv_unique_left (a := fun α : FreeMonoid (Fin n) ↦ a α.toList.length)
    (b := fun α : FreeMonoid (Fin n) ↦ f α.toList.length) (by simp [hf0]) (fun δ ↦ ?_) γ
  rw [seriesMul_radial, hconv δ.toList.length]
  by_cases hδ : δ = 1
  · subst hδ; simp
  · have hlen : δ.toList.length ≠ 0 := fun h ↦
      hδ (FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero h))
    simp [hδ, hlen]

/-- Sufficient condition for a radial weight sequence to satisfy `HasPositiveBoundedWeights`. -/
theorem hasPositiveBoundedWeights_radial {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ k, 0 < f k)
    (hbdd : ∃ C : ℝ, ∀ k : ℕ, f k / f (k + 1) ≤ C) :
    HasPositiveBoundedWeights (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) := by
  obtain ⟨C, hC⟩ := hbdd
  refine (hasPositiveBoundedWeights_iff _).mpr ⟨by simp [hf0], fun α ↦ hfpos _, fun i ↦ ⟨C, ?_⟩⟩
  rintro _ ⟨α, rfl⟩
  simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton, Nat.add_comm 1] using hC α.toList.length

/-- Sufficient geometric growth condition for a radial sequence to be free holomorphic. -/
theorem isFreeHolomorphic_radial {f : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hbound : ∀ k : ℕ, 1 ≤ k → |f k| ≤ M ^ k) :
    IsFreeHolomorphic (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) := by
  let R : ℝ := ((n : ℝ) + 1) * max M 1
  refine (isFreeHolomorphic_iff _).mpr ⟨R, by positivity, fun k hk ↦ ?_⟩
  have hsum : ∑ α ∈ wordsOfLength n k, (f α.toList.length) ^ 2 = (n : ℝ) ^ k * (f k) ^ 2 := by
    have hcongr : ∑ α ∈ wordsOfLength n k, (f α.toList.length) ^ 2 =
        ∑ _α ∈ wordsOfLength n k, (f k) ^ 2 :=
      Finset.sum_congr rfl fun α hα ↦ by rw [mem_wordsOfLength_iff.mp hα]
    rw [hcongr, Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, Nat.cast_pow]
  rw [hsum]
  have hfsq : (f k) ^ 2 ≤ (max M 1) ^ (2 * k) := by
    have h1 : |f k| ≤ (max M 1) ^ k :=
      (hbound k hk).trans (pow_le_pow_left₀ hM.le (le_max_left M 1) k)
    calc (f k) ^ 2 = |f k| ^ 2 := (sq_abs _).symm
      _ ≤ ((max M 1) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (max M 1) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hnle : (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ (2 * k) := by
    calc (n : ℝ) ^ k ≤ (((n : ℝ) + 1) ^ 2) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) (by nlinarith) k
      _ = ((n : ℝ) + 1) ^ (2 * k) := by rw [← pow_mul]
  calc (n : ℝ) ^ k * (f k) ^ 2
      ≤ ((n : ℝ) + 1) ^ (2 * k) * (max M 1) ^ (2 * k) :=
        mul_le_mul hnle hfsq (sq_nonneg _) (by positivity)
    _ = R ^ (2 * k) := by rw [← mul_pow]

/-- If step ratios of a radial sequence converge as $k \to \infty$, then `RatioDiffTendstoZero`
holds for every generator $i \in \mathrm{Fin}\, n$. -/
theorem ratioDiffTendstoZero_radial {f : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ f k / f (k + 1)) atTop (𝓝 L)) (i : Fin n) :
    RatioDiffTendstoZero (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) i := by
  refine (ratioDiffTendstoZero_iff _ i).mpr fun p ↦ ?_
  have hdiff : Tendsto (fun k : ℕ ↦ f (k + 1) / f (k + 2) - f k / f (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  refine (hdiff.comp (tendsto_length_cofinite n)).congr fun γ ↦ ?_
  simp only [Function.comp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton]
  ring_nf

private theorem fock_clm_ext_basis {A B : FullFockSpace n →L[ℂ] FullFockSpace n}
    (h : ∀ α : FreeMonoid (Fin n), A (fockBasisVec n α) = B (fockBasisVec n α)) : A = B :=
  HilbertBasis.ext_inner_apply (fockHilbertBasis n) (fockHilbertBasis n) fun _ _ ↦ by simp [h]

private theorem diagonalCLM_apply_basis (d : ℓ^∞(FreeMonoid (Fin n), ℂ))
    (γ : FreeMonoid (Fin n)) :
    lp.diagonalCLM (p := 2) d (fockBasisVec n γ) = d γ • fockBasisVec n γ := by
  ext β
  rw [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasisVec_apply]
  by_cases h : β = γ <;> simp [h]

/-- Operator-norm upper bound for an operator diagonal in the canonical Fock basis. -/
theorem norm_le_of_fock_diag_bound {A : FullFockSpace n →L[ℂ] FullFockSpace n}
    {d : FreeMonoid (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ γ, A (fockBasisVec n γ) = (d γ : ℂ) • fockBasisVec n γ) (hd : ∀ γ, |d γ| ≤ M) :
    ‖A‖ ≤ M := by
  let c : ℓ^∞(FreeMonoid (Fin n), ℂ) :=
    ⟨fun γ ↦ (d γ : ℂ), memℓp_infty ⟨M, fun _ ⟨γ, h⟩ ↦ h ▸ by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hd γ⟩⟩
  rw [fock_clm_ext_basis fun γ ↦ (hA γ).trans (diagonalCLM_apply_basis c γ).symm,
    lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le hM fun γ ↦ by
    simpa only [c, Complex.norm_real, Real.norm_eq_abs] using hd γ

/-- Exact operator-norm formula $\lVert A \rVert = \sup_\gamma |d_\gamma|$ for a bounded diagonal
operator on $F^2(H_n)$. -/
theorem norm_eq_ciSup_of_fock_diag {A : FullFockSpace n →L[ℂ] FullFockSpace n}
    {d : FreeMonoid (Fin n) → ℝ}
    (hA : ∀ γ, A (fockBasisVec n γ) = (d γ : ℂ) • fockBasisVec n γ)
    (hbdd : BddAbove (Set.range fun γ ↦ |d γ|)) :
    ‖A‖ = ⨆ γ : FreeMonoid (Fin n), |d γ| := by
  refine le_antisymm
    (norm_le_of_fock_diag_bound (le_trans (abs_nonneg (d 1)) (le_ciSup hbdd 1)) hA
      fun γ ↦ le_ciSup hbdd γ)
    (ciSup_le fun γ ↦ ?_)
  simpa only [hA γ, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_fockBasisVec,
    mul_one] using A.le_opNorm (fockBasisVec n γ)

/-- Uniform eigenvalue bound criterion for admissibility of a radial weight sequence. -/
theorem isAdmissible_of_radial_defect_bound {f a : ℕ → ℝ}
    (hb : HasPositiveBoundedWeights (fun α : FreeMonoid (Fin n) ↦ f α.toList.length))
    (hhol : IsFreeHolomorphic (fun α : FreeMonoid (Fin n) ↦ f α.toList.length))
    (hinv : ∀ γ : FreeMonoid (Fin n),
      formalInv (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) γ = a γ.toList.length)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ k m : ℕ,
      |(∑ p ∈ Finset.range (min (k + 1) (m + 1)), a p * f (m - p)) / f m| ≤ C) :
    IsAdmissible (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) := by
  refine (isAdmissible_iff _).mpr ⟨hb, hhol, C, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine norm_le_of_fock_diag_bound hC0 (d := fun γ ↦
    (∑ p ∈ Finset.range (min (k + 1) (γ.toList.length + 1)),
      a p * f (γ.toList.length - p)) / f γ.toList.length) (fun γ ↦ ?_)
    (fun γ ↦ hbound k γ.toList.length)
  rw [defectPartialSum_weightedLeftCreation_apply_basis]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hple : p ≤ γ.toList.length :=
    Nat.lt_succ_iff.mp (Nat.lt_min.mp (Finset.mem_range.mp hp)).2
  rw [hinv]
  simp [List.length_take_of_le hple, List.length_drop]

/-- Kaluza's lemma: if a positive normalized sequence $f_k$ is log-convex
($f_{k+1}^2 \le f_k f_{k+2}$), then every non-constant coefficient of the formal inverse of the
radial series $\sum_\alpha f_{|\alpha|} Z_\alpha$ is nonpositive. -/
theorem kaluza_formalInv_nonpos {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ k, 0 < f k)
    (hlog : ∀ k : ℕ, f (k + 1) ^ 2 ≤ f k * f (k + 2)) :
    ∀ γ : FreeMonoid (Fin n), γ ≠ 1 →
      formalInv (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) γ ≤ 0 := by
  let aSeq : ℕ → ℝ := fun k ↦
    formalInv (fun α : FreeMonoid (Fin 1) ↦ f α.toList.length) (FreeMonoid.of (0 : Fin 1) ^ k)
  have hlen_pow (k : ℕ) : (FreeMonoid.of (0 : Fin 1) ^ k).toList.length = k := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  have ha_radial : ∀ γ : FreeMonoid (Fin 1),
      formalInv (fun α : FreeMonoid (Fin 1) ↦ f α.toList.length) γ = aSeq γ.toList.length := by
    intro γ
    have hγ : γ = FreeMonoid.of (0 : Fin 1) ^ γ.toList.length :=
      FreeMonoid.ext_iff.mpr (List.ext_getElem (hlen_pow _).symm fun _ _ _ ↦ Subsingleton.elim _ _)
    conv_lhs => rw [hγ]
  have ha_conv : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), aSeq j * f (m - j) =
      if m = 0 then 1 else 0 := by
    intro m
    have h := seriesMul_formalInv_left (n := 1) (b := fun α ↦ f α.toList.length)
      (by simp [hf0]) (FreeMonoid.of (0 : Fin 1) ^ m)
    have hrad : seriesMul (formalInv (fun α : FreeMonoid (Fin 1) ↦ f α.toList.length))
        (fun α ↦ f α.toList.length) (FreeMonoid.of (0 : Fin 1) ^ m) =
        ∑ j ∈ Finset.range (m + 1), aSeq j * f (m - j) := by
      rw [show formalInv (fun α : FreeMonoid (Fin 1) ↦ f α.toList.length) =
        fun α ↦ aSeq α.toList.length from funext ha_radial, seriesMul_radial, hlen_pow]
    rw [← hrad, h]
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : FreeMonoid.of (0 : Fin 1) ^ m ≠ 1 := fun h1 ↦ by
        have := congrArg (fun w : FreeMonoid (Fin 1) ↦ w.toList.length) h1
        rw [hlen_pow, FreeMonoid.toList_one, List.length_nil] at this; exact hm this
      simp [hm, hne]
  have ha_eq : ∀ γ : FreeMonoid (Fin n),
      formalInv (fun α : FreeMonoid (Fin n) ↦ f α.toList.length) γ = aSeq γ.toList.length :=
    formalInv_radial_eq hf0 ha_conv
  have hratio_mono : Monotone (fun k : ℕ ↦ f (k + 1) / f k) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [div_le_div_iff₀ (hfpos k) (hfpos (k + 1))]
      have h := hlog k; rw [sq] at h; linarith
  have ha0 : aSeq 0 = 1 := by simp [aSeq]
  have ha_nonpos : ∀ m : ℕ, 1 ≤ m → aSeq m ≤ 0 := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · have h1 := ha_conv 1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
          Nat.sub_self, hf0, mul_one, one_ne_zero, ↓reduceIte, ha0, one_mul] at h1
        linarith [hfpos 1]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk0 : k ≠ 0 := by omega
        have hSk := ha_conv k; have hSk1 := ha_conv (k + 1)
        simp only [hk0, ↓reduceIte, Nat.succ_ne_zero] at hSk hSk1
        rw [Finset.sum_range_succ, Nat.sub_self, hf0, mul_one] at hSk1
        have hSk_split : f k + ∑ j ∈ Finset.Ico 1 (k + 1), aSeq j * f (k - j) = 0 := by
          rw [← hSk, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1),
            Nat.sub_zero, ha0, one_mul]
        have hSk1_split : f (k + 1) +
            ∑ j ∈ Finset.Ico 1 (k + 1), aSeq j * f (k + 1 - j) + aSeq (k + 1) = 0 := by
          rw [← hSk1, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1),
            Nat.sub_zero, ha0, one_mul]
        have hcomb : -aSeq (k + 1) = ∑ j ∈ Finset.Ico 1 (k + 1),
            aSeq j * (f (k + 1 - j) - f (k - j) * (f (k + 1) / f k)) := by
          have hmul : (f k + ∑ j ∈ Finset.Ico 1 (k + 1), aSeq j * f (k - j)) *
              (f (k + 1) / f k) = 0 := by rw [hSk_split, zero_mul]
          rw [add_mul, mul_div_cancel₀ _ (hfpos k).ne', Finset.sum_mul] at hmul
          have hdiff : ∑ j ∈ Finset.Ico 1 (k + 1),
              aSeq j * (f (k + 1 - j) - f (k - j) * (f (k + 1) / f k)) =
              (∑ j ∈ Finset.Ico 1 (k + 1), aSeq j * f (k + 1 - j)) -
                ∑ j ∈ Finset.Ico 1 (k + 1), aSeq j * f (k - j) * (f (k + 1) / f k) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hdiff]; linarith
        have hnonneg : 0 ≤ -aSeq (k + 1) := by
          rw [hcomb]
          refine Finset.sum_nonneg fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          have hbr : f (k + 1 - j) - f (k - j) * (f (k + 1) / f k) ≤ 0 := by
            rw [show k + 1 - j = (k - j) + 1 by omega]
            linarith [(div_le_iff₀ (hfpos (k - j))).mp (hratio_mono (Nat.sub_le k j))]
          exact mul_nonneg_of_nonpos_of_nonpos (ih j (by omega) hj1) hbr
        linarith
  intro γ hγ
  rw [ha_eq γ]
  refine ha_nonpos γ.toList.length ?_
  have hlen : γ.toList.length ≠ 0 := fun h ↦
    hγ (FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero h))
  omega

end RadialHelpers

/-! ### Example 1.6: Bergman-Type Free Holomorphic Functions $g_s$ -/

section ExampleBergman

/-- The binomial weight coefficient $\binom{s + k - 1}{k} = \prod_{j=0}^{k-1} \frac{s+j}{j+1}$. -/
noncomputable def bergmanCoeff (s : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (s + j) / (j + 1)

theorem bergmanCoeff_def (s : ℝ) (k : ℕ) :
    bergmanCoeff s k = ∏ j ∈ Finset.range k, (s + j) / (j + 1) := by rfl

/-- The Bergman-type radial weight sequence $b_\alpha = \binom{s + |\alpha| - 1}{|\alpha|}$
from Example 1.6. -/
noncomputable def bergmanWeights (n : ℕ) (s : ℝ) (α : FreeMonoid (Fin n)) : ℝ :=
  bergmanCoeff s α.toList.length

theorem bergmanWeights_def (n : ℕ) (s : ℝ) (α : FreeMonoid (Fin n)) :
    bergmanWeights n s α = bergmanCoeff s α.toList.length := by rfl

@[simp] theorem bergmanCoeff_zero (s : ℝ) : bergmanCoeff s 0 = 1 := by
  simp [bergmanCoeff_def]

theorem bergmanCoeff_succ (s : ℝ) (k : ℕ) :
    bergmanCoeff s (k + 1) = bergmanCoeff s k * ((s + k) / (k + 1)) := by
  rw [bergmanCoeff_def, bergmanCoeff_def, Finset.prod_range_succ]

@[simp] theorem bergmanCoeff_one_eq_one (k : ℕ) : bergmanCoeff 1 k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bergmanCoeff_succ, ih, one_mul, add_comm (1 : ℝ) (k : ℝ),
      div_self (by positivity : ((k : ℝ) + 1) ≠ 0)]

@[simp] theorem bergmanWeights_one_eq_one (n : ℕ) (α : FreeMonoid (Fin n)) :
    bergmanWeights n 1 α = 1 :=
  bergmanCoeff_one_eq_one α.toList.length

theorem bergmanCoeff_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < bergmanCoeff s k :=
  Finset.prod_pos fun _ _ ↦ div_pos (by positivity) (by positivity)

theorem bergmanCoeff_ratio {s : ℝ} (hs : 0 < s) (k : ℕ) :
    bergmanCoeff s k / bergmanCoeff s (k + 1) = ((k : ℝ) + 1) / (s + k) := by
  rw [bergmanCoeff_succ]
  have h1 : bergmanCoeff s k ≠ 0 := (bergmanCoeff_pos hs k).ne'
  have h2 : s + (k : ℝ) ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem bergmanWeights_ratio {n : ℕ} {s : ℝ} (hs : 0 < s) (i : Fin n) (α : FreeMonoid (Fin n)) :
    bergmanWeights n s α / bergmanWeights n s (FreeMonoid.of i * α) =
      ((α.toList.length : ℝ) + 1) / (s + α.toList.length) := by
  simpa only [bergmanWeights_def, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton, Nat.add_comm 1] using bergmanCoeff_ratio hs α.toList.length

theorem tendsto_bergmanCoeff_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ ↦ bergmanCoeff s k / bergmanCoeff s (k + 1)) atTop (𝓝 1) := by
  have heq : (fun k : ℕ ↦ bergmanCoeff s k / bergmanCoeff s (k + 1)) =
      fun k : ℕ ↦ 1 + (1 - s) / (s + (k : ℝ)) := by
    ext k; rw [bergmanCoeff_ratio hs k]
    have hne : s + (k : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [heq]
  have hden : Tendsto (fun k : ℕ ↦ s + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_natCast_atTop_atTop
  simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)

theorem bergmanCoeff_ratio_le_of_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k : ℕ) :
    bergmanCoeff s k / bergmanCoeff s (k + 1) ≤ 1 / s := by
  rw [bergmanCoeff_ratio hs0 k, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem bergmanCoeff_ratio_le_one_of_one_le {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    bergmanCoeff s k / bergmanCoeff s (k + 1) ≤ 1 := by
  rw [bergmanCoeff_ratio (by linarith) k, div_le_one (by positivity)]; linarith

theorem ciSup_bergmanCoeff_ratio {s : ℝ} (hs : 0 < s) :
    (⨆ k : ℕ, bergmanCoeff s k / bergmanCoeff s (k + 1)) = if s ≤ 1 then 1 / s else 1 := by
  split_ifs with hs1
  · refine le_antisymm (ciSup_le (bergmanCoeff_ratio_le_of_le_one hs hs1)) ?_
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ bergmanCoeff s k / bergmanCoeff s (k + 1)) :=
      ⟨1 / s, by rintro _ ⟨k, rfl⟩; exact bergmanCoeff_ratio_le_of_le_one hs hs1 k⟩
    have h0 := le_ciSup hbdd 0
    rwa [bergmanCoeff_ratio hs 0, Nat.cast_zero, zero_add, add_zero] at h0
  · have h1s : 1 ≤ s := le_of_not_ge hs1
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ bergmanCoeff s k / bergmanCoeff s (k + 1)) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact bergmanCoeff_ratio_le_one_of_one_le h1s k⟩
    refine le_antisymm (ciSup_le (bergmanCoeff_ratio_le_one_of_one_le h1s))
      (le_of_tendsto' (tendsto_bergmanCoeff_ratio hs) fun k ↦ le_ciSup hbdd k)

/-- For every $s > 0$, `bergmanWeights n s` has positive bounded step ratios. -/
theorem hasPositiveBoundedWeights_bergmanWeights {n : ℕ} {s : ℝ} (hs : 0 < s) :
    HasPositiveBoundedWeights (bergmanWeights n s) := by
  refine hasPositiveBoundedWeights_radial (bergmanCoeff_zero s) (bergmanCoeff_pos hs)
    ⟨max (1 / s) 1, fun k ↦ ?_⟩
  rcases le_total s 1 with hs1 | hs1
  · exact (bergmanCoeff_ratio_le_of_le_one hs hs1 k).trans (le_max_left _ _)
  · exact (bergmanCoeff_ratio_le_one_of_one_le hs1 k).trans (le_max_right _ _)

/-- For $s = 1$, the Bergman weighted left creation operators coincide with the unweighted left
creation operators $S_1, \dots, S_n$. -/
theorem weightedLeftCreation_bergmanWeights_one (n : ℕ) (i : Fin n) :
    weightedLeftCreation (bergmanWeights n 1)
        (hasPositiveBoundedWeights_bergmanWeights zero_lt_one) i =
      leftCreation n i :=
  fock_clm_ext_basis fun α ↦ by simp

/-- For every $s > 0$, `bergmanWeights n s` defines a free holomorphic function near the origin. -/
theorem isFreeHolomorphic_bergmanWeights {n : ℕ} {s : ℝ} (hs : 0 < s) :
    IsFreeHolomorphic (bergmanWeights n s) := by
  refine isFreeHolomorphic_radial (M := s + 1) (by positivity) fun k _ ↦ ?_
  have hle : ∀ m : ℕ, bergmanCoeff s m ≤ (s + 1) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [bergmanCoeff_succ, pow_succ]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [abs_of_pos (bergmanCoeff_pos hs k)]
  exact hle k

/-- For every $s > 0$, `bergmanWeights n s` satisfies `RatioDiffTendstoZero` for every generator. -/
theorem ratioDiffTendstoZero_bergmanWeights {n : ℕ} {s : ℝ} (hs : 0 < s) (i : Fin n) :
    RatioDiffTendstoZero (bergmanWeights n s) i :=
  ratioDiffTendstoZero_radial (tendsto_bergmanCoeff_ratio hs) i

/-- Pascal recurrence for Bergman coefficients:
$\binom{s + k}{k} - \binom{s + k - 1}{k - 1} = \binom{s + k - 1}{k}$. -/
theorem bergmanCoeff_pascal (s : ℝ) (k : ℕ) :
    bergmanCoeff s (k + 1) = bergmanCoeff (s + 1) (k + 1) - bergmanCoeff (s + 1) k := by
  have hshift : ∀ m : ℕ, bergmanCoeff s (m + 1) = s / (m + 1) * bergmanCoeff (s + 1) m := fun m ↦ by
    induction m with
    | zero => simp [bergmanCoeff_succ]
    | succ m ih =>
      rw [bergmanCoeff_succ, ih, bergmanCoeff_succ]; push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
  rw [hshift k, bergmanCoeff_succ (s + 1) k]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Telescoping partial-sum identity $\sum_{j=0}^m \binom{s+j-1}{j} = \binom{s+m}{m}$. -/
theorem sum_bergmanCoeff_range (s : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), bergmanCoeff s j = bergmanCoeff (s + 1) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, bergmanCoeff_pascal s m]; ring

private noncomputable def bergmanPoly (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k, Polynomial.C (((j : ℝ) + 1)⁻¹) * (Polynomial.X + Polynomial.C (j : ℝ))

private theorem eval_bergmanPoly (x : ℝ) (k : ℕ) :
    (bergmanPoly k).eval x = bergmanCoeff x k := by
  rw [bergmanPoly, bergmanCoeff_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    div_eq_inv_mul]

/-- Chu–Vandermonde convolution identity for Bergman coefficients:
$\sum_{j=0}^m \binom{x+j-1}{j}\binom{y+m-j-1}{m-j} = \binom{x+y+m-1}{m}$. -/
theorem bergmanCoeff_chu_vandermonde (x y : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), bergmanCoeff x j * bergmanCoeff y (m - j) =
      bergmanCoeff (x + y) m := by
  have hnat : ∀ (k : ℕ) (m : ℕ),
      ∑ j ∈ Finset.range (m + 1), bergmanCoeff x j * bergmanCoeff (k : ℝ) (m - j) =
        bergmanCoeff (x + (k : ℝ)) m := by
    intro k; induction k with
    | zero =>
      intro m; rw [Nat.cast_zero, add_zero, Finset.sum_eq_single m]
      · simp
      · intro j hj hjm
        have hpos : 0 < m - j := by have := Finset.mem_range.mp hj; omega
        have h0 : bergmanCoeff 0 (m - j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hpos) (by simp)
        rw [h0, mul_zero]
      · simp
    | succ k ih =>
      intro m
      rw [Nat.cast_succ, ← add_assoc, ← sum_bergmanCoeff_range (x + (k : ℝ)) m]
      simp_rw [← ih]
      have hswap :
          ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
              bergmanCoeff x j * bergmanCoeff (k : ℝ) (r - j) =
          ∑ j ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m - j + 1),
              bergmanCoeff x j * bergmanCoeff (k : ℝ) t := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
          (fun ⟨r, j⟩ hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩)
          (fun ⟨j, t⟩ hq ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; exact ⟨by omega, by omega⟩)
          (fun ⟨r, j⟩ hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
          (fun ⟨j, t⟩ hq ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
          (fun _ _ ↦ rfl)
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, sum_bergmanCoeff_range (k : ℝ) (m - j)]
  let P : Polynomial ℝ :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (bergmanCoeff x j) * bergmanPoly (m - j)
  let Q : Polynomial ℝ := (bergmanPoly m).comp (Polynomial.C x + Polynomial.X)
  have hevalP (z : ℝ) : P.eval z =
      ∑ j ∈ Finset.range (m + 1), bergmanCoeff x j * bergmanCoeff z (m - j) := by
    change Polynomial.evalRingHom z P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eval_bergmanPoly]
  have hevalQ (z : ℝ) : Q.eval z = bergmanCoeff (x + z) m := by
    simp [Q, Polynomial.eval_comp, eval_bergmanPoly]
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, hevalP, hevalQ]; exact hnat k m
  have heval := congrArg (Polynomial.eval y) hPQ
  rwa [hevalP, hevalQ] at heval

/-- The formal inverse coefficient $(-1)^k \binom{s}{k}$ of the Bergman series $g_s$. -/
noncomputable def bergmanInvCoeff (s : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (s - j) / (j + 1)

theorem bergmanInvCoeff_def (s : ℝ) (k : ℕ) :
    bergmanInvCoeff s k = (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, (s - j) / (j + 1) := by rfl

theorem bergmanInvCoeff_eq_bergmanCoeff_neg (s : ℝ) (k : ℕ) :
    bergmanInvCoeff s k = bergmanCoeff (-s) k := by
  rw [bergmanInvCoeff_def, bergmanCoeff_def,
    show (-1 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Exact formula for the formal inverse of $g_s$ from Example 1.6:
$a_\alpha = (-1)^{|\alpha|} \binom{s}{|\alpha|}$. -/
theorem formalInv_bergmanWeights {n : ℕ} (s : ℝ) (γ : FreeMonoid (Fin n)) :
    formalInv (bergmanWeights n s) γ = bergmanInvCoeff s γ.toList.length := by
  refine formalInv_radial_eq (bergmanCoeff_zero s) (fun m ↦ ?_) γ
  simp_rw [bergmanInvCoeff_eq_bergmanCoeff_neg]
  rw [bergmanCoeff_chu_vandermonde (-s) s m, neg_add_cancel]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte, bergmanCoeff_def]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)) (by simp)

/-- Constant tail sign of `formalInv (bergmanWeights n s)` (`main.tex:483`): for every
$s \in \mathbb{R}$, there exists $N_s \ge 2$ such that $a_\alpha$ has constant sign for all
$|\alpha| > N_s$. -/
theorem exists_constant_sign_formalInv_bergmanWeights {n : ℕ} (s : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧
      ((∀ α : FreeMonoid (Fin n), N < α.toList.length → 0 ≤ formalInv (bergmanWeights n s) α) ∨
       (∀ α : FreeMonoid (Fin n), N < α.toList.length → formalInv (bergmanWeights n s) α ≤ 0)) := by
  let N : ℕ := max 2 (Nat.ceil s + 1)
  have hNs : s < (N : ℝ) := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    have h2 : (Nat.ceil s : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 (Nat.ceil s + 1)
    linarith
  have hprod_nonneg (d : ℕ) : 0 ≤ ∏ j ∈ Finset.range d,
      (((N + 1 + j : ℕ) : ℝ) - s) / (((N + 1 + j : ℕ) : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ ↦ by
      have hj : s < ((N + 1 + j : ℕ) : ℝ) := by push_cast; linarith
      exact div_nonneg (by linarith) (by positivity)
  have hfac (k : ℕ) (hk : N < k) :
      bergmanCoeff (-s) k = bergmanCoeff (-s) (N + 1) *
        ∏ j ∈ Finset.range (k - (N + 1)),
          (((N + 1 + j : ℕ) : ℝ) - s) / (((N + 1 + j : ℕ) : ℝ) + 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = (N + 1) + d := ⟨k - (N + 1), by omega⟩
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, bergmanCoeff_succ, ih (by omega), Finset.prod_range_succ, mul_assoc]
      congr 2; ring
  refine ⟨N, le_max_left 2 _, ?_⟩
  rcases le_total 0 (bergmanCoeff (-s) (N + 1)) with hpos | hneg
  · exact Or.inl fun α hα ↦ by
      rw [formalInv_bergmanWeights, bergmanInvCoeff_eq_bergmanCoeff_neg, hfac _ hα]
      exact mul_nonneg hpos (hprod_nonneg _)
  · exact Or.inr fun α hα ↦ by
      rw [formalInv_bergmanWeights, bergmanInvCoeff_eq_bergmanCoeff_neg, hfac _ hα]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hprod_nonneg _)

/-- Regularity of the Bergman domain $\mathcal{D}_{g_s^{-1}}$ for $0 < s \le 1$ (Example 1.6). -/
theorem isRegular_bergmanWeights {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsRegular (bergmanWeights n s) := by
  refine (isRegular_iff _).mpr ⟨hasPositiveBoundedWeights_bergmanWeights hs0,
    isFreeHolomorphic_bergmanWeights hs0, fun α hα ↦ ?_, fun i ↦ ?_⟩
  · rw [formalInv_bergmanWeights, bergmanInvCoeff_eq_bergmanCoeff_neg]
    have h0 : α.toList.length ≠ 0 := fun h ↦
      hα (FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero h))
    obtain ⟨m, hm⟩ : ∃ m, α.toList.length = m + 1 := ⟨α.toList.length - 1, by omega⟩
    rw [hm, bergmanCoeff_def, Finset.prod_range_succ',
      show (-s + ((0 : ℕ) : ℝ)) / (((0 : ℕ) : ℝ) + 1) = -s by simp]
    refine mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j _ ↦ ?_) (by linarith)
    have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    exact div_nonneg (by linarith) (by positivity)
  · rw [formalInv_of, bergmanWeights_def]
    simp only [FreeMonoid.toList_of, List.length_singleton, bergmanCoeff_succ, bergmanCoeff_zero,
      one_mul, Nat.cast_zero, add_zero, zero_add, div_one]
    linarith

/-- For every $s \ge 1$, the binomial inverse coefficients $\binom{s}{k}$ are absolutely summable:
$\sum_{k=0}^\infty |(-1)^k \binom{s}{k}| < \infty$ (Example 1.6, `main.tex:486`). -/
theorem summable_abs_bergmanInvCoeff {s : ℝ} (hs : 1 ≤ s) :
    Summable fun k : ℕ ↦ |bergmanInvCoeff s k| := by
  simp_rw [bergmanInvCoeff_eq_bergmanCoeff_neg]
  let M : ℕ := Nat.ceil s + 1
  have hMs : s < (M : ℝ) := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    have h2 : (M : ℝ) = (Nat.ceil s : ℝ) + 1 := by simp [M]
    linarith
  have hprod_nonneg (d : ℕ) : 0 ≤ ∏ j ∈ Finset.range d,
      (((M + j : ℕ) : ℝ) - s) / (((M + j : ℕ) : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ ↦ by
      have : s < ((M + j : ℕ) : ℝ) := by push_cast; linarith
      exact div_nonneg (by linarith) (by positivity)
  have hsame (d : ℕ) : bergmanCoeff (-s) (M + d) = bergmanCoeff (-s) M *
      ∏ j ∈ Finset.range d, (((M + j : ℕ) : ℝ) - s) / (((M + j : ℕ) : ℝ) + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, bergmanCoeff_succ, ih, Finset.prod_range_succ, mul_assoc]
      congr 2; ring
  have htail_bound (N : ℕ) : |bergmanCoeff (1 - s) (M + N)| ≤ |bergmanCoeff (1 - s) M| := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← add_assoc, bergmanCoeff_succ, abs_mul]
      have hfac : |(1 - s + ((M + N : ℕ) : ℝ)) / (((M + N : ℕ) : ℝ) + 1)| ≤ 1 := by
        have hpos : 0 ≤ 1 - s + ((M + N : ℕ) : ℝ) := by push_cast; linarith
        rw [abs_of_nonneg (div_nonneg hpos (by positivity)), div_le_one (by positivity)]
        push_cast; linarith
      exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans (by simpa using ih)
  have hshift_summ : Summable fun d : ℕ ↦ |bergmanCoeff (-s) (M + d)| := by
    refine summable_of_sum_range_le (c := 2 * |bergmanCoeff (1 - s) M| + |bergmanCoeff (-s) M|)
      (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have hsign_eq : ∑ d ∈ Finset.range N, |bergmanCoeff (-s) (M + d)| =
        |∑ d ∈ Finset.range N, bergmanCoeff (-s) (M + d)| := by
      have hsum_fac : ∑ d ∈ Finset.range N, bergmanCoeff (-s) (M + d) =
          bergmanCoeff (-s) M * ∑ d ∈ Finset.range N,
            ∏ j ∈ Finset.range d, (((M + j : ℕ) : ℝ) - s) / (((M + j : ℕ) : ℝ) + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ hsame d
      rw [hsum_fac, abs_mul,
        abs_of_nonneg (Finset.sum_nonneg fun d _ ↦ hprod_nonneg d), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hsame d, abs_mul, abs_of_nonneg (hprod_nonneg d)]
    rw [hsign_eq]
    cases N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
    | succ N =>
      have htel : ∑ d ∈ Finset.range (N + 1), bergmanCoeff (-s) (M + d) =
          bergmanCoeff (1 - s) (M + N) - bergmanCoeff (1 - s) M + bergmanCoeff (-s) M := by
        have h1 := sum_bergmanCoeff_range (-s) (M + N)
        have h2 := sum_bergmanCoeff_range (-s) M
        rw [show -s + 1 = 1 - s by ring] at h1 h2
        have hsplit : ∑ j ∈ Finset.range (M + N + 1), bergmanCoeff (-s) j =
            (∑ j ∈ Finset.range M, bergmanCoeff (-s) j) +
              ∑ d ∈ Finset.range (N + 1), bergmanCoeff (-s) (M + d) := by
          rw [show M + N + 1 = M + (N + 1) by omega, Finset.sum_range_add]
        have hM := Finset.sum_range_succ (fun j ↦ bergmanCoeff (-s) j) M
        linarith
      rw [htel]
      have htri1 := abs_add_le (bergmanCoeff (1 - s) (M + N) - bergmanCoeff (1 - s) M)
        (bergmanCoeff (-s) M)
      have htri2 := abs_sub (bergmanCoeff (1 - s) (M + N)) (bergmanCoeff (1 - s) M)
      linarith [htail_bound N]
  exact (summable_nat_add_iff M).mp (by simpa only [Nat.add_comm] using hshift_summ)

/-- For every $s \ge 1$, the Bergman defect series
$\sum_{k=0}^\infty \sum_{|\alpha|=k} a_\alpha W_\alpha W_\alpha^*$ converges in the operator-norm
topology (Example 1.6, `main.tex:487`). -/
theorem defectNormConverges_bergmanWeights {n : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    DefectNormConverges (bergmanWeights n s)
      (hasPositiveBoundedWeights_bergmanWeights (by linarith)) := by
  have hs0 : 0 < s := by linarith
  let hb := hasPositiveBoundedWeights_bergmanWeights (n := n) hs0
  let W := weightedLeftCreation (bergmanWeights n s) hb
  let term : ℕ → (FullFockSpace n →L[ℂ] FullFockSpace n) := fun p ↦
    ∑ α ∈ wordsOfLength n p,
      (formalInv (bergmanWeights n s) α : ℂ) • (wordOp W α * (wordOp W α)†)
  have hmono : Monotone (bergmanCoeff s) := monotone_nat_of_le_succ fun k ↦ by
    rw [bergmanCoeff_succ]
    exact le_mul_of_one_le_right (bergmanCoeff_pos hs0 k).le
      ((one_le_div (by positivity)).mpr (by linarith))
  have hterm_norm : ∀ p : ℕ, ‖term p‖ ≤ |bergmanInvCoeff s p| := fun p ↦ by
    let d : FreeMonoid (Fin n) → ℝ := fun γ ↦
      if p ≤ γ.toList.length then
        bergmanInvCoeff s p * (bergmanCoeff s (γ.toList.length - p) /
          bergmanCoeff s γ.toList.length)
      else 0
    refine norm_le_of_fock_diag_bound (abs_nonneg _) (d := d) (fun γ ↦ ?_) (fun γ ↦ ?_)
    · dsimp only [term, d]; rw [sum_apply]
      split_ifs with hp
      · let α₀ : FreeMonoid (Fin n) := FreeMonoid.ofList (γ.toList.take p)
        let β₀ : FreeMonoid (Fin n) := FreeMonoid.ofList (γ.toList.drop p)
        have hγ : γ = α₀ * β₀ := by ext; simp [α₀, β₀, List.take_append_drop]
        rw [Finset.sum_eq_single α₀]
        · rw [smul_apply, hγ, wordOp_weightedLeftCreation_mul_adjoint_apply_basis, ← hγ, smul_smul,
            formalInv_bergmanWeights, ← Complex.ofReal_mul]
          simp [α₀, β₀, bergmanWeights_def, List.length_take_of_le hp, List.length_drop]
        · intro α hα hne
          rw [smul_apply, wordOp_weightedLeftCreation_mul_adjoint_apply_of_not_prefix _ hb,
            smul_zero]
          intro β hEq; apply hne; ext
          have hlist := congrArg FreeMonoid.toList hEq
          simp [α₀, hlist, mem_wordsOfLength_iff.mp hα]
        · intro hnot
          exact absurd (mem_wordsOfLength_iff.mpr (by simp [α₀, hp])) hnot
      · rw [Complex.ofReal_zero, zero_smul]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [smul_apply, wordOp_weightedLeftCreation_mul_adjoint_apply_of_not_prefix _ hb, smul_zero]
        intro β hEq
        have hlist := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) hEq
        simp only [FreeMonoid.toList_mul, List.length_append, mem_wordsOfLength_iff.mp hα] at hlist
        omega
    · dsimp only [d]; split_ifs with hp
      · rw [abs_mul, abs_of_pos (div_pos (bergmanCoeff_pos hs0 _) (bergmanCoeff_pos hs0 _))]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((div_le_one (bergmanCoeff_pos hs0 _)).mpr (hmono (Nat.sub_le _ _)))
      · simp
  have hsumm : Summable term :=
    Summable.of_norm_bounded (summable_abs_bergmanInvCoeff hs) hterm_norm
  refine (defectNormConverges_iff _ _).mpr ⟨∑' p, term p, ?_⟩
  exact (hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
    simp only [Function.comp_apply, defectPartialSum_def, term, W]

/-- For every $s > 0$, the Bergman free holomorphic function $g_s$ is admissible (Example 1.6). -/
theorem isAdmissible_bergmanWeights {n : ℕ} {s : ℝ} (hs : 0 < s) :
    IsAdmissible (bergmanWeights n s) := by
  rcases le_total s 1 with hs1 | hs1
  · exact (isRegular_bergmanWeights hs hs1).isAdmissible
  · exact isAdmissible_of_defectNormConverges (isFreeHolomorphic_bergmanWeights hs)
      (defectNormConverges_bergmanWeights hs1)

end ExampleBergman

/-! ### Example 1.7: Dirichlet-Type Free Holomorphic Functions $\xi_s$ -/

section ExampleDirichlet

/-- The Dirichlet weight coefficient $(k + 1)^s$. -/
noncomputable def dirichletCoeff (s : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ s

theorem dirichletCoeff_def (s : ℝ) (k : ℕ) : dirichletCoeff s k = ((k : ℝ) + 1) ^ s := by rfl

/-- The Dirichlet-type radial weight sequence $b_\alpha = (|\alpha| + 1)^s$ from Example 1.7. -/
noncomputable def dirichletWeights (n : ℕ) (s : ℝ) (α : FreeMonoid (Fin n)) : ℝ :=
  dirichletCoeff s α.toList.length

theorem dirichletWeights_def (n : ℕ) (s : ℝ) (α : FreeMonoid (Fin n)) :
    dirichletWeights n s α = dirichletCoeff s α.toList.length := by rfl

@[simp] theorem dirichletCoeff_zero (s : ℝ) : dirichletCoeff s 0 = 1 := by
  simp [dirichletCoeff_def]

theorem dirichletCoeff_pos (s : ℝ) (k : ℕ) : 0 < dirichletCoeff s k :=
  Real.rpow_pos_of_pos (by positivity) s

theorem dirichletCoeff_ratio (s : ℝ) (k : ℕ) :
    dirichletCoeff s k / dirichletCoeff s (k + 1) = (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ s := by
  rw [dirichletCoeff_def, dirichletCoeff_def, Real.div_rpow (by positivity) (by positivity)]
  push_cast; ring_nf

theorem dirichletWeights_ratio {n : ℕ} (s : ℝ) (i : Fin n) (α : FreeMonoid (Fin n)) :
    dirichletWeights n s α / dirichletWeights n s (FreeMonoid.of i * α) =
      (((α.toList.length : ℝ) + 1) / ((α.toList.length : ℝ) + 2)) ^ s := by
  simpa only [dirichletWeights_def, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton, Nat.add_comm 1] using dirichletCoeff_ratio s α.toList.length

theorem tendsto_dirichletCoeff_ratio (s : ℝ) :
    Tendsto (fun k : ℕ ↦ dirichletCoeff s k / dirichletCoeff s (k + 1)) atTop (𝓝 1) := by
  simp_rw [dirichletCoeff_ratio]
  have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
        fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := by
      ext k; have hne : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ s) (𝓝 1) (𝓝 ((1 : ℝ) ^ s)) :=
    (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto
  simpa only [Function.comp_def, Real.one_rpow] using hrpow.comp hbase

theorem dirichletCoeff_ratio_le_of_neg {s : ℝ} (hs : s < 0) (k : ℕ) :
    dirichletCoeff s k / dirichletCoeff s (k + 1) ≤ 1 / (2 : ℝ) ^ s := by
  rw [dirichletCoeff_ratio, one_div, ← Real.rpow_neg zero_le_two,
    show (2 : ℝ) ^ (-s) = ((1 : ℝ) / 2) ^ s by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]]
  have hle : (1 : ℝ) / 2 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle hs.le

theorem dirichletCoeff_ratio_le_one_of_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    dirichletCoeff s k / dirichletCoeff s (k + 1) ≤ 1 := by
  rw [dirichletCoeff_ratio]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) hs

theorem ciSup_dirichletCoeff_ratio (s : ℝ) :
    (⨆ k : ℕ, dirichletCoeff s k / dirichletCoeff s (k + 1)) =
      if s < 0 then 1 / (2 : ℝ) ^ s else 1 := by
  split_ifs with hs
  · have hbdd : BddAbove (Set.range fun k : ℕ ↦ dirichletCoeff s k / dirichletCoeff s (k + 1)) :=
      ⟨1 / (2 : ℝ) ^ s, by rintro _ ⟨k, rfl⟩; exact dirichletCoeff_ratio_le_of_neg hs k⟩
    refine le_antisymm (ciSup_le (dirichletCoeff_ratio_le_of_neg hs)) ?_
    have h0 := le_ciSup hbdd 0
    rw [dirichletCoeff_ratio] at h0
    simpa only [Nat.cast_zero, zero_add, Real.div_rpow zero_le_one zero_le_two,
      Real.one_rpow] using h0
  · have h0s : 0 ≤ s := not_lt.mp hs
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ dirichletCoeff s k / dirichletCoeff s (k + 1)) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact dirichletCoeff_ratio_le_one_of_nonneg h0s k⟩
    refine le_antisymm (ciSup_le (dirichletCoeff_ratio_le_one_of_nonneg h0s))
      (le_of_tendsto' (tendsto_dirichletCoeff_ratio s) fun k ↦ le_ciSup hbdd k)

/-- For every $s \in \mathbb{R}$, `dirichletWeights n s` has positive bounded step ratios. -/
theorem hasPositiveBoundedWeights_dirichletWeights {n : ℕ} (s : ℝ) :
    HasPositiveBoundedWeights (dirichletWeights n s) := by
  refine hasPositiveBoundedWeights_radial (dirichletCoeff_zero s) (dirichletCoeff_pos s) ?_
  by_cases hs : s < 0
  · exact ⟨1 / (2 : ℝ) ^ s, dirichletCoeff_ratio_le_of_neg hs⟩
  · exact ⟨1, dirichletCoeff_ratio_le_one_of_nonneg (not_lt.mp hs)⟩

/-- For every $s \in \mathbb{R}$, `dirichletWeights n s` is free holomorphic near the origin. -/
theorem isFreeHolomorphic_dirichletWeights {n : ℕ} (s : ℝ) :
    IsFreeHolomorphic (dirichletWeights n s) := by
  have hk2 (k : ℕ) : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [one_le_pow₀ (a := (2 : ℝ)) (by norm_num) (n := k)]
  refine isFreeHolomorphic_radial (M := max 1 ((2 : ℝ) ^ s)) (by positivity) fun k _ ↦ ?_
  rw [abs_of_pos (dirichletCoeff_pos s k), dirichletCoeff_def]
  rcases le_total s 0 with hs | hs
  · have h1 : ((k : ℝ) + 1) ^ s ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs
    exact h1.trans <| (one_pow k).symm.trans_le (pow_le_pow_left₀ zero_le_one (le_max_left _ _) k)
  · calc ((k : ℝ) + 1) ^ s
        ≤ ((2 : ℝ) ^ k) ^ s := Real.rpow_le_rpow (by positivity) (hk2 k) hs
      _ = ((2 : ℝ) ^ s) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ (max 1 ((2 : ℝ) ^ s)) ^ k :=
          pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two s) (le_max_right _ _) k

/-- For every $s \in \mathbb{R}$, `dirichletWeights n s` satisfies `RatioDiffTendstoZero`. -/
theorem ratioDiffTendstoZero_dirichletWeights {n : ℕ} (s : ℝ) (i : Fin n) :
    RatioDiffTendstoZero (dirichletWeights n s) i :=
  ratioDiffTendstoZero_radial (tendsto_dirichletCoeff_ratio s) i

/-- For every $s \le 0$, the Dirichlet domain $\mathcal{D}_{\xi_s^{-1}}$ is regular
(Example 1.7, `main.tex:497`). -/
theorem isRegular_dirichletWeights {n : ℕ} {s : ℝ} (hs : s ≤ 0) :
    IsRegular (dirichletWeights n s) := by
  refine (isRegular_iff _).mpr ⟨hasPositiveBoundedWeights_dirichletWeights s,
    isFreeHolomorphic_dirichletWeights s, ?_, fun i ↦ by
      rw [formalInv_of, dirichletWeights_def]
      simp only [FreeMonoid.toList_of, List.length_singleton]
      linarith [dirichletCoeff_pos s 1]⟩
  refine kaluza_formalInv_nonpos (dirichletCoeff_zero s) (dirichletCoeff_pos s) fun k ↦ ?_
  simp only [dirichletCoeff_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hsq : (((k : ℝ) + 1 + 1) ^ s) ^ 2 = (((k : ℝ) + 2) ^ 2) ^ s := by
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hprod : ((k : ℝ) + 1) ^ s * ((k : ℝ) + 2 + 1) ^ s =
      (((k : ℝ) + 1) * ((k : ℝ) + 3)) ^ s := by
    rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [hsq, hprod]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs

/-- For every $s \le 0$, the Dirichlet free holomorphic function $\xi_s$ is admissible. -/
theorem isAdmissible_dirichletWeights_of_nonpos {n : ℕ} {s : ℝ} (hs : s ≤ 0) :
    IsAdmissible (dirichletWeights n s) :=
  (isRegular_dirichletWeights hs).isAdmissible

/-- Formal inverse coefficient sequence of $\xi_1$: $1, -2, 1, 0, 0, \dots$. -/
def dirichletOneInv : ℕ → ℝ
  | 0 => 1
  | 1 => -2
  | 2 => 1
  | _ => 0

/-- Exact formal inverse of $\xi_1$: $1 - 2(Z_1 + \cdots + Z_n) + (Z_1 + \cdots + Z_n)^2$. -/
theorem formalInv_dirichletWeights_one {n : ℕ} (γ : FreeMonoid (Fin n)) :
    formalInv (dirichletWeights n 1) γ = dirichletOneInv γ.toList.length := by
  refine formalInv_radial_eq (a := dirichletOneInv) (dirichletCoeff_zero 1) (fun m ↦ ?_) γ
  simp only [dirichletCoeff_def, Real.rpow_one]
  match m with
  | 0 => simp [dirichletOneInv]
  | 1 => simp [dirichletOneInv, Finset.sum_range_succ]; norm_num
  | 2 => simp [dirichletOneInv, Finset.sum_range_succ]; norm_num
  | m + 3 =>
    have h1 := Finset.sum_range_eq_add_Ico
      (f := fun j ↦ dirichletOneInv j * ((↑(m + 3 - j) : ℝ) + 1)) (by omega : 0 < m + 4)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 4),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < m + 4)] at h1
    have hzero : ∑ j ∈ Finset.Ico 3 (m + 4),
        dirichletOneInv j * ((↑(m + 3 - j) : ℝ) + 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by have := (Finset.mem_Ico.mp hj).1; omega⟩
        simp [dirichletOneInv]
    rw [show m + 3 + 1 = m + 4 by omega, h1, hzero, add_zero]
    simp only [dirichletOneInv, Nat.sub_zero, show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    ring

/-- For $s = 1$, the Dirichlet defect series stabilizes at $k = 2$ and converges in operator norm.
-/
theorem defectNormConverges_dirichletWeights_one (n : ℕ) :
    DefectNormConverges (dirichletWeights n 1) (hasPositiveBoundedWeights_dirichletWeights 1) := by
  refine (defectNormConverges_iff _ _).mpr ⟨defectPartialSum (formalInv (dirichletWeights n 1))
      (weightedLeftCreation (dirichletWeights n 1)
        (hasPositiveBoundedWeights_dirichletWeights 1)) 2,
    tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_⟩
  simp only [defectPartialSum_def]
  rw [← Finset.sum_sdiff (Finset.range_mono (by omega : 3 ≤ k + 1))]
  have hz : ∑ p ∈ Finset.range (k + 1) \ Finset.range 3,
      ∑ α ∈ wordsOfLength n p, (formalInv (dirichletWeights n 1) α : ℂ) •
        (wordOp (weightedLeftCreation (dirichletWeights n 1)
            (hasPositiveBoundedWeights_dirichletWeights 1)) α *
          (wordOp (weightedLeftCreation (dirichletWeights n 1)
            (hasPositiveBoundedWeights_dirichletWeights 1)) α)†) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    have hp3 : 3 ≤ p := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hp; omega
    obtain ⟨m, hm⟩ : ∃ m, α.toList.length = m + 3 :=
      ⟨p - 3, by rw [mem_wordsOfLength_iff.mp hα]; omega⟩
    rw [formalInv_dirichletWeights_one, hm]; simp [dirichletOneInv]
  rw [hz, zero_add]

/-- For $s = 1$, the Dirichlet free holomorphic function $\xi_1$ is admissible. -/
theorem isAdmissible_dirichletWeights_one (n : ℕ) :
    IsAdmissible (dirichletWeights n 1) :=
  isAdmissible_of_defectNormConverges (isFreeHolomorphic_dirichletWeights 1)
    (defectNormConverges_dirichletWeights_one n)

/-- Formal inverse coefficient sequence of $\xi_2$: $1, -4, 7$, and $(-1)^k \cdot 8$ for $k \ge 3$.
-/
def dirichletTwoInv : ℕ → ℝ
  | 0 => 1
  | 1 => -4
  | 2 => 7
  | k => (-1 : ℝ) ^ k * 8

/-- Exact formal inverse of $\xi_2$. -/
theorem formalInv_dirichletWeights_two {n : ℕ} (γ : FreeMonoid (Fin n)) :
    formalInv (dirichletWeights n 2) γ = dirichletTwoInv γ.toList.length := by
  let f : ℕ → ℝ := dirichletCoeff 2
  have hf (k : ℕ) : f k = ((k : ℝ) + 1) ^ 2 := by
    rw [show f k = dirichletCoeff 2 k from rfl, dirichletCoeff_def, Real.rpow_two]
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), dirichletTwoInv j * f (m - j)
  have hS3 : S 3 = 0 := by
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf, dirichletTwoInv]
    norm_num
  have hSstep (m : ℕ) (hm : 3 ≤ m) : S (m + 1) + S m = 0 := by
    have hsplit (r : ℕ) (hr : 3 ≤ r) :
        S r = f r - 4 * f (r - 1) + 7 * f (r - 2) +
          ∑ j ∈ Finset.Ico 3 (r + 1), (-1 : ℝ) ^ j * 8 * f (r - j) := by
      dsimp only [S]
      have h1 := Finset.sum_range_eq_add_Ico (f := fun j ↦ dirichletTwoInv j * f (r - j))
        (by omega : 0 < r + 1)
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < r + 1)] at h1
      have htail : ∑ j ∈ Finset.Ico 3 (r + 1), dirichletTwoInv j * f (r - j) =
          ∑ j ∈ Finset.Ico 3 (r + 1), (-1 : ℝ) ^ j * 8 * f (r - j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by have := (Finset.mem_Ico.mp hj).1; omega⟩
          simp [dirichletTwoInv]
      rw [h1, htail]
      simp only [dirichletTwoInv, Nat.sub_zero]; ring
    rw [hsplit (m + 1) (by omega), hsplit m hm,
      show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
    have hcancel :
        (∑ j ∈ Finset.Ico 3 (m + 2), (-1 : ℝ) ^ j * 8 * f (m + 1 - j)) +
          ∑ j ∈ Finset.Ico 3 (m + 1), (-1 : ℝ) ^ j * 8 * f (m - j) = -8 * f (m - 2) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 3 < m + 2)]
      have hshift : ∑ j ∈ Finset.Ico 4 (m + 2), (-1 : ℝ) ^ j * 8 * f (m + 1 - j) =
          -∑ j ∈ Finset.Ico 3 (m + 1), (-1 : ℝ) ^ j * 8 * f (m - j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun j ↦ j - 1)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
          (fun a ha b hb h ↦ by
            dsimp only at h
            have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr
            ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
             by have := (Finset.mem_Ico.mp hj).2; omega⟩,
            rfl⟩)
          (fun j hj ↦ by
            have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
            have hpow : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
              ring
            rw [show m + 1 - j = m - (j - 1) by omega, hpow]; ring)
      rw [hshift, show m + 1 - 3 = m - 2 by omega]; ring
    have hpoly : f (m + 1) - 4 * f m + 7 * f (m - 1) + (f m - 4 * f (m - 1) + 7 * f (m - 2)) +
        (-8 * f (m - 2)) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      simp only [show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega,
        Nat.add_sub_cancel, hf, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    linarith [hcancel, hpoly]
  refine formalInv_radial_eq (dirichletCoeff_zero 2) (fun m ↦ ?_) γ
  change S m = if m = 0 then 1 else 0
  match m with
  | 0 => simp [S, hf, dirichletTwoInv]
  | 1 => simp [S, Finset.sum_range_succ, hf, dirichletTwoInv]; norm_num
  | 2 => simp [S, Finset.sum_range_succ, hf, dirichletTwoInv]; norm_num
  | m + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    induction m with
    | zero => exact hS3
    | succ m ih => linarith [hSstep (m + 3) (by omega)]

private theorem alternating_sum_bound {g : ℕ → ℝ} (hg0 : ∀ r, 0 ≤ g r)
    (hanti : ∀ r, g (r + 1) ≤ g r) (d : ℕ) :
    0 ≤ ∑ r ∈ Finset.range d, (-1 : ℝ) ^ r * g r ∧
      ∑ r ∈ Finset.range d, (-1 : ℝ) ^ r * g r ≤ g 0 := by
  induction d using Nat.strongRecOn generalizing g with
  | ind d ih =>
    match d with
    | 0 => simp [hg0 0]
    | 1 => simp [hg0 0]
    | d + 2 =>
      have hsplit : ∑ r ∈ Finset.range (d + 2), (-1 : ℝ) ^ r * g r =
          g 0 - g 1 + ∑ r ∈ Finset.range d, (-1 : ℝ) ^ r * g (r + 2) := by
        rw [show d + 2 = 2 + d by omega, Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hcongr : ∑ r ∈ Finset.range d, (-1 : ℝ) ^ (2 + r) * g (2 + r) =
            ∑ r ∈ Finset.range d, (-1 : ℝ) ^ r * g (r + 2) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, add_comm 2 r]
        rw [hcongr]; norm_num; ring
      have hih := ih d (by omega) (g := fun r ↦ g (r + 2)) (fun r ↦ hg0 (r + 2))
        (fun r ↦ hanti (r + 2))
      rw [hsplit]
      exact ⟨by linarith [hih.1, hanti 0], by linarith [hih.2, hanti 1]⟩

/-- For $s = 2$, the Dirichlet free holomorphic function $\xi_2$ is admissible. -/
theorem isAdmissible_dirichletWeights_two (n : ℕ) :
    IsAdmissible (dirichletWeights n 2) := by
  let f : ℕ → ℝ := dirichletCoeff 2
  have hf (k : ℕ) : f k = ((k : ℝ) + 1) ^ 2 := by
    rw [show f k = dirichletCoeff 2 k from rfl, dirichletCoeff_def, Real.rpow_two]
  have hlen (m : ℕ) : (FreeMonoid.of (0 : Fin 1) ^ m).toList.length = m := by
    induction m with | zero => simp | succ m ih => simp [pow_succ, ih]
  have hconv (m : ℕ) : ∑ j ∈ Finset.range (m + 1), dirichletTwoInv j * f (m - j) =
      if m = 0 then 1 else 0 := by
    have h := seriesMul_formalInv_left (n := 1) (b := dirichletWeights 1 2)
      (by simp [dirichletWeights_def]) (FreeMonoid.of (0 : Fin 1) ^ m)
    have hbw : dirichletWeights 1 2 = fun α ↦ f α.toList.length :=
      funext fun α ↦ dirichletWeights_def 1 2 α
    rw [show formalInv (dirichletWeights 1 2) = fun α ↦ dirichletTwoInv α.toList.length from
      funext formalInv_dirichletWeights_two, hbw, seriesMul_radial, hlen m] at h
    rw [h]
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : FreeMonoid.of (0 : Fin 1) ^ m ≠ 1 := fun h1 ↦ by
        have := congrArg (fun w : FreeMonoid (Fin 1) ↦ w.toList.length) h1
        rw [hlen m, FreeMonoid.toList_one, List.length_nil] at this; exact hm this
      simp [hm, hne]
  refine isAdmissible_of_radial_defect_bound (hasPositiveBoundedWeights_dirichletWeights 2)
    (isFreeHolomorphic_dirichletWeights 2) formalInv_dirichletWeights_two (C := 8) (by norm_num)
    fun k m ↦ ?_
  have hfm_pos : 0 < f m := dirichletCoeff_pos 2 m
  rw [abs_div, abs_of_pos hfm_pos, div_le_iff₀ hfm_pos]
  by_cases hkm : m ≤ k
  · rw [Nat.min_eq_right (Nat.succ_le_succ hkm), hconv m]
    split_ifs with hm0
    · subst hm0; norm_num [f]
    · simp only [abs_zero]; positivity
  · have hlt : k < m := not_le.mp hkm
    rw [Nat.min_eq_left (by omega : k + 1 ≤ m + 1)]
    by_cases hk2 : k < 2
    · interval_cases k
      · simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, dirichletTwoInv, one_mul]
        rw [abs_of_pos hfm_pos]; linarith
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
          dirichletTwoInv, one_mul]
        have hle : f (m - 1) ≤ f m := by
          rw [hf, hf]
          have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1), Nat.cast_nonneg (α := ℝ) m]
        have hpos1 : 0 ≤ f (m - 1) := (dirichletCoeff_pos 2 _).le
        change |f m + -4 * f (m - 1)| ≤ 8 * f m
        rw [abs_le]; constructor <;> linarith
    · have hk_ge : 2 ≤ k := not_lt.mp hk2
      have hfull := hconv m
      simp only [show m ≠ 0 by omega, ↓reduceIte] at hfull
      have hsplit := (Finset.sum_range_add_sum_Ico
        (f := fun j ↦ dirichletTwoInv j * f (m - j)) (by omega : k + 1 ≤ m + 1)).symm
      have htail_eq : ∑ j ∈ Finset.range (k + 1), dirichletTwoInv j * f (m - j) =
          -∑ j ∈ Finset.Ico (k + 1) (m + 1), (-1 : ℝ) ^ j * 8 * f (m - j) := by
        have hcongr : ∑ j ∈ Finset.Ico (k + 1) (m + 1), dirichletTwoInv j * f (m - j) =
            ∑ j ∈ Finset.Ico (k + 1) (m + 1), (-1 : ℝ) ^ j * 8 * f (m - j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 := ⟨j - 3, by have := (Finset.mem_Ico.mp hj).1; omega⟩
            simp [dirichletTwoInv]
        linarith [hfull, hsplit, hcongr]
      rw [htail_eq, abs_neg]
      let g : ℕ → ℝ := fun r ↦ if r ≤ m - (k + 1) then f (m - (k + 1) - r) else 0
      have hg0 (r : ℕ) : 0 ≤ g r := by
        dsimp only [g]; split_ifs
        · exact (dirichletCoeff_pos 2 _).le
        · exact le_rfl
      have hanti (r : ℕ) : g (r + 1) ≤ g r := by
        dsimp only [g]; split_ifs with h1 h2
        · rw [hf, hf]
          have : ((m - (k + 1) - (r + 1) : ℕ) : ℝ) ≤ ((m - (k + 1) - r : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ r) _
          nlinarith [Nat.cast_nonneg (α := ℝ) (m - (k + 1) - (r + 1)),
            Nat.cast_nonneg (α := ℝ) (m - (k + 1) - r)]
        · omega
        · exact (dirichletCoeff_pos 2 _).le
        · exact le_rfl
      have hrew : ∑ j ∈ Finset.Ico (k + 1) (m + 1), (-1 : ℝ) ^ j * 8 * f (m - j) =
          ((-1 : ℝ) ^ (k + 1) * 8) * ∑ r ∈ Finset.range (m - k), (-1 : ℝ) ^ r * g r := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun j ↦ j - (k + 1))
          (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
          (fun a ha b hb h ↦ by
            dsimp only at h
            have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
          (fun r hr ↦ ⟨k + 1 + r, Finset.mem_Ico.mpr
            ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
            by dsimp; omega⟩)
          (fun j hj ↦ by
            have hj1 := (Finset.mem_Ico.mp hj).1; have hjm := (Finset.mem_Ico.mp hj).2
            have hrle : j - (k + 1) ≤ m - (k + 1) := by omega
            have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (j - (k + 1)) := by
              rw [← pow_add, show k + 1 + (j - (k + 1)) = j by omega]
            simp only [g, hrle, ↓reduceIte, show m - (k + 1) - (j - (k + 1)) = m - j by omega,
              hpow]; ring)
      rw [hrew, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have halt := alternating_sum_bound hg0 hanti (m - k)
      rw [abs_of_nonneg halt.1]
      have hg0_le : g 0 ≤ f m := by
        simp only [g, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hf]
        have : ((m - (k + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (k + 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) (m - (k + 1)), Nat.cast_nonneg (α := ℝ) m]
      linarith [halt.2, hg0_le]

private def dirichletThreeInv : ℕ → ℝ
  | 0 => 1
  | 1 => -8
  | 2 => 37
  | 3 => -144
  | 4 => 540
  | k + 5 => -4 * dirichletThreeInv (k + 4) - dirichletThreeInv (k + 3)

private theorem formalInv_dirichletWeights_three {n : ℕ} (γ : FreeMonoid (Fin n)) :
    formalInv (dirichletWeights n 3) γ = dirichletThreeInv γ.toList.length := by
  let p : ℕ → ℝ
    | 0 => 1 | 1 => -4 | 2 => 6 | 3 => -4 | 4 => 1 | _ => 0
  let q : ℕ → ℝ
    | 0 => 1 | 1 => 4 | 2 => 1 | _ => 0
  let b3 : ℕ → ℝ := dirichletCoeff 3
  have hb3 (k : ℕ) : b3 k = ((k : ℝ) + 1) ^ 3 := by
    rw [show b3 k = dirichletCoeff 3 k from rfl, dirichletCoeff_def]
    exact_mod_cast Real.rpow_natCast ((k : ℝ) + 1) 3
  let P : FreeMonoid (Fin n) → ℝ := fun α ↦ p α.toList.length
  let Q : FreeMonoid (Fin n) → ℝ := fun α ↦ q α.toList.length
  let A : FreeMonoid (Fin n) → ℝ := fun α ↦ dirichletThreeInv α.toList.length
  let B : FreeMonoid (Fin n) → ℝ := dirichletWeights n 3
  have hPB (δ : FreeMonoid (Fin n)) : seriesMul P B δ = Q δ := by
    change seriesMul (fun α ↦ p α.toList.length) (fun α ↦ b3 α.toList.length) δ =
      q δ.toList.length
    rw [seriesMul_radial]; generalize δ.toList.length = m
    match m with
    | 0 => simp [p, q, hb3]
    | 1 => simp [Finset.sum_range_succ, p, q, hb3]; norm_num
    | 2 => simp [Finset.sum_range_succ, p, q, hb3]; norm_num
    | 3 => simp [Finset.sum_range_succ, p, q, hb3]; norm_num
    | 4 => simp [Finset.sum_range_succ, p, q, hb3]; norm_num
    | m + 5 =>
      rw [show m + 5 + 1 = 5 + (m + 1) by omega, Finset.sum_range_add]
      have hrest : ∑ x ∈ Finset.range (m + 1), p (5 + x) * b3 (m + 5 - (5 + x)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [show 5 + x = x + 5 by omega]; simp [p]
      rw [hrest, add_zero]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p, q, hb3,
        Nat.sub_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
  have hAQ (δ : FreeMonoid (Fin n)) : seriesMul A Q δ = P δ := by
    change seriesMul (fun α ↦ dirichletThreeInv α.toList.length)
      (fun α ↦ q α.toList.length) δ = p δ.toList.length
    rw [seriesMul_radial_comm, seriesMul_radial]; generalize δ.toList.length = m
    match m with
    | 0 => simp [p, q, dirichletThreeInv]
    | 1 => simp [Finset.sum_range_succ, p, q, dirichletThreeInv]; norm_num
    | 2 => simp [Finset.sum_range_succ, p, q, dirichletThreeInv]; norm_num
    | 3 => simp [Finset.sum_range_succ, p, q, dirichletThreeInv]; norm_num
    | 4 => simp [Finset.sum_range_succ, p, q, dirichletThreeInv]; norm_num
    | m + 5 =>
      rw [show m + 5 + 1 = 3 + (m + 3) by omega, Finset.sum_range_add]
      have hrest : ∑ x ∈ Finset.range (m + 3),
          q (3 + x) * dirichletThreeInv (m + 5 - (3 + x)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [show 3 + x = x + 3 by omega]; simp [q]
      rw [hrest, add_zero]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p, q, Nat.sub_zero,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      rw [dirichletThreeInv]; ring
  have hPAB : ∀ δ : FreeMonoid (Fin n), seriesMul P (seriesMul A B) δ = P δ := fun δ ↦ by
    have hcomm : seriesMul P (seriesMul A B) δ = seriesMul A (seriesMul P B) δ := by
      rw [← seriesMul_assoc,
        show seriesMul P A = seriesMul A P from funext (seriesMul_radial_comm p dirichletThreeInv),
        seriesMul_assoc]
    rw [hcomm, show seriesMul P B = Q from funext hPB, hAQ δ]
  have hAB : ∀ δ : FreeMonoid (Fin n), seriesMul A B δ = if δ = 1 then 1 else 0 := fun δ ↦ by
    have hP1 : P 1 = 1 := by simp [P, p]
    have h2 : seriesMul (formalInv P) (seriesMul P (seriesMul A B)) δ =
        seriesMul (formalInv P) P δ := by
      rw [show seriesMul P (seriesMul A B) = P from funext hPAB]
    rw [← seriesMul_assoc,
      show seriesMul (formalInv P) P = fun α ↦ if α = 1 then 1 else 0 from
        funext (seriesMul_formalInv_left hP1)] at h2
    have hleft : seriesMul (fun α : FreeMonoid (Fin n) ↦ if α = 1 then 1 else 0)
        (seriesMul A B) δ = seriesMul A B δ := by
      rw [seriesMul_def, Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        have hjl : j ≤ δ.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne : FreeMonoid.ofList (δ.toList.take j) ≠ 1 := fun h ↦ by
          have := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h
          simp only [List.length_take_of_le hjl, FreeMonoid.toList_one, List.length_nil] at this
          omega
        simp [hne]
      · simp
    rwa [hleft] at h2
  exact (formalInv_unique_left (by simp [B, dirichletWeights_def]) hAB γ).symm

/-- Counterexample to Example 1.7 (`arXiv:2404.09073v1`): for every $n \ge 1$,
the free holomorphic function $\xi_3(Z) = 1 + \sum_{|\alpha| \ge 1} (|\alpha|+1)^3 Z_\alpha$
satisfies `HasPositiveBoundedWeights` and `IsFreeHolomorphic`, yet is **not** admissible because
the formal inverse coefficients grow exponentially ($|a_k| \ge 3^k$), making the operator norms of
the defect partial sums unbounded. -/
theorem not_isAdmissible_dirichletWeights_three (n : ℕ) [NeZero n] :
    ¬ IsAdmissible (dirichletWeights n 3) := by
  intro hadm
  obtain ⟨hb, -, C, hC⟩ := (isAdmissible_iff (dirichletWeights n 3)).mp hadm
  let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * dirichletThreeInv k
  have hu_step : ∀ k : ℕ, 0 < u k ∧ 3 * u k ≤ u (k + 1) := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp [u, dirichletThreeInv]; norm_num
      | 1 => simp [u, dirichletThreeInv]; norm_num
      | 2 => simp [u, dirichletThreeInv]; norm_num
      | 3 => simp [u, dirichletThreeInv]; norm_num
      | k + 4 =>
        have hprev := ih (k + 3) (by omega)
        have hrec : u (k + 5) = 4 * u (k + 4) - u (k + 3) := by
          dsimp only [u]; rw [dirichletThreeInv]
          have h1 : (-1 : ℝ) ^ (k + 5) = -((-1 : ℝ) ^ (k + 4)) := by rw [pow_succ]; ring
          have h2 : (-1 : ℝ) ^ (k + 5) = (-1 : ℝ) ^ (k + 3) := by
            rw [show k + 5 = (k + 3) + 2 by omega, pow_add]; norm_num
          have ht1 : (-1 : ℝ) ^ (k + 5) * dirichletThreeInv (k + 4) =
              -((-1 : ℝ) ^ (k + 4) * dirichletThreeInv (k + 4)) := by rw [h1]; ring
          have ht2 : (-1 : ℝ) ^ (k + 5) * dirichletThreeInv (k + 3) =
              (-1 : ℝ) ^ (k + 3) * dirichletThreeInv (k + 3) := by rw [h2]
          linarith
        exact ⟨by linarith [hprev.1, hprev.2], by linarith [hprev.1, hprev.2, hrec]⟩
  have hu_pow (k : ℕ) : (3 : ℝ) ^ k ≤ u k := by
    induction k with
    | zero => simp [u, dirichletThreeInv]
    | succ k ih => rw [pow_succ']; linarith [(hu_step k).2]
  have habs_inv (k : ℕ) : (3 : ℝ) ^ k ≤ |dirichletThreeInv k| := by
    have h1 : |dirichletThreeInv k| = |u k| := by simp [u, abs_mul, abs_pow]
    rw [h1, abs_of_pos (hu_step k).1]; exact hu_pow k
  have hlen_pow (m : ℕ) : (FreeMonoid.of (0 : Fin n) ^ m).toList.length = m := by
    induction m with | zero => simp | succ m ih => simp [pow_succ, ih]
  have hlower (k : ℕ) : (3 : ℝ) ^ (k + 1) / (((k : ℝ) + 2) ^ 3) ≤ C := by
    let γ : FreeMonoid (Fin n) := FreeMonoid.of (0 : Fin n) ^ (k + 1)
    have hlen : γ.toList.length = k + 1 := hlen_pow (k + 1)
    have hnorm : ‖defectPartialSum (formalInv (dirichletWeights n 3))
        (weightedLeftCreation (dirichletWeights n 3) hb) k‖ ≤ C := hC ⟨k, rfl⟩
    have heval := (defectPartialSum (formalInv (dirichletWeights n 3))
      (weightedLeftCreation (dirichletWeights n 3) hb) k).le_opNorm (fockBasisVec n γ)
    rw [norm_fockBasisVec, mul_one, defectPartialSum_weightedLeftCreation_apply_basis,
      norm_smul, norm_fockBasisVec, mul_one, Complex.norm_real, Real.norm_eq_abs] at heval
    have hfull := seriesMul_formalInv_left (b := dirichletWeights n 3)
      (by simp [dirichletWeights_def]) γ
    have hγne : γ ≠ 1 := fun h1 ↦ by
      have := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h1
      rw [hlen] at this; simp at this
    rw [seriesMul_def, ite_eq_right hγne, hlen, Finset.sum_range_succ] at hfull
    have hlast : formalInv (dirichletWeights n 3) (FreeMonoid.ofList (γ.toList.take (k + 1))) *
        dirichletWeights n 3 (FreeMonoid.ofList (γ.toList.drop (k + 1))) =
        dirichletThreeInv (k + 1) := by
      rw [← hlen, List.take_length, List.drop_length, FreeMonoid.ofList_toList,
        FreeMonoid.ofList_nil, formalInv_dirichletWeights_three, hlen]
      simp [dirichletWeights_def]
    have hsum_eq : ∑ p ∈ Finset.range (min (k + 1) (γ.toList.length + 1)),
        formalInv (dirichletWeights n 3) (FreeMonoid.ofList (γ.toList.take p)) *
          dirichletWeights n 3 (FreeMonoid.ofList (γ.toList.drop p)) =
        -dirichletThreeInv (k + 1) := by
      rw [hlen, Nat.min_eq_left (Nat.le_succ (k + 1))]; linarith [hfull, hlast]
    have hden_eq : dirichletWeights n 3 γ = ((k : ℝ) + 2) ^ 3 := by
      rw [dirichletWeights_def, hlen, dirichletCoeff_def]
      push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      exact_mod_cast Real.rpow_natCast ((k : ℝ) + 2) 3
    rw [hsum_eq, hden_eq, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) ^ 3)] at heval
    exact (div_le_div_of_nonneg_right (habs_inv (k + 1)) (by positivity)).trans
      (heval.trans hnorm)
  have hdiv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 3 / (3 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 3)).comp
      (tendsto_add_atTop_nat 2)
    have hmul := ht.const_mul (3 : ℝ); rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (3 : ℝ) (k + 1)]
    field_simp
  have hCpos : 0 < max C 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiv ((max C 1)⁻¹) (inv_pos.mpr hCpos)
  have hk := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
  have h1 := (hlower N).trans (le_max_left C 1)
  have h3 : (3 : ℝ) ^ (N + 1) / (((N : ℝ) + 2) ^ 3) *
      ((((N : ℝ) + 2) ^ 3) / (3 : ℝ) ^ (N + 1)) = 1 := by
    have hne1 : (3 : ℝ) ^ (N + 1) ≠ 0 := by positivity
    have hne2 : ((N : ℝ) + 2) ^ 3 ≠ 0 := by positivity
    field_simp
  have h4 : (3 : ℝ) ^ (N + 1) / (((N : ℝ) + 2) ^ 3) *
      ((((N : ℝ) + 2) ^ 3) / (3 : ℝ) ^ (N + 1)) < max C 1 * (max C 1)⁻¹ :=
    calc (3 : ℝ) ^ (N + 1) / (((N : ℝ) + 2) ^ 3) *
          ((((N : ℝ) + 2) ^ 3) / (3 : ℝ) ^ (N + 1))
        ≤ max C 1 * ((((N : ℝ) + 2) ^ 3) / (3 : ℝ) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < max C 1 * (max C 1)⁻¹ := mul_lt_mul_of_pos_left hk hCpos
  rw [h3, mul_inv_cancel₀ hCpos.ne'] at h4
  exact lt_irrefl 1 h4

end ExampleDirichlet

end Papers.arxiv_2404_09073
