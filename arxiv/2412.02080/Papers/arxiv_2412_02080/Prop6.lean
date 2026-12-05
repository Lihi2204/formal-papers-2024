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

public import Papers.arxiv_2412_02080.TwistedReduction

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 6: Twisted Second Moment Bound for $|\mathcal{M}(\chi, k - 1)|^2$

Formalizes Proposition \ref{Prop6} of Peng Gao's preprint `arXiv:2412.02080v1`
(*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*) under standard
Lean axioms:
$$\sum_{\chi \pmod q}^{\star} \left|L(\tfrac{1}{2}, \chi)\, \mathcal{M}(\chi, k - 1)\right|^2
  \ll_k \phi^\star(q) (\log q)^{k^2}$$
for any real $k < 0$ and sufficiently large prime $q$.

The proof splits $\mathcal{M}(\chi, k - 1)$ blockwise into $\mathcal{N}_j(\chi, k - 1)$ and the
barrier terms $\mathcal{Q}_j(\chi, k)$ (`norm_curlyM_sub_sq_le`), expands each subset product
$(S, T)$ across power-moment tails $U \subseteq T$, applies the unconditional twisted second
moment asymptotic (`twisted_second_moment_factored_le`), and bounds the resulting signed
multi-block GCD bilinear forms and logarithmic weights via `TwistedReduction`.

## Main declarations

- `Papers.arxiv_2412_02080.prop6_of_params`: explicit parameter-form of Proposition \ref{Prop6}.
- `Papers.arxiv_2412_02080.prop6`: Proposition \ref{Prop6} of `arXiv:2412.02080v1`.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.4 (`Proof of Proposition \ref{Prop6}`, `\eqref{Nestmation}`):
  `Papers.arxiv_2412_02080.prop6_of_params`, `Papers.arxiv_2412_02080.prop6`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

/-! ### Subset Twisted Second Moment Bound -/

private lemma prop6_subset_bound {k : ℝ} (hk : k < 0) {N M q L : ℕ} [NeZero q]
    (hN : Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1 ≤ N)
    (hM_k : max (200 * (1 + |k|) + 5)
      (max (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr)
        (max (2 * prop6RankinCoeff k * mertensBlockErr)
          (25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3)))) ≤ (10 ^ M : ℝ))
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hq : q.Prime) (hq3 : 3 ≤ q) (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1)
    (hL_def : L = ∏ j ∈ Finset.Icc 1 (Rparam q N M),
      max 1 ((blockSupport (primeSet q N j) (3 * ell q N j)).sup id))
    (hL_rpow : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ))
    (S : Finset ℕ) (hS_mem : S ∈ (Finset.Icc 1 (Rparam q N M)).powerset) :
    let R : ℕ := Rparam q N M
    let C_prod3 : ℝ := Real.exp (3 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
    let C_S : ℝ := Real.exp (Real.exp (2 * (1 + |k|)) +
      max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr))
    let C_log : ℝ :=
      4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) * Real.exp (2 * (1 + |k|)) + 1
    let C_main_fac : ℝ := (1 + |twistedCMain.re|) + 32 * C_log +
      12 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹
    ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
        ‖χ.LFunction (1 / 2)‖ ^ 2 *
          ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
            (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) ≤
      (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
          (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-(ell q N i : ℝ)))) +
        twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
          Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
          (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ)))) := by
  classical
  set R : ℕ := Rparam q N M
  let C_prod3 : ℝ := Real.exp (3 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
  let C_S : ℝ := Real.exp (Real.exp (2 * (1 + |k|)) +
    max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr))
  let C_log : ℝ :=
    4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) * Real.exp (2 * (1 + |k|)) + 1
  let C_main_fac : ℝ := (1 + |twistedCMain.re|) + 32 * C_log +
    12 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹
  have hC_prod3_nn : 0 ≤ C_prod3 := (Real.exp_pos _).le
  have hC_S_nn : 0 ≤ C_S := (Real.exp_pos _).le
  have hC_log_nn : 0 ≤ C_log := by dsimp [C_log]; positivity
  have hN1 : 1 ≤ N := by omega
  have hN5 : Nat.ceil (100 * (12 * (1 + |k|)) ^ 2) + 1 ≤ N := by
    have := Nat.ceil_mono (le_max_left (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k))
    omega
  have hM5 : 100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr ≤ (10 ^ M : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hM_k)
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j := fun j hj ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)).le
  have hanti_strict : StrictAntiOn (ell q N) (Finset.Icc 1 R) := strictAntiOn_ell_of_sq_lt hsq
  have hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j := fun j hj ↦
    two_le_ell_of_one_le hN1 hq3 (Finset.mem_Icc.mp hj).1
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hdisj : (Finset.Icc 1 R : Set ℕ).PairwiseDisjoint (primeSet q N) :=
    primeSet_pairwiseDisjoint (by omega) hanti hR_pos
  have hdisj' : ∀ i ∈ Finset.Icc 1 R, ∀ j ∈ Finset.Icc 1 R, i ≠ j →
      Disjoint (primeSet q N i) (primeSet q N j) := fun i hi j hj hij ↦ hdisj hi hj hij
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq3'
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hlogq_pos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hlogq_gt1
  have hprod_3 : ∏ j ∈ Finset.Icc 1 R, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) ≤ C_prod3 := by
    have h := prod_one_add_exp_neg_le (C := 3) (c := 1 / 2) (by norm_num) (by norm_num) hanti_strict
    refine le_trans (le_of_eq ?_) h
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show -(ell q N j : ℝ) / 2 = -(1 / 2 : ℝ) * (ell q N j : ℝ) by ring]
  have hsum_half : ∑ j ∈ Finset.Icc 1 R, Real.exp (-(ell q N j : ℝ) / 2) ≤
      (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
    have h := sum_exp_neg_mul_ell_le (c := 1 / 2) (by norm_num) hanti_strict
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(ell q N j : ℝ) / 2 = -(1 / 2 : ℝ) * (ell q N j : ℝ) by ring]
  have hblk_bd : ∀ j ∈ Finset.Icc 1 R,
      Real.exp (-(ell q N j : ℝ) / 5) ≤ ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ∧
      ∏ p ∈ primeSet q N j, eulerFactor p (10 * |k - 1|) (ell q N j) ≤ Real.exp (ell q N j : ℝ) ∧
      20 * |k - 1| * Real.exp (20 * |k - 1|) ≤ Real.exp ((ell q N j : ℝ) / 5) ∧
      ∑ p ∈ primeSet q N j, (1 / (p : ℝ)) ≤ (ell q N j : ℝ) / 50 := fun j hj ↦
    eulerFactor_block_bounds hk hq3 hN hM_k hM_bound h1 hcut rfl hanti hR1 hR_pos hj
  have hs_50 : ∀ i ∈ Finset.Icc 1 R,
      ∑ p ∈ primeSet q N i, (1 / (p : ℝ)) ≤ (ell q N i : ℝ) / 50 :=
    fun i hi ↦ (hblk_bd i hi).2.2.2
  have hS_sub : S ⊆ Finset.Icc 1 R := Finset.mem_powerset.mp hS_mem
  set T : Finset ℕ := Finset.Icc 1 R \ S
  have hsplit_χ : ∀ χ : DirichletCharacter ℂ q,
      ‖χ.LFunction (1 / 2)‖ ^ 2 *
          ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)) ≤
        ∑ U ∈ T.powerset,
          ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (‖χ.LFunction (1 / 2)‖ ^ 2 *
            ‖(∏ j ∈ S, curlyN_j q N j χ (k - 1)) *
              ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) := fun χ ↦ by
    have h1' := prod_subset_polyQ_sq_le_sum_powerset' (α := k - 1) hk hge2 S χ
    have h2' := mul_le_mul_of_nonneg_left h1' (sq_nonneg ‖χ.LFunction (1 / 2)‖)
    refine h2'.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ by ring
  have hsum_swap :
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2)‖ ^ 2 *
            ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2)) ≤
        ∑ U ∈ T.powerset,
          ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ‖(∏ j ∈ S, curlyN_j q N j χ (k - 1)) *
                ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
    calc ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2))
        ≤ ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ∑ U ∈ T.powerset,
              ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
              (‖χ.LFunction (1 / 2)‖ ^ 2 *
                ‖(∏ j ∈ S, curlyN_j q N j χ (k - 1)) *
                  ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2) :=
          Finset.sum_le_sum fun χ _ ↦ hsplit_χ χ
      _ = ∑ U ∈ T.powerset,
            ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
              ‖χ.LFunction (1 / 2)‖ ^ 2 *
                ‖(∏ j ∈ S, curlyN_j q N j χ (k - 1)) *
                  ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [← Finset.mul_sum]
  have hU_bound : ∀ U ∈ T.powerset,
      ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
          (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
            (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
        ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2)‖ ^ 2 *
            ‖(∏ j ∈ S, curlyN_j q N j χ (k - 1)) *
              ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i)‖ ^ 2 ≤
        (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
            (∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) +
          twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
            (∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) := by
    intro U hU_mem
    have hU_subT : U ⊆ T := Finset.mem_powerset.mp hU_mem
    have hU_sub : U ⊆ Finset.Icc 1 R := hU_subT.trans Finset.sdiff_subset
    have hdisj_SU : Disjoint S U :=
      Finset.disjoint_left.mpr fun j hjS hjU ↦ (Finset.mem_sdiff.mp (hU_subT hjU)).2 hjS
    let J : Finset ℕ := S ∪ U
    have hJ_sub : J ⊆ Finset.Icc 1 R := Finset.union_subset hS_sub hU_sub
    have hdisj_J : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (primeSet q N i) (primeSet q N j) :=
      fun i hi j hj hij ↦ hdisj' i (hJ_sub hi) j (hJ_sub hj) hij
    let supp : ℕ → Finset ℕ := fun j ↦
      if j ∈ S then blockSupport (primeSet q N j) (ell q N j)
      else powerSupport (primeSet q N j) (3 * ell q N j)
    let c₀ : ℕ → ℕ → ℝ := fun j n ↦
      if j ∈ S then (k - 1) ^ Ω n / (wWeight n : ℝ)
      else ((3 * ell q N j).factorial : ℝ) / (wWeight n : ℝ)
    have hsupp_fact : ∀ j ∈ J, ∀ n ∈ supp j, n ∈ Nat.factoredNumbers (primeSet q N j) := by
      intro j _ n hn; dsimp [supp] at hn; split_ifs at hn
      · exact (mem_blockSupport.mp hn).1
      · exact (mem_powerSupport.mp hn).1
    have hsub_L : factoredProdFinset J (primeSet q N) supp ⊆ Finset.Icc 1 L := fun m hm ↦ by
      have hm_mem := (mem_factoredProdFinset hdisj_J).mp hm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm_mem.1)
      have hm_prod : m = ∏ j ∈ J, blockPart (primeSet q N j) m :=
        (prod_blockPart_eq_self hdisj_J hm_mem.1).symm
      have hm_le_J : m ≤ ∏ j ∈ J, max 1 ((supp j).sup id) := by
        rw [hm_prod]
        exact Finset.prod_le_prod fun j hj ↦
          (Finset.le_sup (f := id) (hm_mem.2 j hj)).trans (le_max_right 1 _)
      have hsupp_le : ∀ j ∈ J, max 1 ((supp j).sup id) ≤
          max 1 ((blockSupport (primeSet q N j) (3 * ell q N j)).sup id) := fun j _ ↦ by
        refine max_le_max le_rfl (Finset.sup_mono ?_)
        dsimp [supp]; split_ifs
        · intro n hn; rw [mem_blockSupport] at hn ⊢
          exact ⟨hn.1, hn.2.trans (by omega)⟩
        · exact powerSupport_subset_blockSupport le_rfl
      have hprod_le_R : ∏ j ∈ J, max 1 ((blockSupport (primeSet q N j) (3 * ell q N j)).sup id) ≤
          L := by
        rw [hL_def]
        exact Finset.prod_le_prod_of_subset_of_one_le hJ_sub fun _ _ _ ↦ le_max_left 1 _
      exact Finset.mem_Icc.mpr ⟨hm_pos, hm_le_J.trans
        ((Finset.prod_le_prod fun j hj ↦ hsupp_le j hj).trans hprod_le_R)⟩
    have htw := twisted_second_moment_factored_le hdisj_J hsupp_fact hq hq3 hL_rpow hsub_L c₀
    have hrew_prod : ∀ χ : DirichletCharacter ℂ q,
        (∏ j ∈ S, curlyN_j q N j χ (k - 1)) * ∏ i ∈ U, polyP q N i χ ^ (3 * ell q N i) =
          ∑ m ∈ factoredProdFinset J (primeSet q N) supp,
            (((∏ j ∈ J, c₀ j (blockPart (primeSet q N j) m)) *
              (m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ m := fun χ ↦
      prod_subset_dirichlet_sum_eq' (k - 1) hS_sub hU_sub hdisj_SU hdisj' χ
    simp_rw [← hrew_prod] at htw
    have hS_base : ∀ j ∈ S,
        (∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂) =
          blockGcdSum (primeSet q N j) (k - 1) (ell q N j) := fun j hj ↦ by
      have hsupp_j : supp j = blockSupport (primeSet q N j) (ell q N j) := ite_eq_left hj
      rw [hsupp_j, blockGcdSum_def]
      refine Finset.sum_congr rfl fun n₁ hn1 ↦ Finset.sum_congr rfl fun n₂ hn2 ↦ ?_
      have hn10 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn1).1
      have hn20 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn2).1
      dsimp [c₀]; rw [ite_eq_left hj, ite_eq_left hj, gcdKernel_def,
        ite_eq_right (not_or.mpr ⟨hn10, hn20⟩), pow_add]; ring
    have hU_base : ∀ i ∈ U,
        (∑ n₁ ∈ supp i, ∑ n₂ ∈ supp i,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ i n₁ * c₀ i n₂) =
          powerGcdSum (primeSet q N i) (3 * ell q N i) := fun i hi ↦ by
      have hiS := Finset.disjoint_right.mp hdisj_SU hi
      have hsupp_i : supp i = powerSupport (primeSet q N i) (3 * ell q N i) := ite_eq_right hiS
      rw [hsupp_i, powerGcdSum_def]
      refine Finset.sum_congr rfl fun n₁ hn1 ↦ Finset.sum_congr rfl fun n₂ hn2 ↦ ?_
      have hn10 := Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn1).1
      have hn20 := Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn2).1
      dsimp [c₀]; rw [ite_eq_right hiS, ite_eq_right hiS, gcdKernel_def,
        ite_eq_right (not_or.mpr ⟨hn10, hn20⟩), one_pow]; ring
    have hS_nn : ∀ j ∈ S,
        0 ≤ blockGcdSum (primeSet q N j) (k - 1) (ell q N j) := fun j _ ↦
      blockGcdSum_nonneg (fun _ hp ↦ prime_of_mem_primeSet hp) (k - 1) (ell q N j)
    have hU_nn : ∀ i ∈ U, 0 ≤ powerGcdSum (primeSet q N i) (3 * ell q N i) := fun i _ ↦ by
      rw [powerGcdSum_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        rw [gcdKernel_def]; split_ifs <;> positivity
    have hS_block : ∀ j ∈ S, blockGcdSum (primeSet q N j) (k - 1) (ell q N j) ≤
        (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) *
          ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) := fun j hj ↦
      blockGcdSum_le (fun _ hp ↦ prime_of_mem_primeSet hp) (k - 1) (ell q N j)
        (hblk_bd j (hS_sub hj)).1 (hblk_bd j (hS_sub hj)).2.1
    have hU_tail : ∀ i ∈ U,
        Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          powerGcdSum (primeSet q N i) (3 * ell q N i) ≤
        Real.exp (-2 * (ell q N i : ℝ)) ∧
        Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
          ∑ n ∈ supp i, (c₀ i n) ^ 2 / (n : ℝ) ≤
        Real.exp (-2 * (ell q N i : ℝ)) := fun i hi ↦ by
      have hiS := Finset.disjoint_right.mp hdisj_SU hi
      have hsupp_i : supp i = powerSupport (primeSet q N i) (3 * ell q N i) := ite_eq_right hiS
      have hc₀_i : ∀ n, (c₀ i n) ^ 2 / (n : ℝ) =
          (((3 * ell q N i).factorial : ℝ) / (wWeight n : ℝ)) ^ 2 / (n : ℝ) := fun n ↦ by
        dsimp [c₀]; rw [ite_eq_right hiS]
      have htail := powerSupport_tail_factor_le hq3 hN5 hM5 hM_bound h1 hcut rfl hanti hR1 hR_pos
        (hU_sub hi)
      rw [hsupp_i]; simp_rw [hc₀_i]
      exact htail
    have hpref_prod_T :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) ≤
        ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) := by
      calc ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            (∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i))
          = (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              ∏ i ∈ U, (Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
                powerGcdSum (primeSet q N i) (3 * ell q N i)) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
        _ ≤ (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              ∏ i ∈ U, Real.exp (-2 * (ell q N i : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun i hi ↦ mul_nonneg (by positivity) (hU_nn i hi))
                fun i hi ↦ (hU_tail i hi).1)
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        _ = ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) := Finset.prod_sdiff hU_subT
    have hS_euler : ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) ≤
        C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
          ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50) :=
      prod_eulerFactor_subset_le hk hq3 hN1 hM_bound h1 hcut rfl hanti hR1 hR_pos hdisj hge2
        hs_50 S hS_sub
    have hS_prod_block :
        (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
        C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
          ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50) := by
      have heq_B : (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) =
          ∏ j ∈ S, blockGcdSum (primeSet q N j) (k - 1) (ell q N j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hS_base j hj, abs_of_nonneg (hS_nn j hj)]
      have hpref3_S : ∏ j ∈ S, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) ≤ C_prod3 := by
        calc ∏ j ∈ S, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))
            ≤ (∏ j ∈ Finset.Icc 1 R \ S, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))) *
                ∏ j ∈ S, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) :=
              le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (Finset.prod_const_one.symm.le.trans (Finset.prod_le_prod₀
                  (fun _ _ ↦ zero_le_one) fun j _ ↦ by
                  linarith [Real.exp_pos (-(ell q N j : ℝ) / 2)]))
          _ = ∏ j ∈ Finset.Icc 1 R, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) :=
              Finset.prod_sdiff hS_sub
          _ ≤ C_prod3 := hprod_3
      rw [heq_B]
      calc ∏ j ∈ S, blockGcdSum (primeSet q N j) (k - 1) (ell q N j)
          ≤ ∏ j ∈ S, ((1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) *
              ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) :=
            Finset.prod_le_prod₀ hS_nn hS_block
        _ = (∏ j ∈ S, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))) *
              ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) :=
            Finset.prod_mul_distrib
        _ ≤ C_prod3 * (C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
              ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) :=
            mul_le_mul hpref3_S hS_euler
              (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun p hp ↦
                eulerFactor_nonneg (prime_of_mem_primeSet hp) _ _) hC_prod3_nn
        _ = C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
              ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50) := by ring
    have hT_combine :
        (∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) *
          (∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) ≤
        ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (ell q N i : ℝ) by positivity])
    have hJ_split : ∀ g : ℕ → ℝ,
        ∏ j ∈ J, g j = (∏ j ∈ S, g j) * ∏ i ∈ U, g i := fun g ↦
      Finset.prod_union hdisj_SU
    have hbase_SU :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
        C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
          ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      rw [hJ_split]
      have hU_abs : (∏ i ∈ U, |∑ n₁ ∈ supp i, ∑ n₂ ∈ supp i,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ i n₁ * c₀ i n₂|) =
          ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hU_base i hi, abs_of_nonneg (hU_nn i hi)]
      rw [hU_abs]
      calc ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            ((∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
              (∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)))
          = (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
              (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                (∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i))) := by ring
        _ ≤ (C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) *
              (∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) :=
            mul_le_mul hS_prod_block hpref_prod_T
              (mul_nonneg (by positivity) (Finset.prod_nonneg hU_nn))
              (mul_nonneg (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn)
                (Real.rpow_nonneg hlogq_pos.le _)) (by positivity))
        _ = C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
              ((∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) *
                (∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50))) := by ring
        _ ≤ C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
              ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) :=
            mul_le_mul_of_nonneg_left hT_combine
              (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn) (Real.rpow_nonneg hlogq_pos.le _))
    have hS_log_both : ∀ j₀ ∈ S,
        (|∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
            Real.log (n₁.gcd n₂ : ℝ)| +
         |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
          ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
            Real.log (n₁ : ℝ)|) *
          ∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| ≤
        2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
          C_prod3 * (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) := by
      intro j₀ hj₀
      have hsupp_j₀ : supp j₀ = blockSupport (primeSet q N j₀) (ell q N j₀) := ite_eq_left hj₀
      have hgcd_eq :
          ∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ) =
          blockGcdLogGcdSum (primeSet q N j₀) (k - 1) (ell q N j₀) := by
        rw [hsupp_j₀, blockGcdLogGcdSum_def]
        refine Finset.sum_congr rfl fun n₁ hn1 ↦ Finset.sum_congr rfl fun n₂ hn2 ↦ ?_
        have hn10 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn1).1
        have hn20 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn2).1
        dsimp [c₀]; rw [ite_eq_left hj₀, ite_eq_left hj₀, gcdKernel_def,
          ite_eq_right (not_or.mpr ⟨hn10, hn20⟩), pow_add]; ring
      have hnum_eq :
          ∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ) =
          blockGcdLogNumSum (primeSet q N j₀) (k - 1) (ell q N j₀) := by
        rw [hsupp_j₀, blockGcdLogNumSum_def]
        refine Finset.sum_congr rfl fun n₁ hn1 ↦ Finset.sum_congr rfl fun n₂ hn2 ↦ ?_
        have hn10 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn1).1
        have hn20 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn2).1
        dsimp [c₀]; rw [ite_eq_left hj₀, ite_eq_left hj₀, gcdKernel_def,
          ite_eq_right (not_or.mpr ⟨hn10, hn20⟩), pow_add]; ring
      have hP_j₀ : ∀ p ∈ primeSet q N j₀, p.Prime ∧ 3 ≤ p := fun p hp ↦
        ⟨prime_of_mem_primeSet hp,
          two_lt_of_mem_primeSet (hS_sub hj₀) hp (by omega) hanti hR_pos hcut⟩
      have habs_km1 : |k - 1| = 1 + |k| := by
        rw [abs_of_neg (by linarith : k - 1 < 0), abs_of_neg hk]; ring
      have hj0_gt : (10 ^ M : ℝ) < (ell q N j₀ : ℝ) := by
        exact_mod_cast pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (hS_sub hj₀)
      have hM1 : (200 * (1 + |k|) + 5 : ℝ) ≤ (10 ^ M : ℝ) := le_trans (le_max_left _ _) hM_k
      have hℓ10 : 10 * |k - 1| / 3 ≤ (ell q N j₀ : ℝ) := by
        rw [habs_km1]; linarith [abs_nonneg k]
      have hℓ1 : |k - 1| / 3 + 1 ≤ (ell q N j₀ : ℝ) := by
        rw [habs_km1]; linarith [abs_nonneg k]
      have hlog_bd := abs_blockGcdLog_le hP_j₀ (by linarith : k - 1 ≤ 0) hℓ10 hℓ1
        (hblk_bd j₀ (hS_sub hj₀)).1 (hblk_bd j₀ (hS_sub hj₀)).2.1
        (hblk_bd j₀ (hS_sub hj₀)).2.2.1
      rw [habs_km1] at hlog_bd
      have hsum_bd : |blockGcdLogGcdSum (primeSet q N j₀) (k - 1) (ell q N j₀)| +
          |blockGcdLogNumSum (primeSet q N j₀) (k - 1) (ell q N j₀)| ≤
          2 * (C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
            ∏ p ∈ primeSet q N j₀, eulerFactor p (k - 1) (ell q N j₀)) := by
        change |blockGcdLogNumSum (primeSet q N j₀) (k - 1) (ell q N j₀)| ≤
            C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
              ∏ p ∈ primeSet q N j₀, eulerFactor p (k - 1) (ell q N j₀) ∧
          |blockGcdLogGcdSum (primeSet q N j₀) (k - 1) (ell q N j₀)| ≤
            C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
              ∏ p ∈ primeSet q N j₀, eulerFactor p (k - 1) (ell q N j₀) at hlog_bd
        linarith [hlog_bd.1, hlog_bd.2]
      have hrest_bd :
          ∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| ≤
          C_prod3 * ∏ j ∈ S.erase j₀,
            ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) := by
        have h1' : ∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| =
            ∏ j ∈ S.erase j₀, blockGcdSum (primeSet q N j) (k - 1) (ell q N j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjS := Finset.mem_of_mem_erase hj
          rw [hS_base j hjS, abs_of_nonneg (hS_nn j hjS)]
        rw [h1']
        calc ∏ j ∈ S.erase j₀, blockGcdSum (primeSet q N j) (k - 1) (ell q N j)
            ≤ ∏ j ∈ S.erase j₀, ((1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) *
                ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) :=
              Finset.prod_le_prod₀ (fun j hj ↦ hS_nn j (Finset.mem_of_mem_erase hj))
                fun j hj ↦ hS_block j (Finset.mem_of_mem_erase hj)
          _ = (∏ j ∈ S.erase j₀, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))) *
                ∏ j ∈ S.erase j₀, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) :=
              Finset.prod_mul_distrib
          _ ≤ C_prod3 * ∏ j ∈ S.erase j₀,
                ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) :=
              mul_le_mul_of_nonneg_right
                (calc ∏ j ∈ S.erase j₀, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))
                    ≤ (∏ j ∈ Finset.Icc 1 R \ S.erase j₀,
                          (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2))) *
                        ∏ j ∈ S.erase j₀, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) :=
                      le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
                        (Finset.prod_const_one.symm.le.trans (Finset.prod_le_prod₀
                          (fun _ _ ↦ zero_le_one) fun j _ ↦ by
                          linarith [Real.exp_pos (-(ell q N j : ℝ) / 2)]))
                  _ = ∏ j ∈ Finset.Icc 1 R, (1 + 3 * Real.exp (-(ell q N j : ℝ) / 2)) :=
                      Finset.prod_sdiff ((Finset.erase_subset j₀ S).trans hS_sub)
                  _ ≤ C_prod3 := hprod_3)
                (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun p hp ↦
                  eulerFactor_nonneg (prime_of_mem_primeSet hp) _ _)
      rw [hgcd_eq, hnum_eq]
      have hprod_erase :=
        (Finset.mul_prod_erase S (fun j ↦ ∏ p ∈ primeSet q N j,
          eulerFactor p (k - 1) (ell q N j)) hj₀).symm
      calc (|blockGcdLogGcdSum (primeSet q N j₀) (k - 1) (ell q N j₀)| +
              |blockGcdLogNumSum (primeSet q N j₀) (k - 1) (ell q N j₀)|) *
            ∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|
          ≤ (2 * (C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
              ∏ p ∈ primeSet q N j₀, eulerFactor p (k - 1) (ell q N j₀))) *
              (C_prod3 * ∏ j ∈ S.erase j₀,
                ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) :=
            mul_le_mul hsum_bd hrest_bd (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by
              refine mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC_log_nn
                (Finset.sum_nonneg fun p hp ↦ div_nonneg (Real.log_nonneg (by
                  exact_mod_cast (prime_of_mem_primeSet hp).one_le)) (Nat.cast_nonneg _)))
                (Finset.prod_nonneg fun p hp ↦
                  eulerFactor_nonneg (prime_of_mem_primeSet hp) _ _)))
        _ = 2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) * C_prod3 *
              ((∏ p ∈ primeSet q N j₀, eulerFactor p (k - 1) (ell q N j₀)) *
                ∏ j ∈ S.erase j₀, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) := by
            ring
        _ = 2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) * C_prod3 *
              ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j) := by
            rw [← hprod_erase]
    have hU_log_le : ∀ j₀ ∈ U, ∀ n₁ ∈ supp j₀, ∀ n₂ ∈ supp j₀,
        Real.log (n₁.gcd n₂ : ℝ) ≤ 3 * Real.log (q : ℝ) ∧
        Real.log (n₁ : ℝ) ≤ 3 * Real.log (q : ℝ) := fun j₀ hj₀ n₁ hn1 _ _ ↦ by
      have hj0_S := Finset.disjoint_right.mp hdisj_SU hj₀
      rw [show supp j₀ = powerSupport (primeSet q N j₀) (3 * ell q N j₀) from
        ite_eq_right hj0_S] at hn1
      exact powerSupport_log_le (by omega) hanti hR_pos hcut (hU_sub hj₀) hn1
    have hS_er_J : ∀ j₀ ∈ S, J.erase j₀ = (S.erase j₀) ∪ U := fun j₀ hj₀ ↦ by
      ext j; simp only [J, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hjS | hjU⟩
        · exact Or.inl ⟨hne, hjS⟩
        · exact Or.inr hjU
      · rintro (⟨hne, hjS⟩ | hjU)
        · exact ⟨hne, Or.inl hjS⟩
        · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj_SU (h ▸ hj₀) hjU, Or.inr hjU⟩
    have hU_er_J : ∀ j₀ ∈ U, J.erase j₀ = S ∪ (U.erase j₀) := fun j₀ hj₀ ↦ by
      ext j; simp only [J, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hjS | hjU⟩
        · exact Or.inl hjS
        · exact Or.inr ⟨hne, hjU⟩
      · rintro (hjS | ⟨hne, hjU⟩)
        · exact ⟨fun h ↦ Finset.disjoint_right.mp hdisj_SU (h ▸ hj₀) hjS, Or.inl hjS⟩
        · exact ⟨hne, Or.inr hjU⟩
    have hsum_S_part :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (∑ j₀ ∈ S,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          ∑ j₀ ∈ S,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
        C_prod3 * C_S * (16 * C_log) * Real.log (q : ℝ) ^ (k ^ 2) *
          ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      have hS_each : ∀ j₀ ∈ S,
          (|∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
          2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) * C_prod3 *
            (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
            ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := fun j₀ hj₀ ↦ by
        have hdisj_er : Disjoint (S.erase j₀) U :=
          hdisj_SU.mono_left (Finset.erase_subset j₀ S)
        have hprod_er : ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| =
            (∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
            ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := by
          rw [hS_er_J j₀ hj₀, Finset.prod_union hdisj_er]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [hU_base i hi, abs_of_nonneg (hU_nn i hi)]
        rw [hprod_er]
        have hU_nn_p : 0 ≤ ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) :=
          Finset.prod_nonneg hU_nn
        calc _ = ((|∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                    Real.log (n₁.gcd n₂ : ℝ)| +
                |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                    Real.log (n₁ : ℝ)|) *
                ∏ j ∈ S.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := by ring
          _ ≤ (2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) * C_prod3 *
                ∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) :=
              mul_le_mul_of_nonneg_right (hS_log_both j₀ hj₀) hU_nn_p
          _ = _ := by ring
      have hlog_sum := sum_biUnion_primeSet_log_div_le hq3 hR1 hanti hR_pos hcut hdisj S hS_sub
      have hsum_add_le :
          ∑ j₀ ∈ S, (|∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
          16 * C_log * Real.log (q : ℝ) * C_prod3 *
            (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
            ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := by
        calc ∑ j₀ ∈ S, _
            ≤ ∑ j₀ ∈ S, 2 * C_log * (∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ)) *
                C_prod3 * (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) :=
              Finset.sum_le_sum hS_each
          _ = (2 * C_log * C_prod3 *
                (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) *
                ∑ j₀ ∈ S, ∑ p ∈ primeSet q N j₀, Real.log (p : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (2 * C_log * C_prod3 *
                (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) *
                (8 * Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_sum (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                hC_prod3_nn) (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun p hp ↦
                  eulerFactor_nonneg (prime_of_mem_primeSet hp) _ _))
                (Finset.prod_nonneg hU_nn))
          _ = _ := by ring
      rw [← Finset.sum_add_distrib]
      calc ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            ∑ j₀ ∈ S, _
          ≤ ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
              (16 * C_log * Real.log (q : ℝ) * C_prod3 *
                (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) :=
            mul_le_mul_of_nonneg_left hsum_add_le (by positivity)
        _ = 16 * C_log * Real.log (q : ℝ) * C_prod3 *
              (∏ j ∈ S, ∏ p ∈ primeSet q N j, eulerFactor p (k - 1) (ell q N j)) *
              (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) := by ring
        _ ≤ 16 * C_log * Real.log (q : ℝ) * C_prod3 *
              (C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) *
              ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hS_euler (by positivity))
              hpref_prod_T
              (mul_nonneg (by positivity) (Finset.prod_nonneg hU_nn))
              (mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg hC_S_nn (Real.rpow_nonneg hlogq_pos.le _)) (by positivity)))
        _ = C_prod3 * C_S * (16 * C_log) * (Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ)) *
              ((∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) *
                ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) := by ring
        _ ≤ C_prod3 * C_S * (16 * C_log) * Real.log (q : ℝ) ^ (k ^ 2) *
              ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
            have hrpow_mul : Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ) =
                Real.log (q : ℝ) ^ (k ^ 2) := by
              conv_lhs => rhs; rw [← Real.rpow_one (Real.log (q : ℝ))]
              rw [← Real.rpow_add hlogq_pos]; ring_nf
            rw [hrpow_mul]
            exact mul_le_mul_of_nonneg_left hT_combine
              (mul_nonneg (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn) (mul_nonneg (by norm_num)
                hC_log_nn)) (Real.rpow_nonneg hlogq_pos.le _))
    have hsum_U_part :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (∑ j₀ ∈ U,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          ∑ j₀ ∈ U,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
        C_prod3 * C_S * (6 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) *
          Real.log (q : ℝ) ^ (k ^ 2) * ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      have hU_each : ∀ j₀ ∈ U,
          (|∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
          (6 * Real.log (q : ℝ)) *
            (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
            ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := fun j₀ hj₀ ↦ by
        have hj₀S := Finset.disjoint_right.mp hdisj_SU hj₀
        have hsupp_j₀ : supp j₀ = powerSupport (primeSet q N j₀) (3 * ell q N j₀) :=
          ite_eq_right hj₀S
        have hterm_nn : ∀ n₁ ∈ supp j₀, ∀ n₂ ∈ supp j₀,
            0 ≤ ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ := by
          intro n₁ hn1 n₂ hn2; simp only [c₀, ite_eq_right hj₀S]; positivity
        have hgcd_log :
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁.gcd n₂ : ℝ)| ≤
            3 * Real.log (q : ℝ) * powerGcdSum (primeSet q N j₀) (3 * ell q N j₀) := by
          have hnn_sum : 0 ≤ ∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁.gcd n₂ : ℝ) :=
            Finset.sum_nonneg fun n₁ hn1 ↦ Finset.sum_nonneg fun n₂ hn2 ↦ by
              refine mul_nonneg (hterm_nn n₁ hn1 n₂ hn2) ?_
              rw [hsupp_j₀] at hn1
              have hge1 : 1 ≤ n₁.gcd n₂ := Nat.gcd_pos_of_pos_left n₂
                (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers
                  (mem_powerSupport.mp hn1).1))
              exact Real.log_nonneg (by exact_mod_cast hge1)
          rw [abs_of_nonneg hnn_sum, ← hU_base j₀ hj₀, Finset.mul_sum]
          refine Finset.sum_le_sum fun n₁ hn1 ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n₂ hn2 ↦ ?_
          have hle := (hU_log_le j₀ hj₀ n₁ hn1 n₂ hn2).1
          calc ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                  Real.log (n₁.gcd n₂ : ℝ)
              ≤ ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                  (3 * Real.log (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (hterm_nn n₁ hn1 n₂ hn2)
            _ = _ := by ring
        have hnum_log :
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁ : ℝ)| ≤
            3 * Real.log (q : ℝ) * powerGcdSum (primeSet q N j₀) (3 * ell q N j₀) := by
          have hnn_sum : 0 ≤ ∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁ : ℝ) :=
            Finset.sum_nonneg fun n₁ hn1 ↦ Finset.sum_nonneg fun n₂ hn2 ↦ by
              refine mul_nonneg (hterm_nn n₁ hn1 n₂ hn2) ?_
              rw [hsupp_j₀] at hn1
              have hge1 : 1 ≤ n₁ := Nat.pos_of_ne_zero
                (Nat.ne_zero_of_mem_factoredNumbers (mem_powerSupport.mp hn1).1)
              exact Real.log_nonneg (by exact_mod_cast hge1)
          rw [abs_of_nonneg hnn_sum, ← hU_base j₀ hj₀, Finset.mul_sum]
          refine Finset.sum_le_sum fun n₁ hn1 ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n₂ hn2 ↦ ?_
          have hle := (hU_log_le j₀ hj₀ n₁ hn1 n₂ hn2).2
          calc ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                  Real.log (n₁ : ℝ)
              ≤ ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                  (3 * Real.log (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (hterm_nn n₁ hn1 n₂ hn2)
            _ = _ := by ring
        have hdisj_er : Disjoint S (U.erase j₀) :=
          hdisj_SU.mono_right (Finset.erase_subset j₀ U)
        have hprod_er : ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| =
            (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
            ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i) := by
          rw [hU_er_J j₀ hj₀, Finset.prod_union hdisj_er]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [hU_base i (Finset.mem_of_mem_erase hi),
            abs_of_nonneg (hU_nn i (Finset.mem_of_mem_erase hi))]
        have hprod_U_er :=
          (Finset.mul_prod_erase U (fun i ↦ powerGcdSum (primeSet q N i) (3 * ell q N i))
            hj₀).symm
        rw [hprod_er]
        have hprod_S_nn : 0 ≤ ∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| :=
          Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        have hprod_Ue_nn : 0 ≤ ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i) :=
          Finset.prod_nonneg fun i hi ↦ hU_nn i (Finset.mem_of_mem_erase hi)
        calc |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                    Real.log (n₁.gcd n₂ : ℝ)| *
                ((∏ j ∈ S, _) * ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i)) +
              |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                    Real.log (n₁ : ℝ)| *
                ((∏ j ∈ S, _) * ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i))
            ≤ (3 * Real.log (q : ℝ) * powerGcdSum (primeSet q N j₀) (3 * ell q N j₀)) *
                ((∏ j ∈ S, _) * ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i)) +
              (3 * Real.log (q : ℝ) * powerGcdSum (primeSet q N j₀) (3 * ell q N j₀)) *
                ((∏ j ∈ S, _) * ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i)) :=
              add_le_add (mul_le_mul_of_nonneg_right hgcd_log (mul_nonneg hprod_S_nn hprod_Ue_nn))
                (mul_le_mul_of_nonneg_right hnum_log (mul_nonneg hprod_S_nn hprod_Ue_nn))
          _ = (6 * Real.log (q : ℝ) * ∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                (powerGcdSum (primeSet q N j₀) (3 * ell q N j₀) *
                  ∏ i ∈ U.erase j₀, powerGcdSum (primeSet q N i) (3 * ell q N i)) := by ring
          _ = (6 * Real.log (q : ℝ) * ∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) := by rw [← hprod_U_er]
      have hT_split_32 :
          (∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) *
            (∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) ≤
          ∏ i ∈ T, (Real.exp (-(ell q N i : ℝ)) * Real.exp (-(ell q N i : ℝ) / 2)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (ell q N i : ℝ) by positivity])
      have hT_half : ∀ j₀ ∈ U,
          ∏ i ∈ T, (Real.exp (-(ell q N i : ℝ)) * Real.exp (-(ell q N i : ℝ) / 2)) ≤
            Real.exp (-(ell q N j₀ : ℝ) / 2) * ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
        intro j₀ hj₀
        rw [Finset.prod_mul_distrib, mul_comm (∏ i ∈ T, Real.exp (-(ell q N i : ℝ)))]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        have hj₀T := hU_subT hj₀
        calc ∏ i ∈ T, Real.exp (-(ell q N i : ℝ) / 2)
            = Real.exp (-(ell q N j₀ : ℝ) / 2) *
                ∏ i ∈ T.erase j₀, Real.exp (-(ell q N i : ℝ) / 2) :=
              (Finset.mul_prod_erase T (fun i ↦ Real.exp (-(ell q N i : ℝ) / 2)) hj₀T).symm
          _ ≤ Real.exp (-(ell q N j₀ : ℝ) / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              refine (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_).trans_eq
                Finset.prod_const_one
              exact Real.exp_le_one_iff.mpr
                (by linarith [show (0 : ℝ) ≤ (ell q N i : ℝ) by positivity])
          _ = Real.exp (-(ell q N j₀ : ℝ) / 2) := mul_one _
      have hU_sum_exp : ∑ j₀ ∈ U, Real.exp (-(ell q N j₀ : ℝ) / 2) ≤
          (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ ↦
          (Real.exp_pos _).le).trans hsum_half
      rw [← Finset.sum_add_distrib]
      calc ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            ∑ j₀ ∈ U, _
          ≤ ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
              ∑ j₀ ∈ U, (6 * Real.log (q : ℝ)) *
                (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hU_each) (by positivity)
        _ = ∑ j₀ ∈ U, (6 * Real.log (q : ℝ)) *
              (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                  (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                    (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                ((∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                  ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j₀ ∈ U, (6 * Real.log (q : ℝ)) *
              (C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                ((∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) *
                  ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50))) := by
            refine Finset.sum_le_sum fun j₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                    (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                      (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                  ((∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                    ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                    ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i))
                = (∏ j ∈ S, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                      ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) *
                    (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                      (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                        (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                      ∏ i ∈ U, powerGcdSum (primeSet q N i) (3 * ell q N i)) := by ring
              _ ≤ (C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                      ∏ i ∈ T, Real.exp ((ell q N i : ℝ) / 50)) *
                    ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) :=
                  mul_le_mul hS_prod_block hpref_prod_T
                    (mul_nonneg (by positivity) (Finset.prod_nonneg hU_nn))
                    (mul_nonneg (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn)
                      (Real.rpow_nonneg hlogq_pos.le _)) (by positivity))
              _ = _ := by ring
        _ ≤ ∑ j₀ ∈ U, (6 * Real.log (q : ℝ)) *
              (C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                (Real.exp (-(ell q N j₀ : ℝ) / 2) *
                  ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)))) := by
            refine Finset.sum_le_sum fun j₀ hj₀ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hT_split_32.trans (hT_half j₀ hj₀))
                (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn)
                  (Real.rpow_nonneg hlogq_pos.le _))) (by positivity)
        _ = C_prod3 * C_S * (6 * (Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ))) *
              (∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) *
              ∑ j₀ ∈ U, Real.exp (-(ell q N j₀ : ℝ) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ C_prod3 * C_S * (6 * Real.log (q : ℝ) ^ (k ^ 2)) *
              (∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) *
              (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
            have hrpow_mul : Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ) =
                Real.log (q : ℝ) ^ (k ^ 2) := by
              conv_lhs => rhs; rw [← Real.rpow_one (Real.log (q : ℝ))]
              rw [← Real.rpow_add hlogq_pos]; ring_nf
            rw [hrpow_mul]
            exact mul_le_mul_of_nonneg_left hU_sum_exp (by
              refine mul_nonneg (mul_nonneg (mul_nonneg hC_prod3_nn hC_S_nn)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hlogq_pos.le _)))
                (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        _ = _ := by ring
    have hlog_piece :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (∑ j₀ ∈ J,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
          ∑ j₀ ∈ J,
            |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
        C_prod3 * C_S * (16 * C_log + 6 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) *
          Real.log (q : ℝ) ^ (k ^ 2) * ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      have hsplit1 : ∑ j₀ ∈ J, |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁.gcd n₂ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| =
          (∑ j₀ ∈ S, _) + ∑ j₀ ∈ U, _ := Finset.sum_union hdisj_SU
      have hsplit2 : ∑ j₀ ∈ J, |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
            ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
              Real.log (n₁ : ℝ)| *
            ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
              ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| =
          (∑ j₀ ∈ S, _) + ∑ j₀ ∈ U, _ := Finset.sum_union hdisj_SU
      rw [hsplit1, hsplit2]
      convert add_le_add hsum_S_part hsum_U_part using 1 <;> ring
    have hlog_cm_le : |Real.log (q : ℝ) + twistedCMain.re| ≤
        (1 + |twistedCMain.re|) * Real.log (q : ℝ) := by
      calc |Real.log (q : ℝ) + twistedCMain.re|
          ≤ |Real.log (q : ℝ)| + |twistedCMain.re| := abs_add_le _ _
        _ = Real.log (q : ℝ) + |twistedCMain.re| := by rw [abs_of_pos hlogq_pos]
        _ ≤ Real.log (q : ℝ) + |twistedCMain.re| * Real.log (q : ℝ) := by
            gcongr; exact le_mul_of_one_le_right (abs_nonneg _) hlogq_gt1.le
        _ = (1 + |twistedCMain.re|) * Real.log (q : ℝ) := by ring
    have hmain_U :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          ((q.totient : ℝ) *
            (|Real.log (q : ℝ) + twistedCMain.re| *
              ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
             2 * ∑ j₀ ∈ J,
               |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                 ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                   Real.log (n₁.gcd n₂ : ℝ)| *
               ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                 ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂| +
             2 * ∑ j₀ ∈ J,
               |∑ n₁ ∈ supp j₀, ∑ n₂ ∈ supp j₀,
                 ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j₀ n₁ * c₀ j₀ n₂ *
                   Real.log (n₁ : ℝ)| *
               ∏ j ∈ J.erase j₀, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                 ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|)) ≤
        (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
          ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
      have ht1 :
          ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            (|Real.log (q : ℝ) + twistedCMain.re| *
              ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) ≤
          C_prod3 * C_S * (1 + |twistedCMain.re|) * Real.log (q : ℝ) ^ (k ^ 2) *
            ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by
        calc _ = |Real.log (q : ℝ) + twistedCMain.re| *
                (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                  (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                    (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                  ∏ j ∈ J, |∑ n₁ ∈ supp j, ∑ n₂ ∈ supp j,
                    ((n₁.gcd n₂ : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * c₀ j n₁ * c₀ j n₂|) := by ring
          _ ≤ ((1 + |twistedCMain.re|) * Real.log (q : ℝ)) *
                (C_prod3 * C_S * Real.log (q : ℝ) ^ (k ^ 2 - 1) *
                  ∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) :=
              mul_le_mul hlog_cm_le hbase_SU (by positivity) (by positivity)
          _ = C_prod3 * C_S * (1 + |twistedCMain.re|) *
                (Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ)) *
                ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) := by ring
          _ = _ := by
              have hrpow_mul : Real.log (q : ℝ) ^ (k ^ 2 - 1) * Real.log (q : ℝ) =
                  Real.log (q : ℝ) ^ (k ^ 2) := by
                conv_lhs => rhs; rw [← Real.rpow_one (Real.log (q : ℝ))]
                rw [← Real.rpow_add hlogq_pos]; ring_nf
              rw [hrpow_mul]
      calc _ = (q.totient : ℝ) *
              (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                (|Real.log (q : ℝ) + twistedCMain.re| * ∏ j ∈ J, _ ) +
              2 * (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                  (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                    (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                (∑ j₀ ∈ J, _ + ∑ j₀ ∈ J, _))) := by ring
        _ ≤ (q.totient : ℝ) *
              (C_prod3 * C_S * (1 + |twistedCMain.re|) * Real.log (q : ℝ) ^ (k ^ 2) *
                  ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)) +
                2 * (C_prod3 * C_S * (16 * C_log + 6 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) *
                  Real.log (q : ℝ) ^ (k ^ 2) * ∏ i ∈ T, Real.exp (-(ell q N i : ℝ)))) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 (mul_le_mul_of_nonneg_left hlog_piece
              (by norm_num))) (Nat.cast_nonneg _)
        _ = _ := by dsimp [C_main_fac]; ring
    have hdiag_U :
        ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
            (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
              (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
          (twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            ∏ j ∈ J, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ)) ≤
        twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
          Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
          ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) := by
      rw [hJ_split (fun j ↦ ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ))]
      have hS_diag : ∏ j ∈ S, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) ≤
          Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) := by
        have heq_diag : ∀ j ∈ S, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ) =
            ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight ((k - 1) ^ 2) n :=
          fun j hj ↦ by
            dsimp [supp]
            rw [ite_eq_left hj]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn0 := Nat.ne_zero_of_mem_factoredNumbers (mem_blockSupport.mp hn).1
            dsimp [c₀]; rw [ite_eq_left hj, diagWeight_def, ite_eq_right hn0, div_pow, ← pow_mul,
              mul_comm (Ω n) 2, pow_mul]; ring
        rw [Finset.prod_congr rfl heq_diag]
        have hblock_d : ∀ j ∈ S,
            ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight ((k - 1) ^ 2) n ≤
              Real.exp ((k - 1) ^ 2 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := fun j _ ↦
          (sum_blockSupport_diagWeight_le (fun _ hp ↦ prime_of_mem_primeSet hp) (sq_nonneg _)
            (ell q N j)).1.trans (sum_blockSupport_diagWeight_le
              (fun _ hp ↦ prime_of_mem_primeSet hp) (sq_nonneg _) (ell q N j)).2
        have hmert := sum_biUnion_primeSet_one_div_le hR1 hq3 hanti hR_pos hcut
        have hrpow_log : Real.exp ((k - 1) ^ 2 * Real.log (Real.log (q : ℝ))) =
            Real.log (q : ℝ) ^ ((k - 1) ^ 2) := by
          rw [Real.rpow_def_of_pos hlogq_pos, mul_comm]
        calc ∏ j ∈ S, ∑ n ∈ blockSupport (primeSet q N j) (ell q N j), diagWeight ((k - 1) ^ 2) n
            ≤ ∏ j ∈ S, Real.exp ((k - 1) ^ 2 * ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                diagWeight_nonneg (sq_nonneg _) _) hblock_d
          _ = Real.exp ((k - 1) ^ 2 * ∑ j ∈ S, ∑ p ∈ primeSet q N j, (1 / (p : ℝ))) := by
              rw [← Real.exp_sum, ← Finset.mul_sum]
          _ ≤ Real.exp ((k - 1) ^ 2 * ∑ j ∈ Finset.Icc 1 R, ∑ p ∈ primeSet q N j,
                (1 / (p : ℝ))) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
          _ ≤ Real.exp ((k - 1) ^ 2 * (Real.log (Real.log (q : ℝ)) + mertensBlockErr)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmert (sq_nonneg _))
          _ = Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) := by
              rw [mul_add, Real.exp_add, hrpow_log]; ring
      have hU_diag_prod :
          ((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
              (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
            (∏ i ∈ U, ∑ n ∈ supp i, (c₀ i n) ^ 2 / (n : ℝ)) ≤
          ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) := by
        calc _ = (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                ∏ i ∈ U, (Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i) *
                  ∑ n ∈ supp i, (c₀ i n) ^ 2 / (n : ℝ)) := by
              rw [mul_assoc, ← Finset.prod_mul_distrib]
          _ ≤ (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                ∏ i ∈ U, Real.exp (-2 * (ell q N i : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.prod_le_prod₀
                  (fun i hi ↦ mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ ↦ by positivity))
                  fun i hi ↦ (hU_tail i hi).2)
                (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          _ = ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) := Finset.prod_sdiff hU_subT
      have hCtw_pos := twistedErrConst_pos_and_spec.1
      calc _ = (twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ)) *
              (∏ j ∈ S, ∑ n ∈ supp j, (c₀ j n) ^ 2 / (n : ℝ)) *
              (((∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
                (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
                  (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i))) *
                ∏ i ∈ U, ∑ n ∈ supp i, (c₀ i n) ^ 2 / (n : ℝ)) := by ring
        _ ≤ (twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ)) *
              (Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2)) *
              ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hS_diag (by positivity))
              hU_diag_prod
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                by positivity))
              (by positivity)
        _ = _ := by ring
    have htw_mul := mul_le_mul_of_nonneg_left htw (by positivity :
      0 ≤ (∏ j ∈ T \ U, Real.exp (-2 * (ell q N j : ℝ))) *
        (∏ i ∈ U, Real.exp (2 * (ell q N i : ℝ)) *
          (12 * (1 + |k|) / (ell q N i : ℝ)) ^ (6 * ell q N i)))
    exact htw_mul.trans ((mul_add _ _ _).le.trans (add_le_add hmain_U hdiag_U))
  calc ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2)‖ ^ 2 *
            ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) * (∏ i ∈ T, ‖polyQ q N i R k χ‖ ^ 2))
      ≤ ∑ U ∈ T.powerset,
          ((q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
              (∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) +
            twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
              Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
              (∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ)))) :=
        hsum_swap.trans (Finset.sum_le_sum hU_bound)
    _ = (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
            ((T.powerset.card : ℝ) * ∏ i ∈ T, Real.exp (-(ell q N i : ℝ))) +
          twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
            ((T.powerset.card : ℝ) * ∏ i ∈ T, Real.exp (-2 * (ell q N i : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ = _ := by
        have hcard : (T.powerset.card : ℝ) = ∏ _i ∈ T, (2 : ℝ) := by
          rw [Finset.card_powerset, Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat]
        rw [hcard, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-! ### Main Theorems: `prop6_of_params` and `prop6` -/

/-- Explicit parameter-form upper bound for the mollified twisted second moment: for `k < 0`,
large `N, M`, and prime `q` satisfying the setup and error-absorption thresholds,
$\sum_{\chi \pmod q}^\star |L(\frac{1}{2}, \chi) \mathcal{M}(\chi, k - 1)|^2$ is bounded above by
`prop6Const k N M * primitiveCard ℂ q * (log q) ^ (k ^ 2)`. -/
theorem prop6_of_params {k : ℝ} (hk : k < 0) {N M q : ℕ} [NeZero q]
    (hN : Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1 ≤ N)
    (hM_k : max (200 * (1 + |k|) + 5)
      (max (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr)
        (max (2 * prop6RankinCoeff k * mertensBlockErr)
          (25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3)))) ≤ (10 ^ M : ℝ))
    (hM2 : 2 ≤ M)
    (hM_bound : ∀ x : ℝ, (10 ^ M : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x)
    (hq : q.Prime) (hq3 : 3 ≤ q) (h1 : 10 ^ M < ell q N 1) (hcut : 2 ≤ primeCutoff q N 1)
    (hq_tw : prop6ErrThreshold k ≤ (q : ℝ)) :
    let R := Rparam q N M
    let C6 := prop6Const k N M
    0 < C6 ∧
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
        C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
  classical
  set R : ℕ := Rparam q N M
  set C6 : ℝ := prop6Const k N M
  refine ⟨prop6Const_pos k N M, ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hR1 : 1 ≤ R := one_le_Rparam hN1 hq3 hM_bound h1
  have hsq : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ^ 2 < ell q N j :=
    fun j hj ↦ ell_succ_sq_lt_of_mem_Ico hN1 hq3 hM_bound h1 hj
  have hanti : ∀ j ∈ Finset.Ico 1 R, ell q N (j + 1) ≤ ell q N j := fun j hj ↦
    (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) (hsq j hj)).le
  have hanti_strict : StrictAntiOn (ell q N) (Finset.Icc 1 R) := strictAntiOn_ell_of_sq_lt hsq
  have hge2 : ∀ j ∈ Finset.Icc 1 R, 2 ≤ ell q N j := fun j hj ↦
    two_le_ell_of_one_le hN1 hq3 (Finset.mem_Icc.mp hj).1
  have hR_gt : 10 ^ M < ell q N R :=
    pow_ten_lt_ell_of_mem_Icc hN1 hq3 hM_bound h1 (Finset.mem_Icc.mpr ⟨hR1, le_rfl⟩)
  have hR_pos : 0 < ell q N R := lt_of_le_of_lt (Nat.zero_le _) hR_gt
  have hsum_ell : ∑ j ∈ Finset.Icc 1 R, (1 / (ell q N j : ℝ)) < 2 / (10 ^ M : ℝ) :=
    sum_one_div_ell_Rparam_lt hN1 hq3 hM_bound h1
  let L : ℕ := ∏ j ∈ Finset.Icc 1 R, max 1 ((blockSupport (primeSet q N j) (3 * ell q N j)).sup id)
  have hL_rpow : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
    have hlt := prod_blockSupport_sup_lt_rpow hR1 hq3 (K := 3) (by norm_num) hanti hR_pos hcut
      hsum_ell (fun _ _ ↦ le_rfl)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have h100 : (100 : ℝ) ≤ (10 ^ M : ℝ) := by
      have : 10 ^ 2 ≤ 10 ^ M := Nat.pow_le_pow_right (by norm_num) hM2
      exact_mod_cast (by omega : 100 ≤ 10 ^ M)
    have hexp_le : (2 * (3 : ℝ)) / (10 ^ M : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hlt.le.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le)
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have he : Real.exp 1 < (q : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hq3'
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hlogq_pos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hlogq_gt1
  let C_pref : ℝ := Real.exp (11 * (1 - Real.exp (-1 : ℝ))⁻¹)
  let C_prod3 : ℝ := Real.exp (3 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)
  let C_prod2 : ℝ := Real.exp (2 * (1 - Real.exp (-1 : ℝ))⁻¹)
  let C_prod22 : ℝ := Real.exp (2 * (1 - Real.exp (-2 : ℝ))⁻¹)
  let C_S : ℝ := Real.exp (Real.exp (2 * (1 + |k|)) +
    max (k ^ 2 - 1) 1 * ((10 ^ M : ℝ) / (N : ℝ) + mertensBlockErr))
  let C_log : ℝ := 4 * Real.exp (-(2 * (k - 1) / 3)) * (1 + |k|) * Real.exp (2 * (1 + |k|)) + 1
  let C_main_fac : ℝ := (1 + |twistedCMain.re|) + 32 * C_log +
    12 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹
  have hC_pref_nn : 0 ≤ C_pref := (Real.exp_pos _).le
  have hC_main_nn : 0 ≤ C_prod3 * C_S * C_main_fac := by
    dsimp [C_prod3, C_S, C_main_fac, C_log]
    have h1 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
      have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    positivity
  have hprod_11 : ∏ j ∈ Finset.Icc 1 R, (1 + 11 * Real.exp (-(ell q N j : ℝ))) ≤ C_pref := by
    simpa [C_pref, neg_one_mul] using
      prod_one_add_exp_neg_le (C := 11) (c := 1) (by norm_num) one_pos hanti_strict
  have hprod_2 : ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-(ell q N j : ℝ))) ≤ C_prod2 := by
    simpa [C_prod2, neg_one_mul] using
      prod_one_add_exp_neg_le (C := 2) (c := 1) (by norm_num) one_pos hanti_strict
  have hprod_22 : ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ))) ≤ C_prod22 := by
    exact prod_one_add_exp_neg_le (C := 2) (c := 2) (by norm_num) (by norm_num) hanti_strict
  have hpt : ∀ χ : DirichletCharacter ℂ q,
      ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
        C_pref * ∑ S ∈ (Finset.Icc 1 R).powerset,
          ‖χ.LFunction (1 / 2)‖ ^ 2 *
            ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) := fun χ ↦ by
    have hM_prod : ‖curlyM q N R χ (k - 1)‖ ^ 2 ≤
        (∏ j ∈ Finset.Icc 1 R, (1 + 11 * Real.exp (-(ell q N j : ℝ)))) *
          ∑ S ∈ (Finset.Icc 1 R).powerset,
            (∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) := by
      rw [curlyM_def, norm_prod, ← Finset.prod_pow,
        ← Finset.prod_add (s := Finset.Icc 1 R)
          (f := fun j ↦ ‖curlyN_j q N j χ (k - 1)‖ ^ 2)
          (g := fun j ↦ ‖polyQ q N j R k χ‖ ^ 2),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j hj ↦ ?_
      exact norm_curlyM_sub_sq_le hk (Finset.mem_Icc.mp hj).2 (hge2 j hj) χ
    have hsum_nn : 0 ≤ ∑ S ∈ (Finset.Icc 1 R).powerset,
        (∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
          (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    calc ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2
        = ‖χ.LFunction (1 / 2)‖ ^ 2 * ‖curlyM q N R χ (k - 1)‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ ‖χ.LFunction (1 / 2)‖ ^ 2 *
            (C_pref * ∑ S ∈ (Finset.Icc 1 R).powerset,
              (∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) := by
          gcongr
          exact hM_prod.trans (mul_le_mul_of_nonneg_right hprod_11 hsum_nn)
      _ = C_pref * ∑ S ∈ (Finset.Icc 1 R).powerset,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_bound : ∀ S ∈ (Finset.Icc 1 R).powerset,
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2)‖ ^ 2 *
            ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
              (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) ≤
        (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
            (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-(ell q N i : ℝ)))) +
          twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
            (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ)))) :=
    fun S hS ↦ prop6_subset_bound hk hN hM_k hM_bound hq hq3 h1 hcut rfl hL_rpow S hS
  have hsum_all_S :
      ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) ≤
        (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) * C_prod2 +
          twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
            Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
            C_prod22 := by
    have hpow_1 : ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-(ell q N i : ℝ))) =
        ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-(ell q N j : ℝ))) := by
      have h := Finset.prod_add (s := Finset.Icc 1 R) (f := fun _ ↦ (1 : ℝ))
        (g := fun i ↦ 2 * Real.exp (-(ell q N i : ℝ)))
      simpa using h.symm
    have hpow_2 : ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ))) =
        ∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ))) := by
      have h := Finset.prod_add (s := Finset.Icc 1 R) (f := fun _ ↦ (1 : ℝ))
        (g := fun i ↦ 2 * Real.exp (-2 * (ell q N i : ℝ)))
      simpa using h.symm
    calc ∑ S ∈ (Finset.Icc 1 R).powerset, _
        ≤ ∑ S ∈ (Finset.Icc 1 R).powerset,
            ((q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
                (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-(ell q N i : ℝ)))) +
              twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
                Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, (2 * Real.exp (-2 * (ell q N i : ℝ))))) :=
          Finset.sum_le_sum hS_bound
      _ = (q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) *
              (∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-(ell q N j : ℝ)))) +
            twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
              Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
              (∏ j ∈ Finset.Icc 1 R, (1 + 2 * Real.exp (-2 * (ell q N j : ℝ)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpow_1, hpow_2]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hprod_2 (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hC_main_nn (Real.rpow_nonneg hlogq_pos.le _))))
            (mul_le_mul_of_nonneg_left hprod_22 (mul_nonneg (mul_nonneg (mul_nonneg
              twistedErrConst_pos_and_spec.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (Real.exp_pos _).le) (Real.rpow_nonneg hlogq_pos.le _)))
  have habsorb := log_rpow_absorb_le hk hq hq3 hq_tw
  have htot_le : (q.totient : ℝ) ≤ 2 * (DirichletCharacter.primitiveCard ℂ q : ℝ) := by
    rw [Nat.totient_prime hq, DirichletCharacter.primitiveCard_complex_prime hq]
    have hq2 : 2 ≤ q := hq.two_le
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hq2]
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    push_cast; linarith
  have hC_prod22_nn : 0 ≤ C_prod22 := (Real.exp_pos _).le
  have hC_rhs_nn : 0 ≤ C_pref * (C_prod3 * C_prod2 * C_S * C_main_fac + C_prod22) := by
    have : 0 ≤ C_prod2 := (Real.exp_pos _).le
    have : 0 ≤ C_prod3 * C_prod2 * C_S * C_main_fac := by
      calc 0 ≤ (C_prod3 * C_S * C_main_fac) * C_prod2 := mul_nonneg hC_main_nn this
        _ = C_prod3 * C_prod2 * C_S * C_main_fac := by ring
    positivity
  have hlogk2_nn : 0 ≤ Real.log (q : ℝ) ^ (k ^ 2) := Real.rpow_nonneg hlogq_pos.le _
  calc ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2
      ≤ ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          C_pref * ∑ S ∈ (Finset.Icc 1 R).powerset,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) :=
        Finset.sum_le_sum fun χ _ ↦ hpt χ
    _ = C_pref * ∑ S ∈ (Finset.Icc 1 R).powerset,
          ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
            ‖χ.LFunction (1 / 2)‖ ^ 2 *
              ((∏ j ∈ S, ‖curlyN_j q N j χ (k - 1)‖ ^ 2) *
                (∏ i ∈ Finset.Icc 1 R \ S, ‖polyQ q N i R k χ‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C_pref *
          ((q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) * C_prod2 +
            twistedErrConst * (q : ℝ) ^ (19 / 20 : ℝ) *
              Real.exp ((k - 1) ^ 2 * mertensBlockErr) * Real.log (q : ℝ) ^ ((k - 1) ^ 2) *
              C_prod22) := mul_le_mul_of_nonneg_left hsum_all_S hC_pref_nn
    _ ≤ C_pref *
          ((q.totient : ℝ) * (C_prod3 * C_S * C_main_fac * Real.log (q : ℝ) ^ (k ^ 2)) * C_prod2 +
            ((q.totient : ℝ) * Real.log (q : ℝ) ^ (k ^ 2)) * C_prod22) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right ?_ hC_prod22_nn)) hC_pref_nn
        linarith
    _ = (q.totient : ℝ) *
          (C_pref * (C_prod3 * C_prod2 * C_S * C_main_fac + C_prod22)) *
          Real.log (q : ℝ) ^ (k ^ 2) := by ring
    _ ≤ (2 * (DirichletCharacter.primitiveCard ℂ q : ℝ)) *
          (C_pref * (C_prod3 * C_prod2 * C_S * C_main_fac + C_prod22)) *
          Real.log (q : ℝ) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot_le hC_rhs_nn) hlogk2_nn
    _ = C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
        have hC6_eq : C6 =
            2 * C_pref * (C_prod3 * C_prod2 * C_S * C_main_fac + C_prod22) := rfl
        rw [hC6_eq]; ring

/-- Mollified twisted second moment upper bound: for any `k < 0`, there exist parameters `(N, M)`
and thresholds `(C6, Q₀)` depending only on `k` such that for every prime `q ≥ Q₀`,
$\sum_{\chi \pmod q}^\star |L(\frac{1}{2}, \chi) \mathcal{M}(\chi, k - 1)|^2
  \le C_6 \phi^\star(q) (\log q)^{k^2}$. -/
theorem prop6 {k : ℝ} (hk : k < 0) :
    ∃ N M : ℕ, ∃ C6 > 0, ∃ Q₀ : ℕ, ∀ {q : ℕ} [NeZero q], q.Prime → Q₀ ≤ q →
      let R := Rparam q N M
      ∑ χ ∈ DirichletCharacter.primitiveFinset ℂ q,
          ‖χ.LFunction (1 / 2) * curlyM q N R χ (k - 1)‖ ^ 2 ≤
        C6 * (DirichletCharacter.primitiveCard ℂ q : ℝ) * Real.log (q : ℝ) ^ (k ^ 2) := by
  let N : ℕ := Nat.ceil (max (100 * (12 * (1 + |k|)) ^ 2) (2 * prop6RankinCoeff k)) + 1
  obtain ⟨M₀, _, hM₀⟩ := exists_M_large_for_N N
  let reqM : ℝ := max (200 * (1 + |k|) + 5)
    (max (100 * (12 * (1 + |k|)) ^ 2 * mertensBlockErr)
      (max (2 * prop6RankinCoeff k * mertensBlockErr)
        (25 * (prop6SmallPrimeCut k : ℝ) * (2 + 2 * (1 + |k|) / 3))))
  let M_req : ℕ := max M₀ (max 2 (Nat.ceil reqM + 1))
  have hM_bound : ∀ x : ℝ, (10 ^ M_req : ℝ) ≤ x → (2 * ((N : ℝ) * Real.log x + 1)) ^ 2 < x :=
    hM₀ M_req (le_max_left _ _)
  have hM_k : reqM ≤ (10 ^ M_req : ℝ) := by
    have h1 : Nat.ceil reqM + 1 ≤ M_req := (le_max_right 2 _).trans (le_max_right M₀ _)
    have hpow : M_req ≤ 10 ^ M_req := by
      have : ∀ m : ℕ, m ≤ 10 ^ m := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h10m : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
          rw [pow_succ']; nlinarith
      exact this M_req
    have hceil : reqM ≤ (Nat.ceil reqM : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil reqM : ℝ) ≤ (10 ^ M_req : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil reqM ≤ 10 ^ M_req)
    linarith
  let B : ℝ := max (Real.exp (10 ^ M_req : ℝ)) (((8 * (N : ℝ) + 2) ^ 2 * 2) ^ 2)
  let Q₀ : ℕ := max (⌈Real.exp B⌉₊ + 3) (⌈prop6ErrThreshold k⌉₊ + 1)
  refine ⟨N, M_req, prop6Const k N M_req, prop6Const_pos k N M_req, Q₀, fun {q} _ hq hqQ ↦ ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hq_tw : prop6ErrThreshold k ≤ (q : ℝ) := by
    have h1 := Nat.le_ceil (prop6ErrThreshold k)
    have h2 : (⌈prop6ErrThreshold k⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈prop6ErrThreshold k⌉₊ ≤ q)
    linarith
  obtain ⟨h1, hcut⟩ := ell_one_and_primeCutoff_of_large_q (M := M_req) (by omega : 1 ≤ N) hq
    ((le_max_left _ _).trans hqQ)
  exact (prop6_of_params hk le_rfl hM_k ((le_max_left 2 _).trans (le_max_right M₀ _))
    hM_bound hq hq3 h1 hcut hq_tw).2

end Papers.arxiv_2412_02080
