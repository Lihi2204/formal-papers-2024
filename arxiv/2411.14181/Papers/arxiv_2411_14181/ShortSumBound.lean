module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.ShortSum

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Short-Range Mixed Character Sums: Proposition 2.1, Erratum, and Fourth Moment (`arXiv:2411.14181`)

Second half of Section 2 of *Average sizes of mixed character sums* by
Victor Y. Wang and Max Wenqiang Xu (`main.tex`), completing the
short-range analysis built on `Papers.arxiv_2411_14181.ShortSum`:

- Three-case inclusion–exclusion estimate for the parametrized off-diagonal multiplicative
  quadruple exponential sum (`short_offDiag_sum_bound`) and its $o(x^2)$ convergence form
  (`tendsto_inv_sq_mul_short_offDiag_sum`, repaired Proposition 2.1 `\label{prop: short sum}`).
- Compiling counterexample (`prop_short_sum_literal_counterexample`) at $\theta = \sqrt{2}$
  refuting the literal typo $\{m_1, n_1\} \neq \{m_2, n_2\}$ printed in `\label{eqn: really}`.
- Short-range unweighted fourth-moment upper bound
  (`exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt`, `\label{eqn: 4 upper}` for
  $1 \le x \le \sqrt{r}$).

## Main declarations

- `short_offDiag_sum_bound`: quantitative $O(x^2 / (\log x)^{1/4})$ bound for the off-diagonal
  multiplicative quadruple exponential sum over $\{m_1, m_2\} \neq \{n_1, n_2\}$.
- `tendsto_inv_sq_mul_short_offDiag_sum`: $o(x^2)$ convergence statement of Proposition 2.1.
- `prop_short_sum_literal_counterexample`: refutation of the literal `{m₁, n₁} ≠ {m₂, n₂}`
  condition in `\label{eqn: really}` at $\theta = \sqrt{2}$.
- `exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt`: short-range unweighted fourth-moment
  upper bound $\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta)|^4 \le C_4 x^2$
  for prime $r$ and $1 \le x \le \sqrt{r}$.

## Source correspondence

`main.tex` (Section 2, lines 286–399):
- `\label{prop: short sum}`, `\label{eqn: really}`: `short_offDiag_sum_bound` and
  `tendsto_inv_sq_mul_short_offDiag_sum` (with the off-diagonal condition repaired to
  $\{m_1, m_2\} \neq \{n_1, n_2\}$ matching the proof parametrization `\label{8.2}`).
- Literal typo in `\label{eqn: really}` (line 293): `prop_short_sum_literal_counterexample`.
- `\label{eqn: 4 upper}` (short range $x \le \sqrt{r}$):
  `exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt`.

## Formalization Notes

In `main.tex` (`arXiv:2411.14181`), display `\label{eqn: really}`
(line 293) prints the non-diagonal condition as $\{m_1, n_1\} \neq \{m_2, n_2\}$ rather than
$\{m_1, m_2\} \neq \{n_1, n_2\}$. Under the literal condition, the diagonal quadruples
$(m_1, m_2, m_1, m_2)$ with $m_1 \neq m_2$ contribute $\lfloor x \rfloor(\lfloor x \rfloor - 1)$
unit terms, so the normalized sum fails to converge to $0$ (proved at $\theta = \sqrt{2}$ in
`prop_short_sum_literal_counterexample`). The proof in lines 314–320 already parametrizes the
intended condition $\{m_1, m_2\} \neq \{n_1, n_2\}$, under which `short_offDiag_sum_bound` and
`tendsto_inv_sq_mul_short_offDiag_sum` hold. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_14181

open DirichletCharacter

/-! ### 1. Geometric-sum, asymptotic, reciprocal-max, and separated-pair helpers -/

private lemma norm_sum_Icc_stdExp_le_inv_distInt (M : ℕ) {β : ℝ} (hβ : 0 < Real.distInt β) :
    ‖∑ t ∈ Finset.Icc 1 M, CircleMethod.stdExp ((t : ℝ) * β)‖ ≤ (Real.distInt β)⁻¹ := by
  have hbij : ∑ t ∈ Finset.Icc 1 M, CircleMethod.stdExp ((t : ℝ) * β) =
      ∑ z ∈ Finset.Ioc (0 : ℤ) (M : ℤ), CircleMethod.stdExp ((z : ℝ) * β) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ioc]; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ by
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩)
      (fun t _ ↦ by simp)
  rw [hbij]
  refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg M) β).trans ?_
  rw [Real.expSumCap_of_distInt_pos hβ]
  exact min_le_right _ _

private lemma norm_sum_Icc_stdExp_le_nat (M : ℕ) (β : ℝ) :
    ‖∑ t ∈ Finset.Icc 1 M, CircleMethod.stdExp ((t : ℝ) * β)‖ ≤ (M : ℝ) :=
  (norm_sum_le _ _).trans (by simp [Nat.card_Icc])

private lemma norm_moebius_cast_le_one (k : ℕ) :
    ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)

private lemma neg_mem_diophantineSpacingSet_iff {θ x ε : ℝ} {ℓ : ℤ} :
    -ℓ ∈ diophantineSpacingSet θ x ε ↔ ℓ ∈ diophantineSpacingSet θ x ε := by
  simp only [mem_diophantineSpacingSet_iff, Int.cast_neg, abs_neg]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [show (k : ℝ) * -(ℓ : ℝ) * θ = -((k : ℝ) * (ℓ : ℝ) * θ) by ring, Real.distInt_neg]

private lemma log_rpow_three_halves_le_rpow_third {x : ℝ} (hx : Real.exp 162 ≤ x) :
    (Real.log x) ^ ((3 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 3) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 162) hx
  set L : ℝ := Real.log x
  have hL162 : 162 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 162) hx
  have hx13 : x ^ ((1 : ℝ) / 3) = Real.exp (L / 3) := by
    rw [← Real.exp_log hx_pos, ← Real.exp_mul]; congr 1; dsimp [L]; ring
  have htaylor : (L / 3) ^ 3 / 6 ≤ Real.exp (L / 3) := by
    have h := Real.pow_div_factorial_le_exp (L / 3) (by positivity) 3
    rwa [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h
  have hpow : L ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at hpow
  have hcube : L ^ 2 ≤ (L / 3) ^ 3 / 6 := by
    rw [show (L / 3) ^ 3 / 6 = (L / 162) * L ^ 2 by ring]
    nlinarith [sq_nonneg L]
  exact hpow.trans (hcube.trans (htaylor.trans_eq hx13.symm))

private lemma one_add_log_floor_sqrt_le {x : ℝ} (hx : Real.exp 162 ≤ x) :
    1 + Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 162) hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL162 : 162 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 162) hx
  have hS1 : 1 ≤ ⌊Real.sqrt x⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith)
  have hlog_le : Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.log (Real.sqrt x) :=
    Real.log_le_log (Nat.cast_pos.mpr hS1) (Nat.floor_le (Real.sqrt_nonneg x))
  rw [Real.log_sqrt hx_pos.le] at hlog_le
  linarith

private lemma norm_sum_Icc_stdExp_sq_le_of_notMem_L {θ x : ℝ} {u v k m : ℕ}
    (hx_pos : 0 < x) (hu : u ≤ ⌊Real.sqrt x⌋₊) (hv : v ≤ ⌊Real.sqrt x⌋₊)
    (hk : k ∈ Finset.Icc 1 ⌊(Real.log x) ^ ((5 : ℝ) / 4)⌋₊)
    (hnotL : (u : ℤ) - (v : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)) :
    ‖∑ t ∈ Finset.Icc 1 m,
      CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * (((u : ℝ) - v) * θ))‖ ^ 2 ≤
      x ^ ((2 : ℝ) / 3) := by
  have hS_le : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have habs_le : |(((u : ℤ) - (v : ℤ) : ℤ) : ℝ)| ≤ Real.sqrt x := by
    push_cast
    have huR : (u : ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hu).trans hS_le
    have hvR : (v : ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hv).trans hS_le
    rw [abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) u], by linarith [Nat.cast_nonneg (α := ℝ) v]⟩
  set β : ℝ := ((u : ℝ) - v) * θ
  have hdist_gt : x ^ (-(1 : ℝ) / 3) < Real.distInt ((k : ℝ) * β) := by
    by_contra hle
    push Not at hle
    apply hnotL
    rw [mem_diophantineSpacingSet_iff]
    refine ⟨habs_le, k, ?_, by simpa [β, mul_assoc] using hle⟩
    rwa [show (1 : ℝ) + (1 : ℝ) / 4 = (5 : ℝ) / 4 by norm_num]
  have hdist_pos : 0 < Real.distInt ((k : ℝ) * β) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hdist_gt.le
  have hgeo : ‖∑ t ∈ Finset.Icc 1 m, CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ≤
      x ^ ((1 : ℝ) / 3) := by
    have heq : ∑ t ∈ Finset.Icc 1 m, CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β) =
        ∑ t ∈ Finset.Icc 1 m, CircleMethod.stdExp ((t : ℝ) * ((k : ℝ) * β)) :=
      Finset.sum_congr rfl fun t _ ↦ by congr 1; ring
    rw [heq]
    refine (norm_sum_Icc_stdExp_le_inv_distInt m hdist_pos).trans ?_
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) hdist_gt.le
    rwa [neg_div, Real.rpow_neg hx_pos.le, inv_inv] at hinv
  calc ‖∑ t ∈ Finset.Icc 1 m, CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2
      ≤ (x ^ ((1 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgeo 2
    _ = x ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num

private lemma sum_Icc_sq_inv_max_le_two_mul {S : ℕ} (hS : 1 ≤ S) :
    ∑ p ∈ Finset.Icc 1 S ×ˢ Finset.Icc 1 S, (max p.1 p.2 : ℝ)⁻¹ ≤ 2 * (S : ℝ) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 S ×ˢ Finset.Icc 1 S)
    (t := Finset.Icc 1 S) (g := fun p : ℕ × ℕ ↦ max p.1 p.2)
    (fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_Icc] at hp1 hp2 ⊢; omega)
    (fun p ↦ (max p.1 p.2 : ℝ)⁻¹)
  rw [← hfib]
  calc ∑ m ∈ Finset.Icc 1 S,
        ∑ p ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m),
          (max p.1 p.2 : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 S, (2 : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hconst :
            ∑ p ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m),
              (max p.1 p.2 : ℝ)⁻¹ =
            (((Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m)).card : ℝ) *
              (m : ℝ)⁻¹ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hmaxR : max (p.1 : ℝ) (p.2 : ℝ) = (m : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2
          rw [hmaxR]
        rw [hconst]
        have hsub : (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m) ⊆
            (Finset.Icc 1 m).image (fun b ↦ (m, b)) ∪
              (Finset.Icc 1 m).image (fun a ↦ (a, m)) := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          by_cases h1 : p.1 = m
          · left; exact ⟨p.2, Finset.mem_Icc.mpr ⟨hp.1.2.1, by omega⟩, Prod.ext h1.symm rfl⟩
          · right; exact ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1, by omega⟩, Prod.ext rfl (by omega)⟩
        have hc : ((Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m)).card ≤
            2 * m := by
          have hc1 := Finset.card_image_le (s := Finset.Icc 1 m) (f := fun b ↦ (m, b))
          have hc2 := Finset.card_image_le (s := Finset.Icc 1 m) (f := fun a ↦ (a, m))
          simp only [Nat.card_Icc, show m + 1 - 1 = m by omega] at hc1 hc2
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
        calc (((Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun p ↦ max p.1 p.2 = m)).card : ℝ) *
              (m : ℝ)⁻¹
            ≤ (2 * (m : ℝ)) * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ = 2 := by field_simp [hm_pos.ne']
    _ = 2 * (S : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show S + 1 - 1 = S by omega, nsmul_eq_mul, mul_comm]

private lemma sum_pair_mem_diophantineSpacingSet_le {θ x c : ℝ} {S : ℕ}
    (hx : Real.exp 1 ≤ x) (hc : 0 < c) (hS1 : 1 ≤ S)
    (hlogS : 1 + Real.log (S : ℝ) ≤ Real.log x)
    (hsep : ∀ ℓ₁ ℓ₂ : ℤ,
      ℓ₁ ∈ diophantineSpacingSet θ x (1 / 4) → ℓ₂ ∈ diophantineSpacingSet θ x (1 / 4) →
      ℓ₁ ≠ ℓ₂ → c * (Real.log x) ^ ((3 : ℝ) / 2) ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)|) :
    ∑ p ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
        (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
      x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 ≤
      (2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 2) := by
  set L : ℝ := Real.log x
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hx
  have hL_pos : 0 < L := by linarith
  have hd_pos : 0 < c * L ^ ((3 : ℝ) / 2) := by positivity
  have h0 : (0 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4) :=
    zero_mem_diophantineSpacingSet hx (by norm_num)
  let A := (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
    (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4))
  rw [← Finset.sum_filter_add_sum_filter_not A (fun p ↦ p.2 < p.1)]
  have hsymm :
      ∑ p ∈ A.filter (fun p ↦ ¬ p.2 < p.1), x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 =
      ∑ p ∈ A.filter (fun p ↦ p.2 < p.1), x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 := by
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (p.2, p.1)) ?_
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      (fun p _ ↦ by simp only [max_comm])
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hp1, hp2⟩, hne, hmem⟩, hnotlt⟩
      refine ⟨⟨⟨hp2, hp1⟩, hne.symm, ?_⟩, by omega⟩
      rwa [show (p.2 : ℤ) - (p.1 : ℤ) = -((p.1 : ℤ) - (p.2 : ℤ)) by ring,
        neg_mem_diophantineSpacingSet_iff]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hp1, hp2⟩, hne, hmem⟩, hlt⟩
      refine ⟨(p.2, p.1), Finset.mem_coe.mpr ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hp2, hp1⟩, hne.symm, ?_⟩, by omega⟩
      rwa [show (p.2 : ℤ) - (p.1 : ℤ) = -((p.1 : ℤ) - (p.2 : ℤ)) by ring,
        neg_mem_diophantineSpacingSet_iff]
  have hhalf :
      ∑ p ∈ A.filter (fun p ↦ p.2 < p.1), x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 ≤
      (1 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A.filter (fun p ↦ p.2 < p.1))
      (t := Finset.Icc 1 S) (g := fun p : ℕ × ℕ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).1).1)
      (fun p ↦ x ^ 2 / (max p.1 p.2 : ℝ) ^ 2)
    rw [← hfib]
    have hstep : ∀ g ∈ Finset.Icc 1 S,
        ∑ p ∈ (A.filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 = g),
          x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 ≤
        ((g : ℝ) / (c * L ^ ((3 : ℝ) / 2))) * (x ^ 2 / (g : ℝ) ^ 2) := by
      intro g hg
      rw [Finset.mem_Icc] at hg
      have hconst :
          ∑ p ∈ (A.filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 = g),
            x ^ 2 / (max p.1 p.2 : ℝ) ^ 2 =
          (((Finset.Icc 1 (g - 1)).filter
            (fun h : ℕ ↦ (g : ℤ) - (h : ℤ) ∈ diophantineSpacingSet θ x (1 / 4))).card : ℝ) *
            (x ^ 2 / (g : ℝ) ^ 2) := by
        have hc_eq :
            ((A.filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 = g)).card =
            ((Finset.Icc 1 (g - 1)).filter
              (fun h : ℕ ↦ (g : ℤ) - (h : ℤ) ∈ diophantineSpacingSet θ x (1 / 4))).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) ?_
            (fun p₁ hp₁ p₂ hp₂ heq ↦ by
              rw [Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq) ?_
          · intro p hp
            simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨hp.1.1.1.2.1, by omega⟩, hp.2 ▸ hp.1.1.2.2⟩
          · intro h hh
            rw [Finset.mem_filter, Finset.mem_Icc] at hh
            refine ⟨(g, h), ?_, rfl⟩
            simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨hg, ⟨hh.1.1, by omega⟩⟩, by omega, hh.2⟩, by omega⟩, trivial⟩
        rw [← hc_eq, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hmaxR : max (p.1 : ℝ) (p.2 : ℝ) = (g : ℝ) := by
          exact_mod_cast (show max p.1 p.2 = g by omega)
        rw [hmaxR]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right
        (card_filter_sub_mem_separated_le (P := fun ℓ : ℤ ↦ ℓ ∈ diophantineSpacingSet θ x (1 / 4))
          hd_pos h0 hsep)
        (by positivity)
    have hL32_eq : L ^ ((3 : ℝ) / 2) = L ^ ((1 : ℝ) / 2) * L := by
      conv_rhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; norm_num
    calc ∑ g ∈ Finset.Icc 1 S,
          ∑ p ∈ (A.filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 = g),
            x ^ 2 / (max p.1 p.2 : ℝ) ^ 2
        ≤ ∑ g ∈ Finset.Icc 1 S,
            ((g : ℝ) / (c * L ^ ((3 : ℝ) / 2))) * (x ^ 2 / (g : ℝ) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = (x ^ 2 / (c * L ^ ((3 : ℝ) / 2))) * ∑ g ∈ Finset.Icc 1 S, (g : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hg_ne : (g : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hg).1; omega)
          field_simp [hg_ne]
      _ ≤ (x ^ 2 / (c * L ^ ((3 : ℝ) / 2))) * L :=
          mul_le_mul_of_nonneg_left ((sum_Icc_inv_le hS1).trans hlogS) (by positivity)
      _ = (1 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2) := by
          rw [hL32_eq]
          have hL_ne : L ≠ 0 := hL_pos.ne'
          have hL12_ne : L ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          field_simp [hL_ne, hL12_ne, hc.ne']
  rw [hsymm]
  linarith [show 2 * ((1 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2)) =
    (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2) by ring]

private lemma norm_sum_filter_ne_stdExp_le (m : ℕ) (β : ℝ) :
    ‖∑ gh ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun gh ↦ gh.1 ≠ gh.2),
      CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * β)‖ ≤
    ‖∑ g ∈ Finset.Icc 1 m, CircleMethod.stdExp ((g : ℝ) * β)‖ ^ 2 + (m : ℝ) := by
  have hsplit :
      ∑ gh ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * β) =
      (∑ gh ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun gh ↦ gh.1 ≠ gh.2),
        CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * β)) + (m : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)
      (fun gh ↦ gh.1 ≠ gh.2)]
    congr 1
    have hdiag :
        ∑ gh ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun gh ↦ ¬ gh.1 ≠ gh.2),
          CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * β) =
        ∑ _g ∈ Finset.Icc 1 m, (1 : ℂ) :=
      Finset.sum_nbij (fun gh ↦ gh.1)
        (fun _ hgh ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hgh).1).1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext heq (by omega))
        (fun g hg ↦ ⟨(g, g), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hg, Finset.mem_coe.mp hg⟩, by simp⟩), rfl⟩)
        (fun gh hgh ↦ by
          rw [Finset.mem_filter] at hgh
          have heq : gh.1 = gh.2 := by omega
          simp [heq])
    rw [hdiag, Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one]
  have hfull :
      ∑ gh ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * β) =
      ((‖∑ g ∈ Finset.Icc 1 m, CircleMethod.stdExp ((g : ℝ) * β)‖ ^ 2 : ℝ) : ℂ) := by
    set T : ℂ := ∑ g ∈ Finset.Icc 1 m, CircleMethod.stdExp ((g : ℝ) * β)
    rw [show ((‖T‖ ^ 2 : ℝ) : ℂ) = T * star T by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    dsimp [T]
    simp only [map_sum, starRingEnd_apply, CircleMethod.star_stdExp]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun gh _ ↦ by rw [← CircleMethod.stdExp_add]; congr 1; ring
  rw [eq_sub_of_add_eq (hsplit.symm.trans hfull)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_natCast]

/-! ### 2. Three-case estimates for Proposition 2.1 -/

private lemma norm_case1_le {θ x c : ℝ} (hx : Real.exp 162 ≤ x) (hc : 0 < c)
    (hsep : ∀ ℓ₁ ℓ₂ : ℤ,
      ℓ₁ ∈ diophantineSpacingSet θ x (1 / 4) → ℓ₂ ∈ diophantineSpacingSet θ x (1 / 4) →
      ℓ₁ ≠ ℓ₂ → c * (Real.log x) ^ ((3 : ℝ) / 2) ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)|) :
    let N := ⌊x⌋₊
    let S := ⌊Real.sqrt x⌋₊
    ‖∑ gh ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun gh ↦ gh.1 ≠ gh.2),
      ∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
        (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
        CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖ ≤
      (6 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
  intro N S
  have hx_exp1 : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp1
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx_exp1
  set L : ℝ := Real.log x
  have hL162 : 162 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 162) hx
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hS1 : 1 ≤ S :=
    (Nat.one_le_floor_iff _).mpr (by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith)
  have hS_sq_le_x : (S : ℝ) ^ 2 ≤ x := by
    calc (S : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg S) (Nat.floor_le (Real.sqrt_nonneg x)) 2
      _ = x := Real.sq_sqrt hx_pos.le
  have hlogS : 1 + Real.log (S : ℝ) ≤ L := one_add_log_floor_sqrt_le hx
  have hx53L54_le : x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) ≤ x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have hL_eq : L ^ ((5 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hx_eq : x ^ ((5 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x ^ 2 := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [mul_assoc, hL_eq, ← hx_eq]
    exact mul_le_mul_of_nonneg_left (log_rpow_three_halves_le_rpow_third hx)
      (Real.rpow_nonneg hx_pos.le _)
  have hx_le : x ≤ x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    have h1 : x ≤ x ^ ((5 : ℝ) / 3) := by
      conv_lhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) :=
          mul_le_mul h1 (Real.one_le_rpow hL1 (by norm_num)) zero_le_one
            (Real.rpow_nonneg hx_pos.le _)
      _ ≤ x ^ 2 / L ^ ((1 : ℝ) / 4) := hx53L54_le
  let GH := (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun gh ↦ gh.1 ≠ gh.2)
  rw [← Finset.sum_filter_add_sum_filter_not GH
    (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4))]
  refine (norm_add_le _ _).trans ?_
  have h1b :
      ‖∑ gh ∈ GH.filter (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
          ∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
            (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
            CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖ ≤
        (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    have hfilt_eq :
        GH.filter (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)) =
        (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
          (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)) := by
      ext p; simp only [GH, Finset.mem_filter]; tauto
    refine (norm_sum_le _ _).trans ?_
    calc ∑ gh ∈ GH.filter
            (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
            ‖∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
              (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
              CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖
        ≤ ∑ gh ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
            (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
            x ^ 2 / (max gh.1 gh.2 : ℝ) ^ 2 := by
          rw [← hfilt_eq]
          refine Finset.sum_le_sum fun gh _ ↦ ?_
          set M := N / max gh.1 gh.2
          have hdiv : (M : ℝ) ≤ (N : ℝ) / (max gh.1 gh.2 : ℝ) := by
            simpa [M, Nat.cast_max] using (Nat.cast_div_le (α := ℝ) (m := N) (n := max gh.1 gh.2))
          have hM_le : (M : ℝ) ≤ x / (max gh.1 gh.2 : ℝ) :=
            hdiv.trans (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity))
          have hcard :
              (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
                (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2)).card : ℝ) ≤ (M : ℝ) ^ 2 := by
            have hle : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
                (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2)).card ≤ M * M :=
              (Finset.card_filter_le _ _).trans (by simp [Finset.card_product, Nat.card_Icc])
            simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hle
          calc ‖∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
                  (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
                  CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖
              ≤ (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
                  (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2)).card : ℝ) :=
                (norm_sum_le _ _).trans (by simp)
            _ ≤ (x / (max gh.1 gh.2 : ℝ)) ^ 2 :=
                hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2)
            _ = x ^ 2 / (max gh.1 gh.2 : ℝ) ^ 2 := by ring
      _ ≤ (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2) :=
          sum_pair_mem_diophantineSpacingSet_le hx_exp1 hc hS1 hlogS hsep
      _ ≤ (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _)
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have h1a :
      ‖∑ gh ∈ GH.filter
          (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
          ∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
            (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
            CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖ ≤
        6 * x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    set K : ℕ := ⌊L ^ ((5 : ℝ) / 4)⌋₊
    have hL54_ge2 : 2 ≤ L ^ ((5 : ℝ) / 4) := by
      have h1 : L ≤ L ^ ((5 : ℝ) / 4) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith
    have hK1 : 1 ≤ K := (Nat.one_le_floor_iff _).mpr (by linarith)
    have hK_le : (K : ℝ) ≤ L ^ ((5 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hK_ge : L ^ ((5 : ℝ) / 4) / 2 ≤ (K : ℝ) := by
      linarith [Nat.lt_floor_add_one (L ^ ((5 : ℝ) / 4))]
    have hinner : ∀ gh ∈ GH.filter
        (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
        ‖∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
          (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
          CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖ ≤
        (2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹ +
          L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3) + 1 := by
      intro gh hgh
      rw [Finset.mem_filter] at hgh
      rcases hgh with ⟨hgh_mem, hnotL⟩
      simp only [GH, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hgh_mem
      set M := N / max gh.1 gh.2
      set β : ℝ := ((gh.1 : ℝ) - gh.2) * θ
      rw [sum_coprime_stdExp_eq_moebius M β]
      have hsub :
          ‖(∑ k ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius k : ℂ) *
              ((‖∑ t ∈ Finset.Icc 1 (M / k),
                CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2 : ℝ) : ℂ)) -
            (if 1 ≤ M then (1 : ℂ) else 0)‖ ≤
          (∑ k ∈ Finset.Icc 1 M,
            ‖∑ t ∈ Finset.Icc 1 (M / k),
              CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2) + 1 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (by split_ifs <;> simp))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (norm_moebius_cast_le_one k)
      refine hsub.trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun k ↦ k ≤ K)]
      have hsmall :
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ k ≤ K),
            ‖∑ t ∈ Finset.Icc 1 (M / k),
              CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2 ≤
            L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3) := by
        have hsubK : (Finset.Icc 1 M).filter (fun k ↦ k ≤ K) ⊆ Finset.Icc 1 K := fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
        calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ k ≤ K),
              ‖∑ t ∈ Finset.Icc 1 (M / k),
                CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2
            ≤ ∑ _k ∈ (Finset.Icc 1 M).filter (fun k ↦ k ≤ K), x ^ ((2 : ℝ) / 3) :=
              Finset.sum_le_sum fun k hk ↦ norm_sum_Icc_stdExp_sq_le_of_notMem_L hx_pos
                hgh_mem.1.1.2 hgh_mem.1.2.2 (hsubK hk) hnotL
          _ = (((Finset.Icc 1 M).filter (fun k ↦ k ≤ K)).card : ℝ) * x ^ ((2 : ℝ) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3) := by
              have hc : ((Finset.Icc 1 M).filter (fun k ↦ k ≤ K)).card ≤ K :=
                (Finset.card_le_card hsubK).trans (by simp [Nat.card_Icc])
              exact mul_le_mul_of_nonneg_right
                ((Nat.cast_le (α := ℝ)).mpr hc |>.trans hK_le) (Real.rpow_nonneg hx_pos.le _)
      have hlarge :
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ K),
            ‖∑ t ∈ Finset.Icc 1 (M / k),
              CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2 ≤
            (2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹ := by
        have hIoc : (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ K) = Finset.Ioc K M := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hIoc]
        have hdiv : (M : ℝ) ≤ (N : ℝ) / (max gh.1 gh.2 : ℝ) := by
          simpa [M, Nat.cast_max] using (Nat.cast_div_le (α := ℝ) (m := N) (n := max gh.1 gh.2))
        have hM_le : (M : ℝ) ≤ x / (max gh.1 gh.2 : ℝ) :=
          hdiv.trans (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity))
        calc ∑ k ∈ Finset.Ioc K M,
              ‖∑ t ∈ Finset.Icc 1 (M / k),
                CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2
            ≤ ∑ k ∈ Finset.Ioc K M,
                (x ^ 2 * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹) * (((k : ℝ) ^ 2)⁻¹) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have htriv :
                  ‖∑ t ∈ Finset.Icc 1 (M / k),
                    CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ≤
                  (x / (max gh.1 gh.2 : ℝ)) / (k : ℝ) := by
                have heq :
                    ∑ t ∈ Finset.Icc 1 (M / k), CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β) =
                    ∑ t ∈ Finset.Icc 1 (M / k), CircleMethod.stdExp ((t : ℝ) * ((k : ℝ) * β)) :=
                  Finset.sum_congr rfl fun t _ ↦ by congr 1; ring
                rw [heq]
                exact (norm_sum_Icc_stdExp_le_nat (M / k) _).trans
                  ((Nat.cast_div_le (α := ℝ)).trans
                    (div_le_div_of_nonneg_right hM_le (Nat.cast_nonneg k)))
              calc ‖∑ t ∈ Finset.Icc 1 (M / k),
                    CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2
                  ≤ ((x / (max gh.1 gh.2 : ℝ)) / (k : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) htriv 2
                _ = (x ^ 2 * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹) * (((k : ℝ) ^ 2)⁻¹) := by ring
          _ = (x ^ 2 * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹) *
                ∑ k ∈ Finset.Ioc K M, (((k : ℝ) ^ 2)⁻¹) := (Finset.mul_sum ..).symm
          _ ≤ (x ^ 2 * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹) * (2 / L ^ ((5 : ℝ) / 4)) := by
              refine mul_le_mul_of_nonneg_left ((sum_Ioc_inv_sq_le hK1).trans ?_) (by positivity)
              have hinv := inv_anti₀ (by positivity : (0 : ℝ) < L ^ ((5 : ℝ) / 4) / 2) hK_ge
              rwa [inv_div] at hinv
          _ = (2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹ := by ring
      linarith
    have hL54_div : L ^ ((5 : ℝ) / 4) = L ^ ((1 : ℝ) / 4) * L := by
      conv_rhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; norm_num
    calc ‖∑ gh ∈ GH.filter
            (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
            ∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
              (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
              CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ))‖
        ≤ ∑ gh ∈ GH.filter
            (fun gh ↦ (gh.1 : ℤ) - (gh.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
            ((2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹ +
              L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3) + 1) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hinner)
      _ ≤ ∑ gh ∈ Finset.Icc 1 S ×ˢ Finset.Icc 1 S,
            ((2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹ +
              L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun _ _ _ ↦ by positivity
      _ = (2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) *
            (∑ gh ∈ Finset.Icc 1 S ×ˢ Finset.Icc 1 S, ((max gh.1 gh.2 : ℝ) ^ 2)⁻¹) +
          (S : ℝ) ^ 2 * (L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3)) + (S : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_product, Nat.card_Icc,
            show S + 1 - 1 = S by omega, nsmul_eq_mul, Nat.cast_mul, mul_one, sq]
      _ ≤ (2 * x ^ 2 / L ^ ((5 : ℝ) / 4)) * (2 * L) +
          x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) + x := by
          have hx_mul : x * (L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3)) =
              x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) := by
            have h1 : x * x ^ ((2 : ℝ) / 3) = x ^ ((5 : ℝ) / 3) := by
              conv_lhs => lhs; rw [← Real.rpow_one x]
              rw [← Real.rpow_add hx_pos]; norm_num
            calc x * (L ^ ((5 : ℝ) / 4) * x ^ ((2 : ℝ) / 3))
                = (x * x ^ ((2 : ℝ) / 3)) * L ^ ((5 : ℝ) / 4) := by ring
              _ = x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) := by rw [h1]
          refine add_le_add (add_le_add ?_ ?_) hS_sq_le_x
          · exact mul_le_mul_of_nonneg_left
              ((sum_Icc_sq_inv_max_le hS1).trans (by linarith)) (by positivity)
          · rw [← hx_mul]
            exact mul_le_mul_of_nonneg_right hS_sq_le_x (by positivity)
      _ = 4 * x ^ 2 / L ^ ((1 : ℝ) / 4) + x ^ ((5 : ℝ) / 3) * L ^ ((5 : ℝ) / 4) + x := by
          rw [hL54_div]
          have hL14_ne : L ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          field_simp [hL_pos.ne', hL14_ne]
          ring
      _ ≤ 6 * x ^ 2 / L ^ ((1 : ℝ) / 4) := by
          linarith [show 4 * x ^ 2 / L ^ ((1 : ℝ) / 4) + x ^ 2 / L ^ ((1 : ℝ) / 4) +
            x ^ 2 / L ^ ((1 : ℝ) / 4) = 6 * x ^ 2 / L ^ ((1 : ℝ) / 4) by ring]
  linarith [show (6 + 2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) =
    6 * x ^ 2 / L ^ ((1 : ℝ) / 4) + (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) by ring]

private lemma norm_case2_general_le {θ x c : ℝ} (hx : Real.exp 162 ≤ x) (hc : 0 < c)
    (hsep : ∀ ℓ₁ ℓ₂ : ℤ,
      ℓ₁ ∈ diophantineSpacingSet θ x (1 / 4) → ℓ₂ ∈ diophantineSpacingSet θ x (1 / 4) →
      ℓ₁ ≠ ℓ₂ → c * (Real.log x) ^ ((3 : ℝ) / 2) ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)|)
    (M : ℕ × ℕ → ℕ)
    (hM : ∀ ab ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt x⌋₊),
      (M ab : ℝ) ≤ x / (max ab.1 ab.2 : ℝ)) :
    let S := ⌊Real.sqrt x⌋₊
    ‖∑ ab ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
        (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
      ∑ gh ∈ (Finset.Icc 1 (M ab) ×ˢ Finset.Icc 1 (M ab)).filter (fun gh ↦ gh.1 ≠ gh.2),
        CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * (((ab.1 : ℝ) - ab.2) * θ))‖ ≤
      (3 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
  intro S
  have hx_exp1 : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp1
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx_exp1
  set L : ℝ := Real.log x
  have hL162 : 162 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 162) hx
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hS1 : 1 ≤ S :=
    (Nat.one_le_floor_iff _).mpr (by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith)
  have hS_le_sqrt : (S : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hS_sq_le_x : (S : ℝ) ^ 2 ≤ x := by
    calc (S : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le_sqrt 2
      _ = x := Real.sq_sqrt hx_pos.le
  have hx53_le : x ^ ((5 : ℝ) / 3) ≤ x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have hx_eq : x ^ ((5 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x ^ 2 := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [← hx_eq]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans
        (log_rpow_three_halves_le_rpow_third hx))
      (Real.rpow_nonneg hx_pos.le _)
  have hx32_le : x * Real.sqrt x ≤ x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    have h1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hx53_le
  let AB := (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
    (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2)
  have hstep1 :
      ‖∑ ab ∈ AB,
        ∑ gh ∈ (Finset.Icc 1 (M ab) ×ˢ Finset.Icc 1 (M ab)).filter (fun gh ↦ gh.1 ≠ gh.2),
          CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * (((ab.1 : ℝ) - ab.2) * θ))‖ ≤
      (∑ ab ∈ AB,
        ‖∑ g ∈ Finset.Icc 1 (M ab),
          CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2) +
      ∑ ab ∈ AB, (M ab : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ ↦ norm_sum_filter_ne_stdExp_le _ _)
  have hdiag_le : ∑ ab ∈ AB, (M ab : ℝ) ≤ 2 * (x * Real.sqrt x) := by
    calc ∑ ab ∈ AB, (M ab : ℝ)
        ≤ ∑ ab ∈ Finset.Icc 1 S ×ˢ Finset.Icc 1 S, x / (max ab.1 ab.2 : ℝ) :=
          (Finset.sum_le_sum fun ab hab ↦ hM ab (Finset.mem_filter.mp hab).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity)
      _ = x * ∑ ab ∈ Finset.Icc 1 S ×ˢ Finset.Icc 1 S, (max ab.1 ab.2 : ℝ)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      _ ≤ x * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left
            ((sum_Icc_sq_inv_max_le_two_mul hS1).trans
              (mul_le_mul_of_nonneg_left hS_le_sqrt zero_le_two)) hx_pos.le
      _ = 2 * (x * Real.sqrt x) := by ring
  have hsplit_AB := (Finset.sum_filter_add_sum_filter_not AB
    (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4))
    (fun ab ↦ ‖∑ g ∈ Finset.Icc 1 (M ab),
      CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2)).symm
  have hinL :
      ∑ ab ∈ AB.filter (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
        ‖∑ g ∈ Finset.Icc 1 (M ab),
          CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2 ≤
      (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) := by
    have hsub :
        AB.filter (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)) ⊆
        (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
          (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)) := by
      intro p hp; simp only [AB, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.1.2.2, hp.2⟩
    calc ∑ ab ∈ AB.filter
            (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
            ‖∑ g ∈ Finset.Icc 1 (M ab),
              CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2
        ≤ ∑ ab ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
            (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) ∈ diophantineSpacingSet θ x (1 / 4)),
            x ^ 2 / (max ab.1 ab.2 : ℝ) ^ 2 := by
          refine (Finset.sum_le_sum fun ab hab ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          have hM_ab := hM ab (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1
          calc ‖∑ g ∈ Finset.Icc 1 (M ab),
                CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2
              ≤ (x / (max ab.1 ab.2 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_sum_Icc_stdExp_le_nat (M ab) _).trans hM_ab) 2
            _ = x ^ 2 / (max ab.1 ab.2 : ℝ) ^ 2 := by ring
      _ ≤ (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 2) :=
          sum_pair_mem_diophantineSpacingSet_le hx_exp1 hc hS1 (one_add_log_floor_sqrt_le hx) hsep
      _ ≤ (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _)
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hnotL :
      ∑ ab ∈ AB.filter (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
        ‖∑ g ∈ Finset.Icc 1 (M ab),
          CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2 ≤
      x ^ ((5 : ℝ) / 3) := by
    have h1_mem : 1 ∈ Finset.Icc 1 ⌊(Real.log x) ^ ((5 : ℝ) / 4)⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hL1 (by norm_num))⟩
    have hcard_le : ((AB.filter
        (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4))).card : ℝ) ≤
        (S : ℝ) ^ 2 := by
      have hc : (AB.filter
          (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4))).card ≤ S * S :=
        ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
          (by simp [Finset.card_product, Nat.card_Icc])
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hc
    calc ∑ ab ∈ AB.filter
            (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
            ‖∑ g ∈ Finset.Icc 1 (M ab),
              CircleMethod.stdExp ((g : ℝ) * (((ab.1 : ℝ) - ab.2) * θ))‖ ^ 2
        ≤ ∑ _ab ∈ AB.filter
            (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4)),
            x ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun ab hab ↦ ?_
          rw [Finset.mem_filter] at hab
          simp only [AB, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
          simpa using norm_sum_Icc_stdExp_sq_le_of_notMem_L hx_pos hab.1.1.1.2 hab.1.1.2.2
            h1_mem hab.2 (m := M ab)
      _ = ((AB.filter
            (fun ab ↦ (ab.1 : ℤ) - (ab.2 : ℤ) ∉ diophantineSpacingSet θ x (1 / 4))).card : ℝ) *
            x ^ ((2 : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x * x ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (hcard_le.trans hS_sq_le_x) (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ ((5 : ℝ) / 3) := by
          conv_lhs => lhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]; norm_num
  linarith [show (3 + 2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) =
    (2 / c) * x ^ 2 / L ^ ((1 : ℝ) / 4) + x ^ 2 / L ^ ((1 : ℝ) / 4) +
      2 * (x ^ 2 / L ^ ((1 : ℝ) / 4)) by ring]

/-! ### 3. Proposition 2.1, literal erratum counterexample, and short-range 4th moment -/

/-- **Quantitative Proposition 2.1 (`\label{prop: short sum}`, `\label{eqn: really}` repaired)**:
for an irrational $\theta$ satisfying $\|q\theta\| \ge C \exp(-q^{1/4})$ for all $q \ge 1$, the
off-diagonal multiplicative quadruple exponential sum over $\{m_1, m_2\} \neq \{n_1, n_2\}$ is
bounded by $K x^2 / (\log x)^{1/4}$ for all sufficiently large $x$. -/
theorem short_offDiag_sum_bound {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ x₀ K : ℝ, 2 ≤ x₀ ∧ 0 < K ∧
      ∀ {x : ℝ}, x₀ ≤ x →
        ‖∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
            (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
            (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
              ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}),
          CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)‖ ≤
          K * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
  classical
  obtain ⟨x₁, c, hx₁2, hc, hsep_all⟩ :=
    exists_spacing_diophantineSpacingSet hθ_irr hC hθ (ε := 1 / 4) (by norm_num) le_rfl
  let x₀ : ℝ := max x₁ (Real.exp 162)
  refine ⟨x₀, 12 + 6 / c, hx₁2.trans (le_max_left _ _), by positivity, ?_⟩
  intro x hx
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx162 : Real.exp 162 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 162) hx162
  have hsep : ∀ ℓ₁ ℓ₂ : ℤ,
      ℓ₁ ∈ diophantineSpacingSet θ x (1 / 4) → ℓ₂ ∈ diophantineSpacingSet θ x (1 / 4) →
      ℓ₁ ≠ ℓ₂ → c * (Real.log x) ^ ((3 : ℝ) / 2) ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| :=
    fun _ _ h1 h2 hne ↦ hsep_all hx1 h1 h2 hne
  set N : ℕ := ⌊x⌋₊
  set S : ℕ := ⌊Real.sqrt x⌋₊
  have hS_le_N : S ≤ N := by
    refine Nat.floor_mono ?_
    have h1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx162
    rw [Real.sqrt_le_left hx_pos.le]; nlinarith
  have hS_sq_le_N : S * S ≤ N := Nat.le_floor <| by
    have h1 : (S : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    calc ((S * S : ℕ) : ℝ) = (S : ℝ) * (S : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul h1 h1 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx_pos.le
  rw [sum_offDiagMulQuads_eq_sum_params N θ]
  let P := ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
    (fun p ↦ Nat.Coprime p.2.1 p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ p.1.1 ≠ p.1.2 ∧
      max p.2.1 p.2.2 * max p.1.1 p.1.2 ≤ N)
  let P₁ := P.filter (fun p ↦ max p.1.1 p.1.2 ≤ S)
  let P₂ := P.filter (fun p ↦ max p.2.1 p.2.2 ≤ S)
  let P₃ := P.filter (fun p ↦ max p.1.1 p.1.2 ≤ S ∧ max p.2.1 p.2.2 ≤ S)
  have hunion : P₁ ∪ P₂ = P := by
    ext p
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    by_cases h1 : max p.1.1 p.1.2 ≤ S
    · exact Or.inl ⟨hp, h1⟩
    · refine Or.inr ⟨hp, ?_⟩
      by_contra h2
      have hgt1 : Real.sqrt x < (max p.1.1 p.1.2 : ℝ) := by
        have : (S : ℝ) + 1 ≤ (max p.1.1 p.1.2 : ℝ) := by exact_mod_cast (show S + 1 ≤ _ by omega)
        linarith [Nat.lt_floor_add_one (Real.sqrt x)]
      have hgt2 : Real.sqrt x < (max p.2.1 p.2.2 : ℝ) := by
        have : (S : ℝ) + 1 ≤ (max p.2.1 p.2.2 : ℝ) := by exact_mod_cast (show S + 1 ≤ _ by omega)
        linarith [Nat.lt_floor_add_one (Real.sqrt x)]
      have hprod := mul_lt_mul'' hgt2 hgt1 (Real.sqrt_nonneg x) (Real.sqrt_nonneg x)
      rw [Real.mul_self_sqrt hx_pos.le] at hprod
      have hle_x : ((max p.2.1 p.2.2 * max p.1.1 p.1.2 : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.2.2.2).trans (Nat.floor_le hx_pos.le)
      rw [Nat.cast_mul, Nat.cast_max, Nat.cast_max] at hle_x
      linarith
  have hinter : P₁ ∩ P₂ = P₃ := by
    ext p; simp only [P₁, P₂, P₃, Finset.mem_inter, Finset.mem_filter]; tauto
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun p ↦
    CircleMethod.stdExp ((((p.1.1 : ℝ) - p.1.2) * ((p.2.1 : ℝ) - p.2.2)) * θ)
  have htri : ‖∑ p ∈ P, f p‖ ≤ ‖∑ p ∈ P₁, f p‖ + ‖∑ p ∈ P₂, f p‖ + ‖∑ p ∈ P₃, f p‖ := by
    have hinc := Finset.sum_union_inter (s₁ := P₁) (s₂ := P₂) (f := f)
    rw [hunion, hinter] at hinc
    rw [eq_sub_of_add_eq hinc]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hP1 : ‖∑ p ∈ P₁, f p‖ ≤ (6 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
    have hP1_eq : ∑ p ∈ P₁, f p =
        ∑ gh ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun gh ↦ gh.1 ≠ gh.2),
          ∑ ab ∈ (Finset.Icc 1 (N / max gh.1 gh.2) ×ˢ Finset.Icc 1 (N / max gh.1 gh.2)).filter
            (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
            CircleMethod.stdExp (((ab.1 : ℝ) - ab.2) * (((gh.1 : ℝ) - gh.2) * θ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.1, p.2⟩) ?_
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)) ?_
        (fun p _ ↦ by dsimp [f]; congr 1; ring)
      · intro p hp
        simp only [P₁, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨⟨hg1, _⟩, ⟨hh1, _⟩⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩⟩, hcop, hab_ne, hgh_ne, hmax⟩,
          hghS⟩
        have hdiv : max p.2.1 p.2.2 ≤ N / max p.1.1 p.1.2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hmax
        exact ⟨⟨⟨⟨hg1, (le_max_left _ _).trans hghS⟩, ⟨hh1, (le_max_right _ _).trans hghS⟩⟩,
          hgh_ne⟩, ⟨⟨⟨ha1, (le_max_left _ _).trans hdiv⟩, ⟨hb1, (le_max_right _ _).trans hdiv⟩⟩,
          hcop, hab_ne⟩⟩
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_sigma] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
        rcases hs with
          ⟨⟨⟨⟨hg1, hgS⟩, ⟨hh1, hhS⟩⟩, hgh_ne⟩, ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hcop, hab_ne⟩⟩
        refine ⟨(s.1, s.2), Finset.mem_coe.mpr ?_, rfl⟩
        simp only [P₁, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨⟨hg1, hgS.trans hS_le_N⟩, ⟨hh1, hhS.trans hS_le_N⟩⟩,
          ⟨⟨ha1, haM.trans (Nat.div_le_self N _)⟩, ⟨hb1, hbM.trans (Nat.div_le_self N _)⟩⟩⟩,
          hcop, hab_ne, hgh_ne,
          (Nat.mul_le_mul_right _ (max_le haM hbM)).trans (Nat.div_mul_le_self N _)⟩,
          max_le hgS hhS⟩
    rw [hP1_eq]
    exact norm_case1_le hx162 hc hsep
  have hP2 : ‖∑ p ∈ P₂, f p‖ ≤ (3 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
    have hP2_eq : ∑ p ∈ P₂, f p =
        ∑ ab ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
            (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
          ∑ gh ∈ (Finset.Icc 1 (N / max ab.1 ab.2) ×ˢ Finset.Icc 1 (N / max ab.1 ab.2)).filter
              (fun gh ↦ gh.1 ≠ gh.2),
            CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * (((ab.1 : ℝ) - ab.2) * θ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h) (congrArg Sigma.fst h)) ?_
        (fun p _ ↦ by dsimp [f]; congr 1; ring)
      · intro p hp
        simp only [P₂, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨⟨hg1, _⟩, ⟨hh1, _⟩⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩⟩, hcop, hab_ne, hgh_ne, hmax⟩,
          habS⟩
        have hdiv : max p.1.1 p.1.2 ≤ N / max p.2.1 p.2.2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_comm _ _ ▸ hmax)
        exact ⟨⟨⟨⟨ha1, (le_max_left _ _).trans habS⟩, ⟨hb1, (le_max_right _ _).trans habS⟩⟩,
          hcop, hab_ne⟩, ⟨⟨⟨hg1, (le_max_left _ _).trans hdiv⟩,
          ⟨hh1, (le_max_right _ _).trans hdiv⟩⟩, hgh_ne⟩⟩
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_sigma] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
        rcases hs with
          ⟨⟨⟨⟨ha1, haS⟩, ⟨hb1, hbS⟩⟩, hcop, hab_ne⟩, ⟨⟨⟨hg1, hgM⟩, ⟨hh1, hhM⟩⟩, hgh_ne⟩⟩
        refine ⟨(s.2, s.1), Finset.mem_coe.mpr ?_, rfl⟩
        simp only [P₂, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨⟨hg1, hgM.trans (Nat.div_le_self N _)⟩, ⟨hh1, hhM.trans (Nat.div_le_self N _)⟩⟩,
          ⟨⟨ha1, haS.trans hS_le_N⟩, ⟨hb1, hbS.trans hS_le_N⟩⟩⟩, hcop, hab_ne, hgh_ne,
          (Nat.mul_le_mul_left _ (max_le hgM hhM)).trans (Nat.mul_div_le N _)⟩, max_le haS hbS⟩
    rw [hP2_eq]
    refine norm_case2_general_le hx162 hc hsep (fun ab ↦ N / max ab.1 ab.2) fun ab _ ↦ ?_
    have hdiv : ((N / max ab.1 ab.2 : ℕ) : ℝ) ≤ (N : ℝ) / (max ab.1 ab.2 : ℝ) := by
      simpa [Nat.cast_max] using (Nat.cast_div_le (α := ℝ) (m := N) (n := max ab.1 ab.2))
    exact hdiv.trans (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity))
  have hP3 : ‖∑ p ∈ P₃, f p‖ ≤ (3 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) := by
    have hP3_eq : ∑ p ∈ P₃, f p =
        ∑ ab ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter
            (fun ab ↦ Nat.Coprime ab.1 ab.2 ∧ ab.1 ≠ ab.2),
          ∑ gh ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 S).filter (fun gh ↦ gh.1 ≠ gh.2),
            CircleMethod.stdExp (((gh.1 : ℝ) - gh.2) * (((ab.1 : ℝ) - ab.2) * θ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h) (congrArg Sigma.fst h)) ?_
        (fun p _ ↦ by dsimp [f]; congr 1; ring)
      · intro p hp
        simp only [P₃, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨⟨hg1, _⟩, ⟨hh1, _⟩⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩⟩, hcop, hab_ne, hgh_ne, _⟩,
          hghS, habS⟩
        exact ⟨⟨⟨⟨ha1, (le_max_left _ _).trans habS⟩, ⟨hb1, (le_max_right _ _).trans habS⟩⟩,
          hcop, hab_ne⟩, ⟨⟨⟨hg1, (le_max_left _ _).trans hghS⟩,
          ⟨hh1, (le_max_right _ _).trans hghS⟩⟩, hgh_ne⟩⟩
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_sigma] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
        rcases hs with
          ⟨⟨⟨⟨ha1, haS⟩, ⟨hb1, hbS⟩⟩, hcop, hab_ne⟩, ⟨⟨⟨hg1, hgS⟩, ⟨hh1, hhS⟩⟩, hgh_ne⟩⟩
        refine ⟨(s.2, s.1), Finset.mem_coe.mpr ?_, rfl⟩
        simp only [P₃, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨⟨hg1, hgS.trans hS_le_N⟩, ⟨hh1, hhS.trans hS_le_N⟩⟩,
          ⟨⟨ha1, haS.trans hS_le_N⟩, ⟨hb1, hbS.trans hS_le_N⟩⟩⟩, hcop, hab_ne, hgh_ne,
          (Nat.mul_le_mul (max_le haS hbS) (max_le hgS hhS)).trans hS_sq_le_N⟩,
          max_le hgS hhS, max_le haS hbS⟩
    rw [hP3_eq]
    refine norm_case2_general_le hx162 hc hsep (fun _ ↦ S) fun ab hab ↦ ?_
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    have hmax_pos : (0 : ℝ) < max (ab.1 : ℝ) (ab.2 : ℝ) :=
      lt_of_lt_of_le zero_lt_one
        ((by exact_mod_cast hab.1.1 : (1 : ℝ) ≤ ab.1).trans (le_max_left _ _))
    rw [le_div_iff₀ hmax_pos]
    have hS_le : (S : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have hmax_le : max (ab.1 : ℝ) (ab.2 : ℝ) ≤ Real.sqrt x :=
      max_le ((Nat.cast_le.mpr hab.1.2).trans hS_le) ((Nat.cast_le.mpr hab.2.2).trans hS_le)
    exact (mul_le_mul hS_le hmax_le hmax_pos.le (Real.sqrt_nonneg x)).trans_eq
      (Real.mul_self_sqrt hx_pos.le)
  linarith [show (12 + 6 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) =
    (6 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) +
      (3 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) +
      (3 + 2 / c) * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4) by ring]

/-- **Proposition 2.1 (`\label{prop: short sum}`, `\label{eqn: really}` repaired)**: for an
irrational $\theta$ satisfying $\|q\theta\| \ge C \exp(-q^{1/4})$ for all $q \ge 1$, the
off-diagonal multiplicative quadruple exponential sum over $\{m_1, m_2\} \neq \{n_1, n_2\}$ is
$o(x^2)$ as $x \to \infty$. -/
theorem tendsto_inv_sq_mul_short_offDiag_sum {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ‖∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
            (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
            (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
              ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}),
          CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)‖ / x ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨x₀, K, hx₀2, _, hbd⟩ := short_offDiag_sum_bound hθ_irr hC hθ
  refine squeeze_zero' (g := fun x : ℝ ↦ K / (Real.log x) ^ ((1 : ℝ) / 4))
    (Filter.eventually_atTop.mpr ⟨x₀, fun x _ ↦ by positivity⟩)
    (Filter.eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩) ?_
  · have hx_pos : 0 < x := by linarith
    calc ‖∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
            (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
            (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
              ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}),
          CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)‖ / x ^ 2
        ≤ (K * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4)) / x ^ 2 :=
          div_le_div_of_nonneg_right (hbd hx) (sq_nonneg x)
      _ = K / (Real.log x) ^ ((1 : ℝ) / 4) := by field_simp [(sq_pos_of_pos hx_pos).ne']
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)

/-- **Counterexample to the literal typo in `\label{eqn: really}` (line 293)**: with the printed
condition $\{m_1, n_1\} \neq \{m_2, n_2\}$ instead of $\{m_1, m_2\} \neq \{n_1, n_2\}$, the
irrational quadratic number $\theta = \sqrt{2}$ satisfies the Diophantine hypothesis
`\eqref{1.4}`, yet the normalized sum does not tend to $0$ because the diagonal quadruples
$(m_1, m_2, m_1, m_2)$ with $m_1 \neq m_2$ contribute $\lfloor x \rfloor(\lfloor x \rfloor - 1)$
unit terms. -/
theorem prop_short_sum_literal_counterexample :
    ∃ θ C : ℝ, Irrational θ ∧ 0 < C ∧
      (∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
        Real.distInt ((q : ℝ) * θ)) ∧
      ¬ Filter.Tendsto
        (fun x : ℝ ↦
          ‖∑ q ∈ ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊) ×ˢ
              (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊)).filter
              (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
                ({q.1.1, q.2.1} : Finset ℕ) ≠ {q.1.2, q.2.2}),
            CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)‖ / x ^ 2)
        Filter.atTop (nhds 0) := by
  classical
  obtain ⟨hirr, C, hC, hθ⟩ := irrational_and_exists_exp_le_distInt_sqrt_two
  refine ⟨Real.sqrt 2, C, hirr, hC, hθ, fun htend ↦ ?_⟩
  have hrep := tendsto_inv_sq_mul_short_offDiag_sum hirr hC hθ
  have hmem : Set.Iio (1 / 4 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (htend.eventually hmem)
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp (hrep.eventually hmem)
  set x : ℝ := max 10 (max x₁ x₂)
  have hx10 : 10 ≤ x := le_max_left _ _
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊
  let U := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
  let A := U.filter (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
    ({q.1.1, q.2.1} : Finset ℕ) ≠ {q.1.2, q.2.2})
  let B := U.filter (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
    ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2})
  let D := U.filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 ∧ q.1.1 ≠ q.1.2)
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q ↦
    CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * Real.sqrt 2)
  have hlt_lit : ‖∑ q ∈ A, g q‖ / x ^ 2 < 1 / 4 :=
    hx₁ x ((le_max_left _ _).trans (le_max_right _ _))
  have hlt_rep : ‖∑ q ∈ B, g q‖ / x ^ 2 < 1 / 4 :=
    hx₂ x ((le_max_right _ _).trans (le_max_right _ _))
  have hdisj : Disjoint B D := Finset.disjoint_left.mpr fun q hqB hqD ↦ by
    rw [Finset.mem_filter] at hqB hqD
    exact hqB.2.2 (by rw [hqD.2.1, hqD.2.2.1])
  have hunion : A = B ∪ D := by
    ext q
    simp only [A, B, D, U, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hmem, hprod, hneq_lit⟩
      by_cases hneq_rep : ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}
      · exact Or.inl ⟨hmem, hprod, hneq_rep⟩
      · push Not at hneq_rep
        right
        have h1mem : q.1.1 ∈ ({q.2.1, q.2.2} : Finset ℕ) := by
          rw [← hneq_rep]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
        rcases h1mem with h1 | h2
        · have hm2 : q.1.2 = q.2.2 := Nat.eq_of_mul_eq_mul_left hmem.1.1.1 (h1 ▸ hprod)
          exact ⟨hmem, h1, hm2, fun h12 ↦ hneq_lit (by rw [← h1, ← hm2, h12])⟩
        · have hm2 : q.1.2 = q.2.1 :=
            Nat.eq_of_mul_eq_mul_right hmem.2.2.1 ((mul_comm _ _).trans (h2 ▸ hprod))
          exact absurd (by rw [h2, hm2, Finset.pair_comm]) hneq_lit
    · rintro (⟨hmem, hprod, hneq_rep⟩ | ⟨hmem, h1, h2, hne12⟩)
      · refine ⟨hmem, hprod, fun heq_lit ↦ hneq_rep ?_⟩
        have h1mem : q.1.1 ∈ ({q.1.2, q.2.2} : Finset ℕ) := by
          rw [← heq_lit]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
        rcases h1mem with h12 | h1n2
        · have hn2mem : q.2.2 ∈ ({q.1.1, q.2.1} : Finset ℕ) := by
            rw [heq_lit]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hn2mem
          rcases hn2mem with hn2m1 | hn2n1
          · have hm2 : q.1.2 = q.2.1 :=
              Nat.eq_of_mul_eq_mul_left hmem.1.1.1 (by rw [hprod, hn2m1, mul_comm])
            rw [← hn2m1, hm2, Finset.pair_comm]
          · have hsq : q.1.1 * q.1.1 = q.2.1 * q.2.1 := by
              rw [← h12, hn2n1] at hprod; exact hprod
            have heq : q.1.1 = q.2.1 := by nlinarith
            rw [← h12, heq, hn2n1]
        · have hm2 : q.1.2 = q.2.1 :=
            Nat.eq_of_mul_eq_mul_right hmem.2.2.1 ((mul_comm _ _).trans (h1n2 ▸ hprod))
          rw [h1n2, hm2, Finset.pair_comm]
      · refine ⟨hmem, by rw [h1, h2], fun heq_lit ↦ hne12 ?_⟩
        have h1mem : q.1.1 ∈ ({q.1.2, q.2.2} : Finset ℕ) := by
          rw [← heq_lit]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
        exact h1mem.elim id fun h ↦ h.trans h2.symm
  have hsumD : ∑ q ∈ D, g q = ((N * (N - 1) : ℕ) : ℂ) := by
    have hconst : ∑ q ∈ D, g q = ∑ _q ∈ D, (1 : ℂ) :=
      Finset.sum_congr rfl fun q hq ↦ by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, _⟩
        dsimp [g]
        rw [h1, h2, show ((q.2.1 : ℝ) + q.2.2 - q.2.1 - q.2.2) * Real.sqrt 2 = 0 by ring,
          CircleMethod.stdExp_zero]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard_D : D.card = ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2)).card :=
      Finset.card_bij (fun q _ ↦ q.1)
        (fun _ hq ↦ by
          rw [Finset.mem_filter] at hq ⊢; exact ⟨(Finset.mem_product.mp hq.1).1, hq.2.2.2⟩)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          rw [Finset.mem_filter] at hq₁ hq₂
          exact Prod.ext heq (Prod.ext (hq₁.2.1.symm.trans ((congrArg Prod.fst heq).trans hq₂.2.1))
            (hq₁.2.2.1.symm.trans ((congrArg Prod.snd heq).trans hq₂.2.2.1))))
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, hp.1⟩,
            rfl, rfl, hp.2⟩, rfl⟩)
    rw [hcard_D]
    have htot := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card_filter_add_card_filter_not
      (fun p ↦ p.1 ≠ p.2)
    have hdiag_card : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ ¬ p.1 ≠ p.2)).card =
        N := by
      have heq_diag :
          ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ ¬ p.1 ≠ p.2)).card =
          (Finset.Icc 1 N).card :=
        Finset.card_bij (fun p _ ↦ p.1)
          (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext heq (by omega))
          (fun n hn ↦ ⟨(n, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn, hn⟩, by simp⟩,
            rfl⟩)
      rw [heq_diag, Nat.card_Icc]; omega
    have hprod_card : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card = N * N := by
      simp [Finset.card_product, Nat.card_Icc]
    rw [hdiag_card, hprod_card] at htot
    have hmul_sub : N * (N - 1) + N = N * N := by
      cases N with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hsumA : ∑ q ∈ A, g q = (∑ q ∈ B, g q) + ((N * (N - 1) : ℕ) : ℂ) := by
    rw [hunion, Finset.sum_union hdisj, hsumD]
  have hrev : ((N * (N - 1) : ℕ) : ℝ) - ‖∑ q ∈ B, g q‖ ≤ ‖∑ q ∈ A, g q‖ := by
    have htri := norm_add_le (∑ q ∈ A, g q) (-(∑ q ∈ B, g q))
    have hsub_eq : (∑ q ∈ A, g q) + -(∑ q ∈ B, g q) = ((N * (N - 1) : ℕ) : ℂ) := by
      rw [hsumA]; ring
    rw [hsub_eq, norm_neg, Complex.norm_natCast] at htri
    linarith
  have hN_ge1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr (by linarith)
  have hN_gt : x - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hmain_lb : 1 / 2 < ((N * (N - 1) : ℕ) : ℝ) / x ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hN_ge1, Nat.cast_one, lt_div_iff₀ (sq_pos_of_pos hx_pos)]
    nlinarith
  have hdiv_rev : ((N * (N - 1) : ℕ) : ℝ) / x ^ 2 - ‖∑ q ∈ B, g q‖ / x ^ 2 ≤
      ‖∑ q ∈ A, g q‖ / x ^ 2 := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right hrev (sq_nonneg x)
  linarith

private lemma norm_dirichletChar_le_one {r : ℕ} (hr : r.Prime) (χ : DirichletCharacter ℂ r)
    (n : ℕ) : ‖χ n‖ ≤ 1 := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  by_cases hu : IsUnit (n : ZMod r)
  · rcases hu with ⟨u, hu⟩
    rw [← hu]
    have hnorm_pow : ‖χ u‖ ^ Fintype.card (ZMod r)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
        map_one, norm_one]
    by_contra hgt
    push Not at hgt
    linarith [one_lt_pow₀ hgt (Fintype.card_pos (α := (ZMod r)ˣ)).ne']
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- **Short-range unweighted fourth-moment upper bound (`\label{eqn: 4 upper}`,
$x \le \sqrt{r}$)**: for any irrational $\theta$ satisfying $\|q\theta\| \ge C \exp(-q^{1/4})$ for
all $q \ge 1$, there exists a constant $C_4 > 0$ depending only on $\theta$ and $C$ such that
$\mathbb{E}_{\chi \bmod r} |\sum_{1 \le n \le x} \chi(n) e(n\theta)|^4 \le C_4 x^2$ for every
prime $r$ and every $1 \le x \le \sqrt{r}$. -/
theorem exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt
    {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, 1 ≤ x → x ≤ Real.sqrt r →
        charAvg r (fun χ ↦ ‖mixedCharSum χ θ x‖ ^ 4) ≤ C₄ * x ^ 2 := by
  classical
  obtain ⟨x₀, K, hx₀2, hK, hbd⟩ := short_offDiag_sum_bound hθ_irr hC hθ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := (Real.log 2) ^ ((1 : ℝ) / 4)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hlog2_pos _
  let C₄ : ℝ := max (2 + K / c₀) (x₀ ^ 2)
  refine ⟨C₄, lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 + K / c₀) (le_max_left _ _), ?_⟩
  intro r hr x hx1 hxr
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  by_cases hbig : x₀ ≤ x
  · rw [charAvg_norm_mixedCharSum_pow_four_of_le_sqrt hr θ hxr]
    set N : ℕ := ⌊x⌋₊
    let Q := ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
      (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2)
    let g : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q ↦
      CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ)
    rw [← Finset.sum_filter_add_sum_filter_not Q
      (fun q ↦ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2})]
    have hre : Complex.re ((∑ q ∈ Q.filter (fun q ↦ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}),
          g q) + ∑ q ∈ Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q) ≤
        ‖∑ q ∈ Q.filter (fun q ↦ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q‖ +
        ‖∑ q ∈ Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q‖ :=
      (Complex.re_le_norm _).trans (norm_add_le _ _)
    have hoff : ‖∑ q ∈ Q.filter (fun q ↦ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q‖ ≤
        (K / c₀) * x ^ 2 := by
      have hoff_eq :
          Q.filter (fun q ↦ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}) =
          ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
            (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
              ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}) := by
        ext q; simp only [Q, Finset.mem_filter]; tauto
      rw [hoff_eq]
      refine (hbd hbig).trans ?_
      have hc₀_le : c₀ ≤ (Real.log x) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log two_pos (hx₀2.trans hbig)) (by norm_num)
      calc K * x ^ 2 / (Real.log x) ^ ((1 : ℝ) / 4)
          ≤ K * x ^ 2 / c₀ := div_le_div_of_nonneg_left (by positivity) hc₀_pos hc₀_le
        _ = (K / c₀) * x ^ 2 := by ring
    have hdiag :
        ‖∑ q ∈ Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q‖ ≤
        2 * x ^ 2 := by
      have hsub :
          Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}) ⊆
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image (fun p ↦ ((p.1, p.2), (p.1, p.2))) ∪
          (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image (fun p ↦ ((p.1, p.2), (p.2, p.1))) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product, not_not] at hq
        rcases hq with ⟨⟨⟨⟨hm1, hm2⟩, ⟨_, hn2⟩⟩, hprod⟩, hset⟩
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        have h1mem : q.1.1 ∈ ({q.2.1, q.2.2} : Finset ℕ) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
        rcases h1mem with h1 | h2
        · have hm2_eq : q.1.2 = q.2.2 :=
            Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp hm1).1 (h1 ▸ hprod)
          left
          exact ⟨q.1, Finset.mem_product.mpr ⟨hm1, hm2⟩, Prod.ext rfl (Prod.ext h1 hm2_eq)⟩
        · have hm2_eq : q.1.2 = q.2.1 :=
            Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp hn2).1 ((mul_comm _ _).trans (h2 ▸ hprod))
          right
          exact ⟨q.1, Finset.mem_product.mpr ⟨hm1, hm2⟩, Prod.ext rfl (Prod.ext hm2_eq h2)⟩
      have hcard_le :
          ((Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2})).card : ℝ) ≤
          2 * (N : ℝ) ^ 2 := by
        have hc1 := Finset.card_image_le (s := Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
          (f := fun p ↦ ((p.1, p.2), (p.1, p.2)))
        have hc2 := Finset.card_image_le (s := Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
          (f := fun p ↦ ((p.1, p.2), (p.2, p.1)))
        simp only [Finset.card_product, Nat.card_Icc, show N + 1 - 1 = N by omega] at hc1 hc2
        have hct : (Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2})).card ≤
            2 * (N * N) :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hct
      calc ‖∑ q ∈ Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}), g q‖
          ≤ ((Q.filter (fun q ↦ ¬ ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2})).card : ℝ) :=
            (norm_sum_le _ _).trans (by simp [g])
        _ ≤ 2 * (N : ℝ) ^ 2 := hcard_le
        _ ≤ 2 * x ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.floor_le hx_pos.le) 2) zero_le_two
    have hC4 : (2 + K / c₀) * x ^ 2 ≤ C₄ * x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)
    linarith
  · push Not at hbig
    have hpt : ∀ χ : DirichletCharacter ℂ r, ‖mixedCharSum χ θ x‖ ^ 4 ≤ C₄ * x ^ 2 := by
      intro χ
      have hnorm : ‖mixedCharSum χ θ x‖ ≤ x := by
        rw [mixedCharSum_def]
        calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * CircleMethod.stdExp ((n : ℝ) * θ)‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
                rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
                exact norm_dirichletChar_le_one hr χ n)
          _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
          _ ≤ x := Nat.floor_le hx_pos.le
      calc ‖mixedCharSum χ θ x‖ ^ 4
          ≤ x ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
        _ = x ^ 2 * x ^ 2 := by ring
        _ ≤ x₀ ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hx_pos.le hbig.le 2) (sq_nonneg x)
        _ ≤ C₄ * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
    calc charAvg r (fun χ ↦ ‖mixedCharSum χ θ x‖ ^ 4)
        ≤ charAvg r (fun _ ↦ C₄ * x ^ 2) := charAvg_mono hr.two_le hpt
      _ = C₄ * x ^ 2 := charAvg_const hr _

end Papers.arxiv_2411_14181
