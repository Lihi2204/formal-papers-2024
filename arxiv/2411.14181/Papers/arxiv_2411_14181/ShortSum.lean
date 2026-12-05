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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import Papers.arxiv_2411_14181.Defs

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Short-Range Mixed Character Sums: Diophantine Spacing and Parametrization (`arXiv:2411.14181`)

First half of Section 2 of *Average sizes of mixed character sums* by
Victor Y. Wang and Max Wenqiang Xu (`main.tex`), paired with
`Papers.arxiv_2411_14181.ShortSumBound`:

- The Diophantine spacing set $\mathcal{L}(x)$ (`diophantineSpacingSet`), its definition,
  membership, zero-inclusion, and spacing properties (`diophantineSpacingSet_def`,
  `mem_diophantineSpacingSet_iff`, `zero_mem_diophantineSpacingSet`,
  `exists_spacing_diophantineSpacingSet`, Lemma 2.2 `\label{lem8.2}`).
- Separated-set counting and elementary harmonic / inverse-square tail bounds
  (`card_filter_sub_mem_separated_le`, `sum_Ioc_inv_sq_le`, `sum_Icc_inv_le`,
  `sum_Icc_sq_inv_max_le`).
- Bijective quadruple parametrization of off-diagonal multiplicative quadruples
  $m_1 m_2 = n_1 n_2$, $\{m_1, m_2\} \neq \{n_1, n_2\}$ via $m_1 = ga, m_2 = hb, n_1 = gb, n_2 = ha$
  (`sum_offDiagMulQuads_eq_sum_params`), and Möbius-inversion coprime detection
  (`sum_coprime_stdExp_eq_moebius`).

## Main declarations

- `diophantineSpacingSet`, `diophantineSpacingSet_def`, `mem_diophantineSpacingSet_iff`: the
  Diophantine spacing set $\mathcal{L}(x)$.
- `zero_mem_diophantineSpacingSet`, `exists_spacing_diophantineSpacingSet`: Lemma 2.2.
- `card_filter_sub_mem_separated_le`, `sum_Ioc_inv_sq_le`, `sum_Icc_inv_le`,
  `sum_Icc_sq_inv_max_le`: separated-set counting and reciprocal sum bounds.
- `sum_offDiagMulQuads_eq_sum_params`: quadruple parametrization.
- `sum_coprime_stdExp_eq_moebius`: Möbius-inversion identity.

## Source correspondence

`main.tex` (Section 2):
- `\label{lem8.2}`: `diophantineSpacingSet`, `zero_mem_diophantineSpacingSet`,
  `exists_spacing_diophantineSpacingSet`.
- `\label{8.2}`: `sum_offDiagMulQuads_eq_sum_params`.
- `\label{8.3}`: `sum_coprime_stdExp_eq_moebius`.

## Formalization Notes

None (the literal $\{m_1, n_1\} \neq \{m_2, n_2\}$ typo in `\label{eqn: really}` is documented and
refuted in `Papers.arxiv_2411_14181.ShortSumBound` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_14181

open DirichletCharacter

/-! ### 1. Diophantine spacing set $\mathcal{L}(x)$ (Lemma 2.2) -/

/-- The Diophantine spacing set $\mathcal{L}(x)$ of integers $\ell$ with $|\ell| \le \sqrt{x}$
such that there exists $k \in [1, \lfloor (\log x)^{1 + \varepsilon} \rfloor]$ with
$\|k \ell \theta\| \le x^{-1/3}$. -/
noncomputable def diophantineSpacingSet (θ x ε : ℝ) : Finset ℤ :=
  let _ : DecidablePred (fun ℓ : ℤ ↦
      |(ℓ : ℝ)| ≤ Real.sqrt x ∧
        ∃ k ∈ Finset.Icc 1 ⌊(Real.log x) ^ (1 + ε)⌋₊,
          Real.distInt ((k : ℝ) * (ℓ : ℝ) * θ) ≤ x ^ (-(1 : ℝ) / 3)) :=
    Classical.decPred _
  (Finset.Icc (-(⌊Real.sqrt x⌋₊ : ℤ)) (⌊Real.sqrt x⌋₊ : ℤ)).filter fun ℓ : ℤ ↦
    |(ℓ : ℝ)| ≤ Real.sqrt x ∧
      ∃ k ∈ Finset.Icc 1 ⌊(Real.log x) ^ (1 + ε)⌋₊,
        Real.distInt ((k : ℝ) * (ℓ : ℝ) * θ) ≤ x ^ (-(1 : ℝ) / 3)

/-- Definitional unfolding of `Papers.arxiv_2411_14181.diophantineSpacingSet`. -/
theorem diophantineSpacingSet_def (θ x ε : ℝ) :
    diophantineSpacingSet θ x ε =
      let _ : DecidablePred (fun ℓ : ℤ ↦
          |(ℓ : ℝ)| ≤ Real.sqrt x ∧
            ∃ k ∈ Finset.Icc 1 ⌊(Real.log x) ^ (1 + ε)⌋₊,
              Real.distInt ((k : ℝ) * (ℓ : ℝ) * θ) ≤ x ^ (-(1 : ℝ) / 3)) :=
        Classical.decPred _
      (Finset.Icc (-(⌊Real.sqrt x⌋₊ : ℤ)) (⌊Real.sqrt x⌋₊ : ℤ)).filter fun ℓ : ℤ ↦
        |(ℓ : ℝ)| ≤ Real.sqrt x ∧
          ∃ k ∈ Finset.Icc 1 ⌊(Real.log x) ^ (1 + ε)⌋₊,
            Real.distInt ((k : ℝ) * (ℓ : ℝ) * θ) ≤ x ^ (-(1 : ℝ) / 3) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2411_14181.diophantineSpacingSet`. -/
@[simp, grind =]
theorem mem_diophantineSpacingSet_iff {θ x ε : ℝ} {ℓ : ℤ} :
    ℓ ∈ diophantineSpacingSet θ x ε ↔
      |(ℓ : ℝ)| ≤ Real.sqrt x ∧
        ∃ k ∈ Finset.Icc 1 ⌊(Real.log x) ^ (1 + ε)⌋₊,
          Real.distInt ((k : ℝ) * (ℓ : ℝ) * θ) ≤ x ^ (-(1 : ℝ) / 3) := by
  classical
  rw [diophantineSpacingSet_def]
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨habs, _⟩
  have hnat : (ℓ.natAbs : ℝ) ≤ Real.sqrt x := by
    have habsZ : ((ℓ.natAbs : ℤ) : ℝ) = |(ℓ : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    exact habsZ.le.trans habs
  have hfl : ℓ.natAbs ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor hnat
  omega

/-- For $x \ge e$ and $\varepsilon > 0$, $0$ belongs to $\mathcal{L}(x)$. -/
theorem zero_mem_diophantineSpacingSet {θ x ε : ℝ} (hx : Real.exp 1 ≤ x) (hε : 0 < ε) :
    (0 : ℤ) ∈ diophantineSpacingSet θ x ε := by
  rw [mem_diophantineSpacingSet_iff]
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hpow1 : 1 ≤ (Real.log x) ^ (1 + ε) :=
    Real.one_le_rpow hlog1 (by linarith)
  refine ⟨by simp [Real.sqrt_nonneg], 1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
  · exact (Nat.one_le_floor_iff _).mpr hpow1
  · simp only [Nat.cast_one, Int.cast_zero, mul_zero, zero_mul, Real.distInt_zero]
    exact Real.rpow_nonneg hx_pos.le _

private lemma distInt_natCast_mul_le (n : ℕ) (β : ℝ) :
    Real.distInt ((n : ℝ) * β) ≤ (n : ℝ) * Real.distInt β := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul]
    have htri := Real.distInt_add_le ((n : ℝ) * β) β
    linarith

private lemma lower_bound_of_distInt_mul_le {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ Real.exp 1 ≤ x₀ ∧
      ∀ {x : ℝ}, x₀ ≤ x → ∀ {q : ℕ}, 1 ≤ q →
        Real.distInt ((q : ℝ) * θ) ≤
          2 * (Real.log x) ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) →
        (1 / 256 : ℝ) * (Real.log x) ^ 4 ≤ (q : ℝ) := by
  let L₀ : ℝ := max 1 (20736 / C)
  let x₀ : ℝ := max 2 (Real.exp L₀)
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left 1 _
  have hL₀_geC : 20736 / C ≤ L₀ := le_max_right 1 _
  have hexp1_le : Real.exp 1 ≤ x₀ := (Real.exp_le_exp.mpr hL₀_ge1).trans (le_max_right 2 _)
  refine ⟨x₀, le_max_left 2 _, hexp1_le, ?_⟩
  intro x hx q hq hdist_ub
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) (hexp1_le.trans hx)
  set L : ℝ := Real.log x
  have hL_ge : L₀ ≤ L := by
    have hlog := Real.log_le_log (Real.exp_pos L₀) ((le_max_right 2 _).trans hx)
    rwa [Real.log_exp] at hlog
  have hL1 : 1 ≤ L := hL₀_ge1.trans hL_ge
  have hLC : 20736 / C ≤ L := hL₀_geC.trans hL_ge
  have hL_pow : L ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_sq : L ^ (2 : ℝ) = L ^ 2 := Real.rpow_two L
  have hexp_taylor : (L / 12) ^ 3 / 6 ≤ Real.exp (L / 12) := by
    have h := Real.pow_div_factorial_le_exp (L / 12) (by positivity) 3
    rwa [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h
  have hpoly_exp : (2 / C) * L ^ ((3 : ℝ) / 2) ≤ Real.exp (L / 12) := by
    have h2 : (2 / C) * L ^ ((3 : ℝ) / 2) ≤ (2 / C) * L ^ 2 := by
      have h2C_pos : 0 < 2 / C := by positivity
      exact mul_le_mul_of_nonneg_left (hL_pow.trans_eq hL_sq) h2C_pos.le
    have h3 : (2 / C) * L ^ 2 ≤ (L / 12) ^ 3 / 6 := by
      have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
      have hCL : 20736 ≤ C * L := by
        have := (div_le_iff₀ hC).mp hLC
        linarith [mul_comm L C]
      have hcore : (2 / C) * L ^ 2 * C ≤ ((L / 12) ^ 3 / 6) * C := by
        have hC_ne : C ≠ 0 := hC.ne'
        calc (2 / C) * L ^ 2 * C = 2 * L ^ 2 := by field_simp [hC_ne]
          _ ≤ (C * L / 10368) * L ^ 2 := by nlinarith
          _ = ((L / 12) ^ 3 / 6) * C := by ring
      exact le_of_mul_le_mul_right hcore hC
    exact h2.trans (h3.trans hexp_taylor)
  have hx_rpow : x ^ (-(1 : ℝ) / 3) = Real.exp (-L / 3) := by
    rw [← Real.exp_log hx_pos, ← Real.exp_mul]
    congr 1
    dsimp [L]
    ring
  have hub_exp : 2 * L ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) ≤ C * Real.exp (-L / 4) := by
    rw [hx_rpow]
    calc 2 * L ^ ((3 : ℝ) / 2) * Real.exp (-L / 3)
        = C * ((2 / C) * L ^ ((3 : ℝ) / 2)) * Real.exp (-L / 3) := by
          have hC_ne : C ≠ 0 := hC.ne'
          field_simp [hC_ne]
      _ ≤ C * Real.exp (L / 12) * Real.exp (-L / 3) := by gcongr
      _ = C * (Real.exp (L / 12) * Real.exp (-L / 3)) := by ring
      _ = C * Real.exp (-L / 4) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hdist_pos : 0 < Real.distInt ((q : ℝ) * θ) := by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    exact hθ_irr.ne_rational m q (by rw [Int.cast_natCast, eq_div_iff hq_ne, mul_comm]; exact hm)
  have hexp_le : Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤ Real.exp (-L / 4) := by
    have hcomb := (hθ q hq).trans (hdist_ub.trans hub_exp)
    exact le_of_mul_le_mul_left hcomb hC
  have harg_le : L / 4 ≤ (q : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.exp_le_exp.mp hexp_le
    linarith
  have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpow4 : (L / 4) ^ 4 ≤ ((q : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) harg_le 4
  have hq_rpow4 : ((q : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    norm_num
  linarith [show (L / 4) ^ 4 = (1 / 256 : ℝ) * L ^ 4 by ring, hpow4.trans_eq hq_rpow4, hdist_pos]

/-- **Lemma 2.2**: for an irrational $\theta$ satisfying
$\|q\theta\| \ge C \exp(-q^{1/4})$ and $0 < \varepsilon \le 1/4$, any two distinct elements
$\ell_1, \ell_2 \in \mathcal{L}(x)$ satisfy $|\ell_1 - \ell_2| \ge c (\log x)^{3/2}$ for all
sufficiently large $x$. -/
theorem exists_spacing_diophantineSpacingSet {θ C : ℝ} (hθ_irr : Irrational θ) (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ))
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ x₀ c : ℝ, 2 ≤ x₀ ∧ 0 < c ∧
      ∀ {x : ℝ}, x₀ ≤ x → ∀ {ℓ₁ ℓ₂ : ℤ},
        ℓ₁ ∈ diophantineSpacingSet θ x ε → ℓ₂ ∈ diophantineSpacingSet θ x ε →
        ℓ₁ ≠ ℓ₂ → c * (Real.log x) ^ ((3 : ℝ) / 2) ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
  obtain ⟨x₀, hx₀2, hexp1, hlb⟩ := lower_bound_of_distInt_mul_le hθ_irr hC hθ
  refine ⟨x₀, 1 / 256, hx₀2, by norm_num, ?_⟩
  intro x hx ℓ₁ ℓ₂ hℓ₁ hℓ₂ hne
  rw [mem_diophantineSpacingSet_iff] at hℓ₁ hℓ₂
  rcases hℓ₁ with ⟨_, k₁, hk₁_mem, hk₁_dist⟩
  rcases hℓ₂ with ⟨_, k₂, hk₂_mem, hk₂_dist⟩
  rw [Finset.mem_Icc] at hk₁_mem hk₂_mem
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) (hexp1.trans hx)
  set L : ℝ := Real.log x
  have hL1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) (hexp1.trans hx)
  have hL_pos : 0 < L := by linarith
  have hL_pow_nn : 0 ≤ (L : ℝ) ^ (1 + ε) := Real.rpow_nonneg hL_pos.le _
  have hk₁_le : (k₁ : ℝ) ≤ L ^ (1 + ε) :=
    (Nat.cast_le.mpr hk₁_mem.2).trans (Nat.floor_le hL_pow_nn)
  have hk₂_le : (k₂ : ℝ) ≤ L ^ (1 + ε) :=
    (Nat.cast_le.mpr hk₂_mem.2).trans (Nat.floor_le hL_pow_nn)
  have hL_exp1 : L ^ (1 + ε) ≤ L ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  set d : ℕ := (ℓ₁ - ℓ₂).natAbs
  have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hd_cast : (d : ℝ) = |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
    have : ((d : ℤ) : ℝ) = |((ℓ₁ - ℓ₂ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs]
    simpa using this
  set q : ℕ := k₁ * k₂ * d
  have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hk₁_mem.1 hk₂_mem.1) hd_pos
  have hdist_q : Real.distInt ((q : ℝ) * θ) ≤ 2 * L ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) := by
    have hq_abs : Real.distInt ((q : ℝ) * θ) =
        Real.distInt ((k₂ : ℝ) * ((k₁ : ℝ) * (ℓ₁ : ℝ) * θ) -
          (k₁ : ℝ) * ((k₂ : ℝ) * (ℓ₂ : ℝ) * θ)) := by
      have hqR : (q : ℝ) = (k₁ : ℝ) * (k₂ : ℝ) * |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
        simp [q, hd_cast, mul_assoc]
      rcases le_or_gt (ℓ₂ : ℝ) (ℓ₁ : ℝ) with hle | hlt
      · rw [hqR, abs_of_nonneg (sub_nonneg.mpr hle)]
        congr 1; ring
      · rw [hqR, abs_of_neg (sub_neg.mpr hlt), ← Real.distInt_neg]
        congr 1; ring
    rw [hq_abs]
    calc Real.distInt ((k₂ : ℝ) * ((k₁ : ℝ) * (ℓ₁ : ℝ) * θ) -
            (k₁ : ℝ) * ((k₂ : ℝ) * (ℓ₂ : ℝ) * θ))
        ≤ Real.distInt ((k₂ : ℝ) * ((k₁ : ℝ) * (ℓ₁ : ℝ) * θ)) +
            Real.distInt ((k₁ : ℝ) * ((k₂ : ℝ) * (ℓ₂ : ℝ) * θ)) := by
          rw [sub_eq_add_neg]
          exact (Real.distInt_add_le _ _).trans_eq (by rw [Real.distInt_neg])
      _ ≤ (k₂ : ℝ) * Real.distInt ((k₁ : ℝ) * (ℓ₁ : ℝ) * θ) +
            (k₁ : ℝ) * Real.distInt ((k₂ : ℝ) * (ℓ₂ : ℝ) * θ) :=
          add_le_add (distInt_natCast_mul_le k₂ _) (distInt_natCast_mul_le k₁ _)
      _ ≤ L ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) + L ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) := by
          have hxr_nn : 0 ≤ x ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
          exact add_le_add
            (mul_le_mul (hk₂_le.trans hL_exp1) hk₁_dist (Real.distInt_nonneg _) (by positivity))
            (mul_le_mul (hk₁_le.trans hL_exp1) hk₂_dist (Real.distInt_nonneg _) (by positivity))
      _ = 2 * L ^ ((3 : ℝ) / 2) * x ^ (-(1 : ℝ) / 3) := by ring
  have hq_lb := hlb hx hq1 hdist_q
  have hk12_ub : (k₁ : ℝ) * (k₂ : ℝ) ≤ L ^ ((5 : ℝ) / 2) := by
    have hmul : L ^ (1 + ε) * L ^ (1 + ε) = L ^ ((1 + ε) + (1 + ε)) :=
      (Real.rpow_add hL_pos (1 + ε) (1 + ε)).symm
    have hexp2 : L ^ ((1 + ε) + (1 + ε)) ≤ L ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    exact (mul_le_mul hk₁_le hk₂_le (Nat.cast_nonneg _) hL_pow_nn).trans (hmul.trans_le hexp2)
  have hq_ub : (q : ℝ) ≤ L ^ ((5 : ℝ) / 2) * |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
    have hqR : (q : ℝ) = ((k₁ : ℝ) * (k₂ : ℝ)) * |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
      simp [q, hd_cast, mul_assoc]
    rw [hqR]
    exact mul_le_mul_of_nonneg_right hk12_ub (abs_nonneg _)
  have hL_52_pos : 0 < L ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hL_pos _
  have hL4_eq : L ^ 4 = L ^ ((5 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) := by
    have h1 : L ^ (4 : ℝ) = L ^ ((5 : ℝ) / 2 + (3 : ℝ) / 2) := by norm_num
    rw [← Real.rpow_natCast L 4]
    exact h1.trans (Real.rpow_add hL_pos ((5 : ℝ) / 2) ((3 : ℝ) / 2))
  have hfinal : L ^ ((5 : ℝ) / 2) * ((1 / 256 : ℝ) * L ^ ((3 : ℝ) / 2)) ≤
      L ^ ((5 : ℝ) / 2) * |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)| := by
    linarith [hq_lb.trans hq_ub]
  exact le_of_mul_le_mul_left hfinal hL_52_pos

/-! ### 2. Separated-set counting, reciprocal bounds, quadruple parametrization, and Möbius -/

private lemma card_mul_le_max_of_separated {S : Finset ℤ} (hne : S.Nonempty) {d : ℝ}
    (hpos : ∀ ℓ ∈ S, d ≤ (ℓ : ℝ))
    (hsep : ∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ℓ₁ ≠ ℓ₂ → d ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)|) :
    (S.card : ℝ) * d ≤ (S.max' hne : ℝ) := by
  induction hcard : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact absurd hne Finset.not_nonempty_empty
  | succ n ih =>
    let m : ℤ := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    by_cases herase : (S.erase m).Nonempty
    · let m' : ℤ := (S.erase m).max' herase
      have hm'_mem_erase : m' ∈ S.erase m := Finset.max'_mem (S.erase m) herase
      have hm'_mem : m' ∈ S := Finset.mem_of_mem_erase hm'_mem_erase
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem_erase
      have hm'_lt : m' < m := lt_of_le_of_ne (Finset.le_max' S m' hm'_mem) hm'_ne
      have hcard_erase : (S.erase m).card = n := by
        rw [Finset.card_erase_of_mem hm_mem, hcard, Nat.add_sub_cancel]
      have hih := ih herase (fun ℓ hℓ ↦ hpos ℓ (Finset.mem_of_mem_erase hℓ))
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne' ↦ hsep ℓ₁ (Finset.mem_of_mem_erase hℓ₁)
          ℓ₂ (Finset.mem_of_mem_erase hℓ₂) hne') hcard_erase
      have hdiff : d ≤ (m : ℝ) - (m' : ℝ) := by
        have h1 := hsep m hm_mem m' hm'_mem hm'_ne.symm
        have hm'_ltR : (m' : ℝ) < (m : ℝ) := Int.cast_lt.mpr hm'_lt
        rwa [abs_of_pos (sub_pos.mpr hm'_ltR)] at h1
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at herase
      have hcard1 : n + 1 = 1 := by
        rw [← hcard, ← Finset.card_erase_add_one hm_mem, herase, Finset.card_empty]
      simp only [hcard1, Nat.cast_one, one_mul]
      exact hpos m hm_mem

/-- If a predicate $P$ holds at $0$ and any two distinct integers satisfying $P$ are separated by at
least $d > 0$, then the number of $h \in [1, g - 1]$ with $P(g - h)$ is at most $g / d$. -/
theorem card_filter_sub_mem_separated_le {P : ℤ → Prop} [DecidablePred P]
    {g : ℕ} {d : ℝ} (hd : 0 < d)
    (h0 : P 0)
    (hsep : ∀ ℓ₁ ℓ₂ : ℤ, P ℓ₁ → P ℓ₂ → ℓ₁ ≠ ℓ₂ → d ≤ |(ℓ₁ : ℝ) - (ℓ₂ : ℝ)|) :
    (((Finset.Icc 1 (g - 1)).filter fun h : ℕ ↦ P ((g : ℤ) - (h : ℤ))).card : ℝ) ≤
      (g : ℝ) / d := by
  let S : Finset ℤ :=
    ((Finset.Icc 1 (g - 1)).filter fun h : ℕ ↦ P ((g : ℤ) - (h : ℤ))).image
      fun h : ℕ ↦ (g : ℤ) - (h : ℤ)
  have hS_card : S.card =
      ((Finset.Icc 1 (g - 1)).filter fun h : ℕ ↦ P ((g : ℤ) - (h : ℤ))).card := by
    refine Finset.card_image_of_injOn fun h₁ _ h₂ _ heq ↦ ?_
    omega
  rw [← hS_card, le_div_iff₀ hd]
  by_cases hne : S.Nonempty
  · have hS_mem : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ ≤ (g : ℤ) - 1 ∧ P ℓ := by
      intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨h, hh, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hh
      exact ⟨by omega, by omega, hh.2⟩
    have hpos : ∀ ℓ ∈ S, d ≤ (ℓ : ℝ) := by
      intro ℓ hℓ
      obtain ⟨h1, _, hP⟩ := hS_mem ℓ hℓ
      have hne0 : ℓ ≠ 0 := by omega
      have h1' := hsep ℓ 0 hP h0 hne0
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Int.cast_pos.mpr (by omega)
      simpa [abs_of_pos hℓ_pos] using h1'
    have hmul := card_mul_le_max_of_separated hne hpos
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne' ↦ hsep ℓ₁ ℓ₂ (hS_mem ℓ₁ hℓ₁).2.2 (hS_mem ℓ₂ hℓ₂).2.2 hne')
    have hmax_le : (S.max' hne : ℝ) ≤ (g : ℝ) := by
      have hm := (hS_mem (S.max' hne) (Finset.max'_mem S hne)).2.1
      have hmR : (S.max' hne : ℝ) ≤ (g : ℝ) - 1 := by exact_mod_cast hm
      linarith
    exact hmul.trans hmax_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg g

/-- Inverse-square tail bound: $\sum_{K < k \le M} k^{-2} \le K^{-1}$ for $K \ge 1$. -/
theorem sum_Ioc_inv_sq_le {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ioc K M, (((k : ℝ) ^ 2)⁻¹) ≤ (K : ℝ)⁻¹ := by
  by_cases hKM : M ≤ K
  · have hemp : Finset.Ioc K M = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hKM)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hKM
    have hstep : ∀ k ∈ Finset.Ioc K M,
        (((k : ℝ) ^ 2)⁻¹) ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk2 : 2 ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hk1_eq]
      have hdiff : ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ = (((k : ℝ) - 1) * (k : ℝ))⁻¹ := by
        have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [h1, h2]
        ring
      rw [hdiff]
      have hk_sub_pos : 0 < (k : ℝ) - 1 := by
        have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      refine inv_anti₀ (mul_pos hk_sub_pos hk_pos) ?_
      nlinarith
    calc ∑ k ∈ Finset.Ioc K M, (((k : ℝ) ^ 2)⁻¹)
        ≤ ∑ k ∈ Finset.Ioc K M, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) :=
          Finset.sum_le_sum hstep
      _ = (K : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hKM
          induction d with
          | zero =>
            have hsing : Finset.Ioc K (K + 1) = {K + 1} := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            simp [hsing]
          | succ d ih =>
            have hlt : K < K + d + 1 := by omega
            have hsplit : Finset.Ioc K (K + (d + 1) + 1) =
                insert (K + (d + 1) + 1) (Finset.Ioc K (K + d + 1)) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnotmem : K + (d + 1) + 1 ∉ Finset.Ioc K (K + d + 1) := by
              simp only [Finset.mem_Ioc]; omega
            have ih' := ih hlt fun k hk ↦ by
              have hk' := Finset.mem_Ioc.mp hk
              exact hstep k (Finset.mem_Ioc.mpr ⟨hk'.1, by omega⟩)
            rw [hsplit, Finset.sum_insert hnotmem, ih']
            have hsub : K + (d + 1) + 1 - 1 = K + d + 1 := by omega
            rw [hsub]
            ring
      _ ≤ (K : ℝ)⁻¹ := by
          have : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
          linarith

/-- Harmonic-number bound: $\sum_{1 \le m \le N} m^{-1} \le 1 + \log N$ for $N \ge 1$. -/
theorem sum_Icc_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ 1 + Real.log N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ 1 + d := Nat.le_add_right 1 d
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    have hih := ih h1
    set m : ℕ := 1 + d
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr h1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
      have hexp := Real.add_one_le_exp (-(((m + 1 : ℕ) : ℝ))⁻¹)
      have hval : -(((m + 1 : ℕ) : ℝ))⁻¹ + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [hval] at hexp
      have hlog := Real.log_le_log (by positivity) hexp
      rw [Real.log_exp, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      linarith
    linarith

/-- Inverse-max-squared sum over $[1, N]^2$:
$\sum_{1 \le a, b \le N} \max(a, b)^{-2} \le 2(1 + \log N)$ for $N \ge 1$. -/
theorem sum_Icc_sq_inv_max_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (((max p.1 p.2 : ℝ) ^ 2)⁻¹) ≤
      2 * (1 + Real.log N) := by
  have hgroup :
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (((max p.1 p.2 : ℝ) ^ 2)⁻¹) =
        ∑ m ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m)).card : ℝ) *
            (((m : ℝ) ^ 2)⁻¹) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
      (t := Finset.Icc 1 N) (g := fun p : ℕ × ℕ ↦ max p.1 p.2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_Icc] at hp1 hp2 ⊢
        omega)
      (fun p ↦ (((max p.1 p.2 : ℝ) ^ 2)⁻¹))
    rw [← hfib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr :
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m),
          (((max p.1 p.2 : ℝ) ^ 2)⁻¹) =
        ∑ _p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m),
          (((m : ℝ) ^ 2)⁻¹) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hmaxR : max (p.1 : ℝ) (p.2 : ℝ) = (m : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [hmaxR]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hcard_le : ∀ m ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m)).card : ℝ) ≤
        2 * (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m) ⊆
        (Finset.Icc 1 m).image (fun b ↦ (m, b)) ∪ (Finset.Icc 1 m).image (fun a ↦ (a, m)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hmax⟩
      rw [Finset.mem_Icc] at hp1 hp2
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases h1 : p.1 = m
      · left; exact ⟨p.2, Finset.mem_Icc.mpr ⟨hp2.1, by omega⟩, Prod.ext h1.symm rfl⟩
      · right; exact ⟨p.1, Finset.mem_Icc.mpr ⟨hp1.1, by omega⟩, Prod.ext rfl (by omega)⟩
    have hc1 : ((Finset.Icc 1 m).image (fun b ↦ (m, b))).card ≤ m :=
      (Finset.card_image_le).trans (by simp [Nat.card_Icc])
    have hc2 : ((Finset.Icc 1 m).image (fun a ↦ (a, m))).card ≤ m :=
      (Finset.card_image_le).trans (by simp [Nat.card_Icc])
    have hc_tot : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m)).card ≤
        2 * m :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact_mod_cast hc_tot
  calc ∑ m ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ max p.1 p.2 = m)).card : ℝ) *
          (((m : ℝ) ^ 2)⁻¹)
      ≤ ∑ m ∈ Finset.Icc 1 N, (2 * (m : ℝ)) * (((m : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_right (hcard_le m hm) (by positivity)
    _ = 2 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_ne : (m : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        field_simp [hm_ne]
    _ ≤ 2 * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le hN) zero_le_two

/-- **Quadruple parametrization**: off-diagonal multiplicative quadruples
$m_1 m_2 = n_1 n_2$, $\{m_1, m_2\} \neq \{n_1, n_2\}$ in $[1, N]^4$ are in bijection with
quadruples $(g, h, a, b) \in [1, N]^4$ satisfying $\gcd(a, b) = 1$, $a \neq b$, $g \neq h$, and
$\max(a, b)\max(g, h) \le N$, via $m_1 = ga, m_2 = hb, n_1 = gb, n_2 = ha$. -/
theorem sum_offDiagMulQuads_eq_sum_params (N : ℕ) (θ : ℝ) :
    ∑ q ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        (fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
          ({q.1.1, q.1.2} : Finset ℕ) ≠ {q.2.1, q.2.2}),
      CircleMethod.stdExp (((q.1.1 : ℝ) + q.1.2 - q.2.1 - q.2.2) * θ) =
    ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        (fun p ↦ Nat.Coprime p.2.1 p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ p.1.1 ≠ p.1.2 ∧
          max p.2.1 p.2.2 * max p.1.1 p.1.2 ≤ N),
      CircleMethod.stdExp ((((p.1.1 : ℝ) - p.1.2) * ((p.2.1 : ℝ) - p.2.2)) * θ) := by
  classical
  symm
  refine Finset.sum_nbij (fun p ↦ ((p.1.1 * p.2.1, p.1.2 * p.2.2),
      (p.1.1 * p.2.2, p.1.2 * p.2.1))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hmem, hcop, hab_ne, hgh_ne, hmax⟩
    rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨hg, hh⟩
    rcases Finset.mem_product.mp hp2 with ⟨ha, hb⟩
    rw [Finset.mem_Icc] at hg hh ha hb
    refine ⟨?_, by ring, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      have hga : p.1.1 * p.2.1 ≤ N :=
        (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)).trans
          (Nat.mul_comm _ _ ▸ hmax)
      have hhb : p.1.2 * p.2.2 ≤ N :=
        (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)).trans
          (Nat.mul_comm _ _ ▸ hmax)
      have hgb : p.1.1 * p.2.2 ≤ N :=
        (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
          (Nat.mul_comm _ _ ▸ hmax)
      have hha : p.1.2 * p.2.1 ≤ N :=
        (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _)).trans
          (Nat.mul_comm _ _ ▸ hmax)
      exact ⟨⟨⟨Nat.mul_pos hg.1 ha.1, hga⟩, ⟨Nat.mul_pos hh.1 hb.1, hhb⟩⟩,
        ⟨⟨Nat.mul_pos hg.1 hb.1, hgb⟩, ⟨Nat.mul_pos hh.1 ha.1, hha⟩⟩⟩
    · intro hset
      have hmem1 : p.1.1 * p.2.1 ∈ ({p.1.1 * p.2.2, p.1.2 * p.2.1} : Finset ℕ) := by
        rw [← hset]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h1 | h2
      · exact hab_ne (Nat.eq_of_mul_eq_mul_left hg.1 h1)
      · exact hgh_ne (Nat.eq_of_mul_eq_mul_right ha.1 h2)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨hmem₁, hcop₁, _, _, _⟩
    rcases hp₂ with ⟨hmem₂, hcop₂, _, _, _⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem₁ hmem₂
    have h1 : p₁.1.1 * p₁.2.1 = p₂.1.1 * p₂.2.1 := congrArg (fun q ↦ q.1.1) heq
    have h2 : p₁.1.2 * p₁.2.2 = p₂.1.2 * p₂.2.2 := congrArg (fun q ↦ q.1.2) heq
    have h3 : p₁.1.1 * p₁.2.2 = p₂.1.1 * p₂.2.2 := congrArg (fun q ↦ q.2.1) heq
    have h4 : p₁.1.2 * p₁.2.1 = p₂.1.2 * p₂.2.1 := congrArg (fun q ↦ q.2.2) heq
    have hg_eq : p₁.1.1 = p₂.1.1 := by
      calc p₁.1.1 = p₁.1.1 * Nat.gcd p₁.2.1 p₁.2.2 := by rw [hcop₁, mul_one]
        _ = Nat.gcd (p₁.1.1 * p₁.2.1) (p₁.1.1 * p₁.2.2) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (p₂.1.1 * p₂.2.1) (p₂.1.1 * p₂.2.2) := by rw [h1, h3]
        _ = p₂.1.1 * Nat.gcd p₂.2.1 p₂.2.2 := Nat.gcd_mul_left _ _ _
        _ = p₂.1.1 := by rw [hcop₂, mul_one]
    have hh_eq : p₁.1.2 = p₂.1.2 := by
      calc p₁.1.2 = p₁.1.2 * Nat.gcd p₁.2.1 p₁.2.2 := by rw [hcop₁, mul_one]
        _ = Nat.gcd (p₁.1.2 * p₁.2.1) (p₁.1.2 * p₁.2.2) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (p₂.1.2 * p₂.2.1) (p₂.1.2 * p₂.2.2) := by rw [h4, h2]
        _ = p₂.1.2 * Nat.gcd p₂.2.1 p₂.2.2 := Nat.gcd_mul_left _ _ _
        _ = p₂.1.2 := by rw [hcop₂, mul_one]
    have ha_eq : p₁.2.1 = p₂.2.1 :=
      Nat.eq_of_mul_eq_mul_left hmem₁.1.1.1 (hg_eq ▸ h1)
    have hb_eq : p₁.2.2 = p₂.2.2 :=
      Nat.eq_of_mul_eq_mul_left hmem₁.1.1.1 (hg_eq ▸ h3)
    exact Prod.ext (Prod.ext hg_eq hh_eq) (Prod.ext ha_eq hb_eq)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    rcases hq with ⟨hmem, hprod, hneq⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem
    rcases hmem with
      ⟨⟨⟨hm1_lo, hm1_hi⟩, ⟨hm2_lo, hm2_hi⟩⟩, ⟨⟨hn1_lo, hn1_hi⟩, ⟨hn2_lo, hn2_hi⟩⟩⟩
    set g : ℕ := Nat.gcd q.1.1 q.2.1
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hm1_lo
    set a : ℕ := q.1.1 / g
    set b : ℕ := q.2.1 / g
    have hga : g * a = q.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgb : g * b = q.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hm1_lo (Nat.gcd_dvd_left _ _)) hg_pos
    have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd hn1_lo (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (by omega)
    have hambn : a * q.1.2 = b * q.2.2 := by
      have hmul : g * (a * q.1.2) = g * (b * q.2.2) := by
        calc g * (a * q.1.2) = (g * a) * q.1.2 := by ring
          _ = q.1.1 * q.1.2 := by rw [hga]
          _ = q.2.1 * q.2.2 := hprod
          _ = (g * b) * q.2.2 := by rw [hgb]
          _ = g * (b * q.2.2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have ha_dvd_n2 : a ∣ q.2.2 := hcop.dvd_of_dvd_mul_left ⟨q.1.2, hambn.symm⟩
    set h : ℕ := q.2.2 / a
    have hha : h * a = q.2.2 := Nat.div_mul_cancel ha_dvd_n2
    have hhb : h * b = q.1.2 := by
      have hmul : a * (h * b) = a * q.1.2 := by
        calc a * (h * b) = b * (h * a) := by ring
          _ = b * q.2.2 := by rw [hha]
          _ = a * q.1.2 := hambn.symm
      exact Nat.eq_of_mul_eq_mul_left ha_pos hmul
    have hh_pos : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
      · rw [hh0, zero_mul] at hha
        omega
      · exact hh_pos
    have hab_ne : a ≠ b := by
      intro hab
      apply hneq
      rw [← hga, ← hhb, ← hgb, ← hha, hab]
    have hgh_ne : g ≠ h := by
      intro hgh
      apply hneq
      rw [← hga, ← hhb, ← hgb, ← hha, hgh, Finset.pair_comm]
    have hmax : max a b * max g h ≤ N := by
      rcases le_total a b with hab_le | hba_le <;> rcases le_total g h with hgh_le | hhg_le
      · rw [max_eq_right hab_le, max_eq_right hgh_le, mul_comm, hhb]; exact hm2_hi
      · rw [max_eq_right hab_le, max_eq_left hhg_le, mul_comm, hgb]; exact hn1_hi
      · rw [max_eq_left hba_le, max_eq_right hgh_le, mul_comm, hha]; exact hn2_hi
      · rw [max_eq_left hba_le, max_eq_left hhg_le, mul_comm, hga]; exact hm1_hi
    refine ⟨((g, h), (a, b)),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hcop, hab_ne, hgh_ne, hmax⟩),
      Prod.ext (Prod.ext hga hhb) (Prod.ext hgb hha)⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    have hg_hi : g ≤ N := (Nat.le_mul_of_pos_right g ha_pos).trans (hga.le.trans hm1_hi)
    have hh_hi : h ≤ N := (Nat.le_mul_of_pos_right h ha_pos).trans (hha.le.trans hn2_hi)
    have ha_hi : a ≤ N := (Nat.le_mul_of_pos_left a hg_pos).trans (hga.le.trans hm1_hi)
    have hb_hi : b ≤ N := (Nat.le_mul_of_pos_left b hg_pos).trans (hgb.le.trans hn1_hi)
    exact ⟨⟨⟨hg_pos, hg_hi⟩, ⟨hh_pos, hh_hi⟩⟩, ⟨⟨ha_pos, ha_hi⟩, ⟨hb_pos, hb_hi⟩⟩⟩
  · intro p _
    congr 1
    push_cast
    ring

private lemma sum_Icc_moebius_dvd_eq_ite_coprime {M a b : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    (∑ k ∈ Finset.Icc 1 M,
      if k ∣ a ∧ k ∣ b then (ArithmeticFunction.moebius k : ℂ) else 0) =
      if Nat.Coprime a b then 1 else 0 := by
  let g : ℕ := Nat.gcd a b
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha
  have hgM : g ≤ M := (Nat.gcd_le_left b ha).trans haM
  have hfilt : (Finset.Icc 1 M).filter (fun k ↦ k ∣ a ∧ k ∣ b) = g.divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨_, hk⟩ ↦ ⟨Nat.dvd_gcd_iff.mpr hk, by omega⟩, fun ⟨hk, _⟩ ↦ ?_⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk hg_pos
    exact ⟨⟨hk_pos, (Nat.le_of_dvd hg_pos hk).trans hgM⟩, Nat.dvd_gcd_iff.mp hk⟩
  rw [← Finset.sum_filter, hfilt, ← Int.cast_sum]
  have hzeta : (∑ k ∈ g.divisors, ArithmeticFunction.moebius k) =
      (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
  rw [hzeta, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hcop : Nat.Coprime a b
  · have hg1 : g = 1 := hcop
    rw [ite_eq_left hg1, ite_eq_left hcop, Int.cast_one]
  · have hg1 : g ≠ 1 := hcop
    rw [ite_eq_right hg1, ite_eq_right hcop, Int.cast_zero]

/-- **Möbius inversion for coprime pairs**: expressing the coprime non-diagonal
exponential sum over $1 \le a, b \le M$ via squared geometric sums weighted by $\mu(k)$. -/
theorem sum_coprime_stdExp_eq_moebius (M : ℕ) (β : ℝ) :
    ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2 ∧ p.1 ≠ p.2),
      CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) =
    (∑ k ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius k : ℂ) *
      ((‖∑ t ∈ Finset.Icc 1 (M / k), CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2 : ℝ) : ℂ)) -
      if 1 ≤ M then 1 else 0 := by
  classical
  have hdiag :
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2),
        CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) =
      (∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2 ∧ p.1 ≠ p.2),
        CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β)) +
      if 1 ≤ M then 1 else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2))
      (fun p ↦ p.1 ≠ p.2)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [Finset.mem_filter]; tauto
    · by_cases hM : 1 ≤ M
      · rw [ite_eq_left hM]
        have hsing :
            ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2)).filter
              (fun p ↦ ¬ p.1 ≠ p.2) = {(1, 1)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_not,
            Finset.mem_singleton, Prod.ext_iff]
          constructor
          · rintro ⟨⟨⟨hp1, hp2⟩, hcop⟩, heq⟩
            rw [heq, Nat.coprime_self] at hcop
            exact ⟨heq.trans hcop, hcop⟩
          · rintro ⟨h1, h2⟩
            rw [h1, h2]
            exact ⟨⟨⟨⟨le_rfl, hM⟩, ⟨le_rfl, hM⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
        rw [hsing, Finset.sum_singleton]
        simp
      · rw [ite_eq_right hM]
        have hemp : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hemp]
  have hmob :
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ Nat.Coprime p.1 p.2),
        CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) =
      ∑ k ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius k : ℂ) *
        ((‖∑ t ∈ Finset.Icc 1 (M / k),
          CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    have hterm : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
        (if Nat.Coprime p.1 p.2 then CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) else 0) =
        ∑ k ∈ Finset.Icc 1 M,
          if k ∣ p.1 ∧ k ∣ p.2 then
            (ArithmeticFunction.moebius k : ℂ) * CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β)
          else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_Icc] at hp1 hp2
      have hite :
          (if Nat.Coprime p.1 p.2 then CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) else 0) =
            (if Nat.Coprime p.1 p.2 then (1 : ℂ) else 0) *
              CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) := by
        split_ifs <;> simp
      rw [hite, ← sum_Icc_moebius_dvd_eq_ite_coprime hp1.1 hp1.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : 1 ≤ k := hk.1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hbij :
        ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ k ∣ p.1 ∧ k ∣ p.2),
          CircleMethod.stdExp (((p.1 : ℝ) - p.2) * β) =
        ∑ u ∈ Finset.Icc 1 (M / k) ×ˢ Finset.Icc 1 (M / k),
          CircleMethod.stdExp (((k : ℝ) * (u.1 : ℝ) - (k : ℝ) * (u.2 : ℝ)) * β) := by
      symm
      refine Finset.sum_nbij (fun u ↦ (k * u.1, k * u.2)) ?_ ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
        rw [Finset.mem_Icc] at hu1 hu2
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨Nat.mul_pos hk_pos hu1.1,
              (Nat.mul_le_mul_left k hu1.2).trans (Nat.mul_div_le M k)⟩,
            ⟨Nat.mul_pos hk_pos hu2.1,
              (Nat.mul_le_mul_left k hu2.2).trans (Nat.mul_div_le M k)⟩⟩,
          ⟨dvd_mul_right k u.1, dvd_mul_right k u.2⟩⟩
      · intro u₁ _ u₂ _ heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk_pos (congrArg Prod.fst heq))
          (Nat.eq_of_mul_eq_mul_left hk_pos (congrArg Prod.snd heq))
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩, ⟨hd1, hd2⟩⟩
        refine ⟨(p.1 / k, p.2 / k), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩),
          Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)⟩
        · rw [Finset.mem_Icc]
          exact ⟨Nat.div_pos (Nat.le_of_dvd hp1_lo hd1) hk_pos, Nat.div_le_div_right hp1_hi⟩
        · rw [Finset.mem_Icc]
          exact ⟨Nat.div_pos (Nat.le_of_dvd hp2_lo hd2) hk_pos, Nat.div_le_div_right hp2_hi⟩
      · intro u _
        congr 1
        push_cast
        ring
    rw [hbij]
    set S : ℂ := ∑ t ∈ Finset.Icc 1 (M / k), CircleMethod.stdExp ((k : ℝ) * (t : ℝ) * β)
    have hsq : S * star S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hsq]
    dsimp [S]
    simp only [map_sum, starRingEnd_apply, CircleMethod.star_stdExp]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    congr 1
    ring
  exact sub_eq_of_eq_add (hmob.symm.trans hdiag) |>.symm

end Papers.arxiv_2411_14181
