module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.ConstantCoeffInverse

/-!
# Refutations for Literal $H^{\rho,s}_0$ Bounded Invertibility

Refutations showing that when $\nu \ge 2$, Dirichlet's pigeonhole principle prevents bounded
invertibility of the diagonal operators $\mathcal{D}$ and $\mathcal{L}_{\varepsilon,\omega}$
on the literal spacetime zero-average space $H^{\rho,s}_0$ (`HasSpacetimeZeroMean`), whereas
invertibility holds unconditionally on the fiberwise zero-spatial-mean space
`BeamZeroMeanSpace` ($\widetilde{H}^{\rho,s}_0$).

## Main declarations

- `exists_nonzero_abs_freqPairing_lt`
- `exists_small_diagBeamSymbol_spatial_zero`
- `not_diagBeamSymbol_inv_bounded_spacetimeZeroMean`
- `not_constBeamOp_inv_bounded_spacetimeZeroMean`

## Formalization Notes

In `arXiv:2401.02628v3` (`main.tex` lines 202–218 vs. line 572), $H^{\rho,s}_0$ is defined by the
spacetime zero-average condition $\int_{\mathbb{T}^{\nu+d}} u(\varphi, x)\,\mathrm{d}\varphi\,
\mathrm{d}x = 0$ ($u_{0,0} = 0$, `HasSpacetimeZeroMean`), yet Lemma 3.3 (line 572) claims that
$j \neq 0$ for all modes in $H^{\rho,s}_0$. The theorems here disprove bounded invertibility on
$H^{\rho,s}_0$ whenever $\nu \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open scoped ENNReal NNReal

/-- Dirichlet's pigeonhole principle: for $\nu \ge 2$ and any $\omega \in \mathbb{R}^\nu$,
$\omega \cdot k$ gets arbitrarily close to $0$ on nonzero integer modes $k \ne 0$. -/
theorem exists_nonzero_abs_freqPairing_lt {ν : ℕ} (hν : 2 ≤ ν)
    (ω : EuclideanSpace ℝ (Fin ν)) {η : ℝ} (hη : 0 < η) :
    ∃ k : Fin ν → ℤ, k ≠ 0 ∧ |freqPairing k ω.ofLp| < η := by
  let i₀ : Fin ν := ⟨0, by omega⟩
  let i₁ : Fin ν := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hω0 : ω.ofLp i₀ = 0
  · let k : Fin ν → ℤ := fun i ↦ if i = i₀ then 1 else 0
    refine ⟨k, ?_, ?_⟩
    · intro h
      have h0 : k i₀ = 0 := congr_fun h i₀
      simp [k] at h0
    · rw [freqPairing_def]
      have hs : ∑ i : Fin ν, (k i : ℝ) * ω.ofLp i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [k, hω0]
        · simp [k, hi]
      simpa [hs] using hη
  · have hb_pos : 0 < |ω.ofLp i₀| := abs_pos.mpr hω0
    obtain ⟨M, hM⟩ := exists_nat_gt (|ω.ofLp i₀| / η)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < M := (div_pos hb_pos hη).trans hM
      exact Nat.cast_pos.mp this
    let α : ℝ := ω.ofLp i₁ / ω.ofLp i₀
    let bin : Fin (M + 1) → Fin M := fun m ↦
      ⟨Nat.floor ((M : ℝ) * Int.fract ((m : ℝ) * α)), by
        rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))]
        exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM_pos) (Int.fract_lt_one _)⟩
    obtain ⟨m₁, m₂, hm_ne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
    have hfl :
        Nat.floor ((M : ℝ) * Int.fract ((m₁ : ℝ) * α)) =
          Nat.floor ((M : ℝ) * Int.fract ((m₂ : ℝ) * α)) :=
      congr_arg Fin.val hbin
    let j : ℕ := Nat.floor ((M : ℝ) * Int.fract ((m₁ : ℝ) * α))
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have h1_lo : (j : ℝ) ≤ (M : ℝ) * Int.fract ((m₁ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hM_real.le (Int.fract_nonneg _))
    have h1_hi : (M : ℝ) * Int.fract ((m₁ : ℝ) * α) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (j : ℝ) ≤ (M : ℝ) * Int.fract ((m₂ : ℝ) * α) := by
      rw [show j = Nat.floor ((M : ℝ) * Int.fract ((m₂ : ℝ) * α)) from hfl]
      exact Nat.floor_le (mul_nonneg hM_real.le (Int.fract_nonneg _))
    have h2_hi : (M : ℝ) * Int.fract ((m₂ : ℝ) * α) < (j : ℝ) + 1 := by
      rw [show j = Nat.floor ((M : ℝ) * Int.fract ((m₂ : ℝ) * α)) from hfl]
      exact Nat.lt_floor_add_one _
    have hdiff_M : |(M : ℝ) * (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hdiff_frac : |Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)| < 1 / (M : ℝ) := by
      rw [abs_mul, abs_of_pos hM_real] at hdiff_M
      exact ((lt_div_iff₀' hM_real).mpr hdiff_M).trans_eq (by ring)
    let c₀ : ℤ := ⌊(m₂ : ℝ) * α⌋ - ⌊(m₁ : ℝ) * α⌋
    let c₁ : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
    let k : Fin ν → ℤ := fun i ↦ if i = i₀ then c₀ else if i = i₁ then c₁ else 0
    refine ⟨k, ?_, ?_⟩
    · intro hk
      have hk1 : k i₁ = 0 := congr_fun hk i₁
      have hkc : k i₁ = c₁ := by simp [k, hi_ne.symm]
      have hc1 : c₁ = 0 := hkc.symm.trans hk1
      have : (m₁ : ℕ) = (m₂ : ℕ) := by omega
      exact hm_ne (Fin.ext this)
    · have hpair : freqPairing k ω.ofLp =
          ω.ofLp i₀ * (Int.fract ((m₁ : ℝ) * α) - Int.fract ((m₂ : ℝ) * α)) := by
        rw [freqPairing_def]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩
        have hsum_tail : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (k i : ℝ) * ω.ofLp i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [k, h0, h1]
        have hsum : ∑ i : Fin ν, (k i : ℝ) * ω.ofLp i =
            (c₀ : ℝ) * ω.ofLp i₀ + (c₁ : ℝ) * ω.ofLp i₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ hi₁_mem, hsum_tail, add_zero]
          simp [k, hi_ne.symm]
        rw [hsum]
        have hω1 : ω.ofLp i₁ = ω.ofLp i₀ * α := by
          dsimp only [α]; field_simp [hω0]
        rw [hω1]
        simp only [c₀, c₁, Int.cast_sub, Int.cast_natCast, Int.fract]
        ring
      rw [hpair, abs_mul]
      have hM_inv : |ω.ofLp i₀| * (1 / (M : ℝ)) < η := by
        rw [mul_one_div, div_lt_iff₀ hM_real]
        exact ((div_lt_iff₀ hη).mp hM).trans_eq (mul_comm _ _)
      exact (mul_lt_mul_of_pos_left hdiff_frac hb_pos).trans hM_inv

/-- At spatial mode $j = 0$, $\|\Theta_\varepsilon(\omega, k, 0)\|$ becomes arbitrarily small for
suitable nonzero modes $k \ne 0$ whenever $\nu \ge 2$. -/
theorem exists_small_diagBeamSymbol_spatial_zero {ν d : ℕ} (hν : 2 ≤ ν)
    (lam mu p ε ι : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) {η : ℝ} (hη : 0 < η) :
    ∃ k : Fin ν → ℤ, k ≠ 0 ∧ ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ < η := by
  let c := |ε ^ (2 * p) * ι + ε|
  let η' := min 1 (η / (1 + c))
  have hη' : 0 < η' := lt_min zero_lt_one (div_pos hη (by positivity))
  obtain ⟨k, hk0, hpair⟩ := exists_nonzero_abs_freqPairing_lt hν ω hη'
  refine ⟨k, hk0, ?_⟩
  set ς := freqPairing k ω.ofLp
  have hς1 : |ς| < 1 := hpair.trans_le (min_le_left _ _)
  have hς2 : |ς| * (1 + c) < η :=
    (lt_div_iff₀ (by positivity : 0 < 1 + c)).mp (hpair.trans_le (min_le_right _ _))
  have hsym : ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ ≤ |ς| * (1 + c) := by
    rw [diagBeamSymbol_def, spatialFreqSq_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Complex.ofReal_zero]
    have him : ε ^ (2 * p) * ι * ς + ε * ς = (ε ^ (2 * p) * ι + ε) * ς := by ring
    calc ‖-((ς ^ 2 : ℝ) : ℂ) + Complex.I * ((ε ^ (2 * p) * ι * ς + ε * ς : ℝ) : ℂ)‖
        ≤ ‖-((ς ^ 2 : ℝ) : ℂ)‖ +
            ‖Complex.I * ((ε ^ (2 * p) * ι * ς + ε * ς : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |ς| * |ς| + c * |ς| := by
          rw [him]
          simp only [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
            Real.norm_eq_abs, sq, c]
      _ ≤ |ς| * 1 + c * |ς| := by nlinarith [abs_nonneg ς]
      _ = |ς| * (1 + c) := by ring
  exact hsym.trans_lt hς2

private noncomputable def spacetimeCosineMode {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    BeamSpace ν d ρ s where
  coeff q := if q = (k, (0 : Fin d → ℤ)) ∨ q = (-k, (0 : Fin d → ℤ)) then 1 else 0
  conj_symm k' j' := by
    have hiff : ((-k', -j') = (k, (0 : Fin d → ℤ)) ∨ (-k', -j') = (-k, (0 : Fin d → ℤ))) ↔
        ((k', j') = (k, (0 : Fin d → ℤ)) ∨ (k', j') = (-k, (0 : Fin d → ℤ))) := by
      simp only [Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg, neg_zero]
      tauto
    change (if (-k', -j') = (k, (0 : Fin d → ℤ)) ∨ (-k', -j') = (-k, (0 : Fin d → ℤ))
      then (1 : ℂ) else 0) =
      star (if (k', j') = (k, (0 : Fin d → ℤ)) ∨ (k', j') = (-k, (0 : Fin d → ℤ))
        then (1 : ℂ) else 0)
    simp only [hiff]
    split_ifs <;> simp
  mem_weighted_l2 := by
    refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine summable_of_ne_finset_zero (s := {(k, (0 : Fin d → ℤ)), (-k, (0 : Fin d → ℤ))}) ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [hq.1, hq.2]

private lemma coeff_spacetimeCosineMode_self {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    (spacetimeCosineMode (d := d) ρ s k).coeff (k, (0 : Fin d → ℤ)) = 1 := by
  simp [spacetimeCosineMode]

private lemma hasSpacetimeZeroMean_spacetimeCosineMode {ν d : ℕ} (ρ s : ℝ)
    {k : Fin ν → ℤ} (hk : k ≠ 0) :
    HasSpacetimeZeroMean (spacetimeCosineMode (d := d) ρ s k) := by
  rw [hasSpacetimeZeroMean_iff]
  have h1 : (0, (0 : Fin d → ℤ)) ≠ (k, (0 : Fin d → ℤ)) :=
    fun h ↦ hk (congr_arg Prod.fst h).symm
  have h2 : (0, (0 : Fin d → ℤ)) ≠ (-k, (0 : Fin d → ℤ)) :=
    fun h ↦ hk (neg_eq_zero.mp (congr_arg Prod.fst h).symm)
  simp [spacetimeCosineMode, h1, h2]

private lemma norm_spacetimeCosineMode_le {ν d : ℕ} (ρ s : ℝ) (k : Fin ν → ℤ) :
    ‖spacetimeCosineMode (d := d) ρ s k‖ ≤
      Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ)) := by
  let S : Finset ((Fin ν → ℤ) × (Fin d → ℤ)) := {(k, (0 : Fin d → ℤ)), (-k, (0 : Fin d → ℤ))}
  refine BeamSpace.norm_le_of_tsum_le
    (mul_nonneg (Real.sqrt_nonneg 2) (spaceWeight_pos ρ s (k, (0 : Fin d → ℤ))).le) ?_
  have htsum : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 *
        Real.exp (2 * ρ * ((intL1Norm q.1 : ℝ) + spatialFreqNorm q.2)) *
        spatiotemporalBracket q.1 q.2 ^ (2 * s)) =
      ∑ q ∈ S, ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 *
        spaceWeight ρ s q ^ 2 := by
    have hfun : (fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 *
          Real.exp (2 * ρ * ((intL1Norm q.1 : ℝ) + spatialFreqNorm q.2)) *
          spatiotemporalBracket q.1 q.2 ^ (2 * s)) =
        fun q ↦ ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2 := by
      ext q; rw [mul_assoc, ← spaceWeight_sq ρ s q]
    rw [hfun]
    refine tsum_eq_sum fun q hq ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [spacetimeCosineMode, hq.1, hq.2]
  rw [htsum]
  have hle : ∀ q ∈ S,
      ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2 ≤
        spaceWeight ρ s (k, (0 : Fin d → ℤ)) ^ 2 := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [spacetimeCosineMode]
    · have hneg : spaceWeight ρ s (-k, (0 : Fin d → ℤ)) = spaceWeight ρ s (k, (0 : Fin d → ℤ)) := by
        simpa using spaceWeight_neg ρ s (k, (0 : Fin d → ℤ))
      simp [spacetimeCosineMode, hneg]
  calc ∑ q ∈ S, ‖(spacetimeCosineMode (d := d) ρ s k).coeff q‖ ^ 2 * spaceWeight ρ s q ^ 2
      ≤ ∑ _q ∈ S, spaceWeight ρ s (k, (0 : Fin d → ℤ)) ^ 2 := Finset.sum_le_sum hle
    _ = (S.card : ℝ) * spaceWeight ρ s (k, (0 : Fin d → ℤ)) ^ 2 := by simp
    _ ≤ 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ)) ^ 2 := by
        have hc : S.card ≤ 2 := Finset.card_le_two
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = (Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ))) ^ 2 := by
        symm
        rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Refutation of literal Lemma 3.3: for $\nu \ge 2$, the diagonal symbol
$\Theta_\varepsilon(\omega, k, j)$ admits no bounded inverse on the literal spacetime zero-mean
space $H^{\rho,s}_0$. -/
theorem not_diagBeamSymbol_inv_bounded_spacetimeZeroMean {ν d : ℕ} (hν : 2 ≤ ν)
    {ρ s lam mu p ε ι : ℝ} (ω : EuclideanSpace ℝ (Fin ν)) :
    ¬ ∃ C : ℝ, ∀ (h : BeamSpace ν d ρ s), HasSpacetimeZeroMean h →
      ∃ u : BeamSpace ν d ρ s, HasSpacetimeZeroMean u ∧
        (∀ q, diagBeamSymbol lam mu p ε ω ι q.1 q.2 * u.coeff q = h.coeff q) ∧
        ‖u‖ ≤ C * ‖h‖ := by
  rintro ⟨C, hC⟩
  let C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_right zero_lt_one
  let η : ℝ := 1 / (C' * Real.sqrt 2 + 1)
  have hη : 0 < η := div_pos zero_lt_one (by positivity)
  obtain ⟨k, hk0, hsym⟩ := exists_small_diagBeamSymbol_spatial_zero (d := d) hν lam mu p ε ι ω hη
  let h : BeamSpace ν d ρ s := spacetimeCosineMode ρ s k
  obtain ⟨u, _, hu_sol, hu_norm⟩ := hC h (hasSpacetimeZeroMean_spacetimeCosineMode ρ s hk0)
  have h1 : diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ) * u.coeff (k, (0 : Fin d → ℤ)) = 1 := by
    rw [hu_sol (k, (0 : Fin d → ℤ)), coeff_spacetimeCosineMode_self]
  have hw_pos : 0 < spaceWeight ρ s (k, (0 : Fin d → ℤ)) := spaceWeight_pos ρ s (k, (0 : Fin d → ℤ))
  have hu_coeff : ‖u.coeff (k, (0 : Fin d → ℤ))‖ * spaceWeight ρ s (k, (0 : Fin d → ℤ)) ≤ ‖u‖ := by
    simpa only [← spaceWeight_def] using u.norm_coeff_le (k, (0 : Fin d → ℤ))
  have hu_le : ‖u‖ ≤ C' * (Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ))) := by
    calc ‖u‖ ≤ C * ‖h‖ := hu_norm
      _ ≤ C' * ‖h‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)
      _ ≤ C' * (Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ))) :=
          mul_le_mul_of_nonneg_left (norm_spacetimeCosineMode_le ρ s k) hC'.le
  have hprod : spaceWeight ρ s (k, (0 : Fin d → ℤ)) ≤
      ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ *
        (C' * Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ))) := by
    calc spaceWeight ρ s (k, (0 : Fin d → ℤ))
        = ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ) *
            u.coeff (k, (0 : Fin d → ℤ))‖ * spaceWeight ρ s (k, (0 : Fin d → ℤ)) := by
          rw [h1, norm_one, one_mul]
      _ = ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ *
            (‖u.coeff (k, (0 : Fin d → ℤ))‖ * spaceWeight ρ s (k, (0 : Fin d → ℤ))) := by
          rw [norm_mul, mul_assoc]
      _ ≤ ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_left hu_coeff (norm_nonneg _)
      _ ≤ ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ *
            (C' * (Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ)))) :=
          mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)
      _ = ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ *
            (C' * Real.sqrt 2 * spaceWeight ρ s (k, (0 : Fin d → ℤ))) := by ring
  have hcancel : 1 ≤ ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ * (C' * Real.sqrt 2) :=
    le_of_mul_le_mul_right (by linarith) hw_pos
  have hlt : ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ * (C' * Real.sqrt 2) < 1 := by
    calc ‖diagBeamSymbol lam mu p ε ω ι k (0 : Fin d → ℤ)‖ * (C' * Real.sqrt 2)
        < η * (C' * Real.sqrt 2) := mul_lt_mul_of_pos_right hsym (by positivity)
      _ = (C' * Real.sqrt 2) / (C' * Real.sqrt 2 + 1) := by dsimp only [η]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Refutation of literal Lemma 3.4: for $\nu \ge 2$, $\mathcal{L}_{\varepsilon,\omega}$ admits
no bounded inverse on the literal spacetime zero-mean space $H^{\rho,s}_0$. -/
theorem not_constBeamOp_inv_bounded_spacetimeZeroMean {ν d : ℕ} (hν : 2 ≤ ν)
    {ρ s lam mu ε : ℝ} (ω : EuclideanSpace ℝ (Fin ν)) :
    ¬ ∃ C : ℝ, ∀ (h : BeamSpace ν d ρ s), HasSpacetimeZeroMean h →
      ∃ u : BeamSpace ν d ρ s, HasSpacetimeZeroMean u ∧
        (∀ q, diagBeamSymbol lam mu (3 / 4) ε ω 0 q.1 q.2 * u.coeff q = h.coeff q) ∧
        ‖u‖ ≤ C * ‖h‖ :=
  not_diagBeamSymbol_inv_bounded_spacetimeZeroMean hν ω

end Papers.arxiv_2401_02628
