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

public import Papers.arxiv_2411_14181.PoissonDual

import PaperLib.NumberTheory.MulChar.Orthogonality

/-!
# Dyadic Frequency Shells and Fourth-Moment Orthogonality Reduction (`arXiv:2411.14181`)

Dyadic shell decomposition $I_j$ of the Poisson-dual frequency lattice, weighted Hölder
inequality across shells, fourth-moment Dirichlet character
orthogonality on each shell, and the complete character-averaged fourth-moment
reduction to the congruent residue-class tail plus the weighted dyadic $\mathcal{N}_4(I_j)$
series (`main.tex`, Section 3).

## Main declarations

- `dyadicFreqScale`, `dyadicFreqScale_def`: dyadic frequency cutoff
  $T_j = 2^j (2 + r / x)$.
- `dyadicFreqSet`, `dyadicFreqSet_zero_def`, `dyadicFreqSet_succ_def`: dyadic integer shells
  $I_0 = [-T_0, T_0] \cap \mathbb{Z}$ and $I_j = \{m \in \mathbb{Z} : T_{j-1} < |m| \le T_j\}$
  for $j \ge 1$.
- `dualQuadCongCount`, `dualQuadCongCount_def`: fourth-moment modular congruence count
  $\mathcal{N}_4(I)$.
- `norm_weightedMixedCharSum_pow_four_le_dyadic`: weighted Hölder decomposition across dyadic
  shells.
- `charAvg_dyadicShell_pow_four_le`: fourth-moment character orthogonality bound on a single
  dyadic shell.
- `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_dyadic`: complete character-averaged
  fourth-moment reduction combining the congruent residue-class contribution and the convergent
  dyadic $\mathcal{N}_4(I_j)$ series.

## Source correspondence

`main.tex` (Section 3):
- `\label{dyadic-holder}` and `\label{eqn: N4}`: `dyadicFreqScale`, `dyadicFreqSet`,
  `dualQuadCongCount`, `norm_weightedMixedCharSum_pow_four_le_dyadic`,
  `charAvg_dyadicShell_pow_four_le`, and
  `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_dyadic`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2411_14181

open DirichletCharacter

/-! ### 7. Dyadic decomposition, Hölder, and orthogonality -/

/-- Dyadic frequency scale $T_j = 2^j (2 + r / x)$. -/
noncomputable def dyadicFreqScale (x : ℝ) (r j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * (2 + (r : ℝ) / x)

/-- Definitional unfolding of `dyadicFreqScale`. -/
theorem dyadicFreqScale_def (x : ℝ) (r j : ℕ) :
    dyadicFreqScale x r j = (2 : ℝ) ^ j * (2 + (r : ℝ) / x) := by
  rfl

/-- Dyadic frequency shell $I_j \subset \mathbb{Z}$: $I_0 = [-2 - r/x, 2 + r/x] \cap \mathbb{Z}$
and $I_j = \{m \in \mathbb{Z} : T_{j-1} < |m| \le T_j\}$ for $j \ge 1$. -/
noncomputable def dyadicFreqSet (x : ℝ) (r : ℕ) : ℕ → Finset ℤ
  | 0 => Finset.Icc (-⌊dyadicFreqScale x r 0⌋) ⌊dyadicFreqScale x r 0⌋
  | j + 1 =>
      (Finset.Icc (-⌊dyadicFreqScale x r (j + 1)⌋) ⌊dyadicFreqScale x r (j + 1)⌋).filter
        fun m : ℤ ↦ dyadicFreqScale x r j < |(m : ℝ)|

/-- Definitional unfolding of `dyadicFreqSet` at $j = 0$. -/
theorem dyadicFreqSet_zero_def (x : ℝ) (r : ℕ) :
    dyadicFreqSet x r 0 =
      Finset.Icc (-⌊dyadicFreqScale x r 0⌋) ⌊dyadicFreqScale x r 0⌋ := by
  rfl

/-- Definitional unfolding of `dyadicFreqSet` at $j + 1$. -/
theorem dyadicFreqSet_succ_def (x : ℝ) (r j : ℕ) :
    dyadicFreqSet x r (j + 1) =
      (Finset.Icc (-⌊dyadicFreqScale x r (j + 1)⌋) ⌊dyadicFreqScale x r (j + 1)⌋).filter
        fun m : ℤ ↦ dyadicFreqScale x r j < |(m : ℝ)| := by
  rfl

/-- Fourth-moment congruence count $\mathcal{N}_4(I)$: number of quadruples
$(m_1, m_2, n_1, n_2) \in \{m \in I : m \not\equiv -k \pmod r\}^4$ satisfying
$k(m_1 + m_2 - n_1 - n_2) \equiv n_1 n_2 - m_1 m_2 \pmod r$. -/
def dualQuadCongCount (r : ℕ) (k : ℤ) (I : Finset ℤ) : ℕ :=
  let I' := I.filter fun m ↦ ¬ ((r : ℤ) ∣ k + m)
  (((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
    ((k : ZMod r) * ((q.1.1 : ZMod r) + (q.1.2 : ZMod r) - (q.2.1 : ZMod r) - (q.2.2 : ZMod r))) =
      ((q.2.1 : ZMod r) * (q.2.2 : ZMod r) - (q.1.1 : ZMod r) * (q.1.2 : ZMod r))).card

/-- Definitional unfolding of `dualQuadCongCount`. -/
theorem dualQuadCongCount_def (r : ℕ) (k : ℤ) (I : Finset ℤ) :
    dualQuadCongCount r k I =
      let I' := I.filter fun m ↦ ¬ ((r : ℤ) ∣ k + m)
      (((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
        ((k : ZMod r) *
          ((q.1.1 : ZMod r) + (q.1.2 : ZMod r) - (q.2.1 : ZMod r) - (q.2.2 : ZMod r))) =
          ((q.2.1 : ZMod r) * (q.2.2 : ZMod r) - (q.1.1 : ZMod r) * (q.1.2 : ZMod r))).card := by
  rfl

private lemma mem_Icc_floor_iff_abs_le (B : ℝ) (m : ℤ) :
    m ∈ Finset.Icc (-⌊B⌋) ⌊B⌋ ↔ |(m : ℝ)| ≤ B := by
  rw [Finset.mem_Icc, abs_le, Int.le_floor, neg_le, Int.le_floor]
  push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

private lemma abs_le_dyadicFreqScale_of_mem {x : ℝ} {r j : ℕ} {m : ℤ}
    (hm : m ∈ dyadicFreqSet x r j) :
    |(m : ℝ)| ≤ dyadicFreqScale x r j := by
  cases j with
  | zero =>
    rw [dyadicFreqSet_zero_def, mem_Icc_floor_iff_abs_le] at hm
    exact hm
  | succ j =>
    rw [dyadicFreqSet_succ_def, Finset.mem_filter, mem_Icc_floor_iff_abs_le] at hm
    exact hm.1

private lemma exists_unique_mem_dyadicFreqSet {x : ℝ} (hx : 0 < x) (r : ℕ) (m : ℤ) :
    ∃! j : ℕ, m ∈ dyadicFreqSet x r j := by
  have hT0 : 2 ≤ dyadicFreqScale x r 0 := by
    rw [dyadicFreqScale_def]
    have : 0 ≤ (r : ℝ) / x := by positivity
    linarith
  have hT_succ (j : ℕ) : dyadicFreqScale x r (j + 1) = 2 * dyadicFreqScale x r j := by
    rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_succ']
    ring
  have hT_mono : Monotone (dyadicFreqScale x r) := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    rw [hT_succ]
    have hTj : 0 ≤ dyadicFreqScale x r j := by
      rw [dyadicFreqScale_def]
      positivity
    linarith
  have hT_unbdd : ∃ J : ℕ, |(m : ℝ)| ≤ dyadicFreqScale x r J := by
    obtain ⟨J, hJ⟩ := exists_nat_gt |(m : ℝ)|
    refine ⟨J, hJ.le.trans ?_⟩
    have hpow : (J : ℝ) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2)).le
    rw [dyadicFreqScale_def]
    have h2 : 2 ≤ 2 + (r : ℝ) / x := by
      have : 0 ≤ (r : ℝ) / x := by positivity
      linarith
    nlinarith
  classical
  let j₀ := Nat.find hT_unbdd
  have hj₀_spec : |(m : ℝ)| ≤ dyadicFreqScale x r j₀ := Nat.find_spec hT_unbdd
  have hj₀_mem : m ∈ dyadicFreqSet x r j₀ := by
    cases hj₀ : j₀ with
    | zero =>
      rw [dyadicFreqSet_zero_def, mem_Icc_floor_iff_abs_le]
      rwa [hj₀] at hj₀_spec
    | succ k =>
      rw [dyadicFreqSet_succ_def, Finset.mem_filter, mem_Icc_floor_iff_abs_le]
      refine ⟨hj₀ ▸ hj₀_spec, ?_⟩
      by_contra hle
      push Not at hle
      exact Nat.find_min hT_unbdd (by omega : k < j₀) hle
  refine ⟨j₀, hj₀_mem, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_j := abs_le_dyadicFreqScale_of_mem hj
    exact absurd hle_j (Nat.find_min hT_unbdd hlt)
  · cases hj_eq : j with
    | zero => omega
    | succ k =>
      rw [hj_eq, dyadicFreqSet_succ_def, Finset.mem_filter] at hj
      have hj₀_le_k : dyadicFreqScale x r j₀ ≤ dyadicFreqScale x r k := hT_mono (by omega)
      linarith

private lemma real_add_pow_four_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by positivity
  have hid : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by ring
  linarith

private lemma finset_sum_pow_four_weighted_le {ι : Type*} (s : Finset ι) {w a : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (_ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 4 ≤
      (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, (w i) ^ (-3 : ℤ) * (a i) ^ 4 := by
  have hcs1 : (∑ i ∈ s, a i) ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ (Real.sqrt (w i))⁻¹ * a i)
    have hlhs : (∑ i ∈ s, Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ * a i)) = ∑ i ∈ s, a i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq_ne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i hi)).ne'
      field_simp [hsq_ne]
    have hrhs1 : (∑ i ∈ s, Real.sqrt (w i) ^ 2) = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi).le
    have hrhs2 : (∑ i ∈ s, ((Real.sqrt (w i))⁻¹ * a i) ^ 2) =
        ∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (hw i hi).le]
    rwa [hlhs, hrhs1, hrhs2] at hraw
  have hcs2 : (∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2) ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, (w i) ^ (-3 : ℤ) * (a i) ^ 4 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ (Real.sqrt (w i))⁻¹ ^ 3 * (a i) ^ 2)
    have hlhs : (∑ i ∈ s, Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ ^ 3 * (a i) ^ 2)) =
        ∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq_ne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i hi)).ne'
      calc
        Real.sqrt (w i) * ((Real.sqrt (w i))⁻¹ ^ 3 * (a i) ^ 2)
          = (Real.sqrt (w i) ^ 2)⁻¹ * (a i) ^ 2 := by field_simp [hsq_ne]
        _ = (w i)⁻¹ * (a i) ^ 2 := by rw [Real.sq_sqrt (hw i hi).le]
    have hrhs1 : (∑ i ∈ s, Real.sqrt (w i) ^ 2) = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi).le
    have hrhs2 : (∑ i ∈ s, ((Real.sqrt (w i))⁻¹ ^ 3 * (a i) ^ 2) ^ 2) =
        ∑ i ∈ s, (w i) ^ (-3 : ℤ) * (a i) ^ 4 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hwi_ne : w i ≠ 0 := (hw i hi).ne'
      calc
        ((Real.sqrt (w i))⁻¹ ^ 3 * (a i) ^ 2) ^ 2
          = ((Real.sqrt (w i) ^ 2) ^ 3)⁻¹ * (a i) ^ 4 := by ring
        _ = (w i ^ 3)⁻¹ * (a i) ^ 4 := by rw [Real.sq_sqrt (hw i hi).le]
        _ = (w i) ^ (-3 : ℤ) * (a i) ^ 4 := by
            rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rwa [hlhs, hrhs1, hrhs2] at hraw
  have hsum_w_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i hi ↦ (hw i hi).le
  have hsum_mid_nn : 0 ≤ ∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (inv_nonneg.mpr (hw i hi).le) (sq_nonneg _)
  calc
    (∑ i ∈ s, a i) ^ 4
      = ((∑ i ∈ s, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, (w i)⁻¹ * (a i) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, w i) ^ 2 *
          ((∑ i ∈ s, w i) * ∑ i ∈ s, (w i) ^ (-3 : ℤ) * (a i) ^ 4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, (w i) ^ (-3 : ℤ) * (a i) ^ 4 := by ring

private lemma summable_weighted_shellSum_pow_four {r : ℕ} (hr : 1 ≤ r)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    (θ : ℝ) {x : ℝ} (hx : 0 < x) {δ : ℝ} (hδ : 0 < δ)
    (c : ℤ → ℂ) (hc : ∀ m : ℤ, ‖c m‖ ≤ 1) :
    let W : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (-δ)) ^ j
    let shellSum : ℕ → ℂ := fun j ↦
      ∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
        c m * archTwistFourier w θ x r m
    Summable (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4) := by
  intro W shellSum
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let k : ℤ := approxNum r θ
  let F : ℤ → ℂ := fun m ↦ c m * archTwistFourier w θ x r m
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * δ + 4)
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_norm_archTwistFourier_le hw hsupp N₀
  have hW_pos : ∀ j : ℕ, 0 < W j := fun j ↦ pow_pos (Real.rpow_pos_of_pos (by norm_num) _) j
  have hshell_j_bound :
      ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4 ≤
        B * ((2 : ℝ) ^ (3 * δ + 4 - 4 * (N₀ : ℝ))) ^ j := by
    have hT0 : 2 ≤ dyadicFreqScale x r 0 := by
      rw [dyadicFreqScale_def]
      have : 0 ≤ (r : ℝ) / x := by positivity
      linarith
    let C₁ : ℝ := max (C_f * x) (C_f * x * (4 * (r : ℝ) / (x * dyadicFreqScale x r 0)) ^ N₀)
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (mul_pos hCf_pos hx) (le_max_left _ _)
    have hterm_le : ∀ j : ℕ, ‖shellSum j‖ ≤
        (2 * dyadicFreqScale x r j + 1) * (C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) := by
      intro j
      have hcard_le :
          (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ) ≤
            2 * dyadicFreqScale x r j + 1 := by
        have hsub : (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)) ⊆
            Finset.Icc (-⌊dyadicFreqScale x r j⌋) ⌊dyadicFreqScale x r j⌋ := by
          intro m hm
          rw [mem_Icc_floor_iff_abs_le]
          exact abs_le_dyadicFreqScale_of_mem (Finset.mem_filter.mp hm).1
        have hTj_nn : 0 ≤ dyadicFreqScale x r j := by
          rw [dyadicFreqScale_def]; positivity
        have hfl_nn : 0 ≤ ⌊dyadicFreqScale x r j⌋ := Int.floor_nonneg.mpr hTj_nn
        calc
          (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ)
            ≤ ((Finset.Icc (-⌊dyadicFreqScale x r j⌋) ⌊dyadicFreqScale x r j⌋).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = 2 * (⌊dyadicFreqScale x r j⌋ : ℝ) + 1 := by
              rw [Int.card_Icc]
              have hcast :
                  ((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋).toNat : ℝ) =
                    2 * (⌊dyadicFreqScale x r j⌋ : ℝ) + 1 := by
                have hnonneg :
                    0 ≤ ⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ := by omega
                have h1 :
                    ((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋).toNat : ℤ) =
                      ⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ :=
                  Int.toNat_of_nonneg hnonneg
                have h2 :
                    (((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋).toNat : ℤ) : ℝ) =
                      ((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ : ℤ) : ℝ) := by
                  exact_mod_cast h1
                push_cast at h2
                linarith
              exact hcast
          _ ≤ 2 * dyadicFreqScale x r j + 1 := by linarith [Int.floor_le (dyadicFreqScale x r j)]
      have hsingle : ∀ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)),
          ‖F m‖ ≤ C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j := by
        intro m hm
        have hm_set := (Finset.mem_filter.mp hm).1
        dsimp only [F]
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (hc m) (norm_nonneg _)).trans ?_
        rw [one_mul]
        cases hj : j with
        | zero =>
          have h0 := hCf hr θ hx m
          have hbase : (1 : ℝ) ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
            have : 0 ≤ x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by positivity
            linarith
          have hpow1 : (1 : ℝ) ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N₀ :=
            one_le_pow₀ hbase
          simp only [pow_zero, mul_one]
          have hcf_le : C_f * x ≤ C₁ := le_max_left _ _
          nlinarith [norm_nonneg (archTwistFourier w θ x r m)]
        | succ j' =>
          rw [hj, dyadicFreqSet_succ_def, Finset.mem_filter] at hm_set
          have hTj'_ge : 2 ≤ dyadicFreqScale x r j' := by
            rw [dyadicFreqScale_def]
            have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j' := one_le_pow₀ (by norm_num)
            have h2_le : 2 ≤ 2 + (r : ℝ) / x := by
              have : 0 ≤ (r : ℝ) / x := by positivity
              linarith
            nlinarith
          have habs_sub_ge : dyadicFreqScale x r j' / 2 ≤ |(m : ℝ)| - 1 := by
            linarith [hm_set.2]
          have hmax_ge : dyadicFreqScale x r j' / 2 ≤ max (|(m : ℝ)| - 1) 0 :=
            habs_sub_ge.trans (le_max_left _ _)
          have hTj'_eq : dyadicFreqScale x r j' = (2 : ℝ) ^ j' * dyadicFreqScale x r 0 := by
            rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_zero, one_mul]
          have hTj_eq : dyadicFreqScale x r (j' + 1) =
              (2 : ℝ) ^ (j' + 1) * dyadicFreqScale x r 0 := by
            rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_zero, one_mul]
          have hbase_ge :
              (x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) * (2 : ℝ) ^ (j' + 1) ≤
                1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
            have h1 : (x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) * (2 : ℝ) ^ (j' + 1) =
                x * (dyadicFreqScale x r j' / 2) / (r : ℝ) := by
              rw [hTj'_eq, pow_succ']
              field_simp [hr_pos.ne']
              ring
            rw [h1]
            have h2 : x * (dyadicFreqScale x r j' / 2) / (r : ℝ) ≤
                x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by gcongr
            linarith
          have hpow_ge :
              ((x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) * (2 : ℝ) ^ (j' + 1)) ^ N₀ ≤
                (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ N₀ :=
            pow_le_pow_left₀ (by positivity) hbase_ge N₀
          have hcf := hCf hr θ hx m
          have hbase_pos :
              0 < (x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) * (2 : ℝ) ^ (j' + 1) := by
            positivity
          have hstep1 :
              ‖archTwistFourier w θ x r m‖ *
                ((x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) * (2 : ℝ) ^ (j' + 1)) ^ N₀ ≤
                C_f * x :=
            (mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)).trans hcf
          rw [← le_div_iff₀ (pow_pos hbase_pos N₀), mul_pow] at hstep1
          refine hstep1.trans ?_
          have hrpow_eq :
              (((2 : ℝ) ^ (j' + 1)) ^ N₀)⁻¹ = ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ (j' + 1) := by
            rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((j' + 1) * N₀),
              ← Real.rpow_neg (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(N₀ : ℝ))) (j' + 1),
              ← Real.rpow_mul (by norm_num)]
            congr 1
            push_cast
            ring
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, hrpow_eq]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
          have hinv_eq : ((x * dyadicFreqScale x r 0 / (4 * (r : ℝ))) ^ N₀)⁻¹ =
              (4 * (r : ℝ) / (x * dyadicFreqScale x r 0)) ^ N₀ := by
            rw [← inv_pow, inv_div]
          rw [hinv_eq]
          exact le_max_right _ _
      calc
        ‖shellSum j‖ ≤ ∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)), ‖F m‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)),
              C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j := Finset.sum_le_sum hsingle
        _ = (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ) *
              (C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * dyadicFreqScale x r j + 1) * (C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
    let C₂ : ℝ := (3 * dyadicFreqScale x r 0 * C₁) ^ 4
    refine ⟨C₂, by positivity, fun j ↦ ?_⟩
    have hTj_eq : dyadicFreqScale x r j = (2 : ℝ) ^ j * dyadicFreqScale x r 0 := by
      rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_zero, one_mul]
    have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hlin_le : 2 * dyadicFreqScale x r j + 1 ≤ 3 * dyadicFreqScale x r 0 * (2 : ℝ) ^ j := by
      rw [hTj_eq]
      nlinarith
    have hnorm_j : ‖shellSum j‖ ≤
        (3 * dyadicFreqScale x r 0 * C₁) * ((2 : ℝ) ^ (1 - (N₀ : ℝ))) ^ j := by
      calc
        ‖shellSum j‖ ≤ (2 * dyadicFreqScale x r j + 1) * (C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) :=
          hterm_le j
        _ ≤ (3 * dyadicFreqScale x r 0 * (2 : ℝ) ^ j) * (C₁ * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) :=
          mul_le_mul_of_nonneg_right hlin_le (by positivity)
        _ = (3 * dyadicFreqScale x r 0 * C₁) *
              ((2 : ℝ) ^ j * ((2 : ℝ) ^ (-(N₀ : ℝ))) ^ j) := by ring
        _ = (3 * dyadicFreqScale x r 0 * C₁) * ((2 : ℝ) ^ (1 - (N₀ : ℝ))) ^ j := by
          congr 1
          rw [← mul_pow]
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    have hW_inv3 : (W j) ^ (-3 : ℤ) = ((2 : ℝ) ^ (3 * δ)) ^ j := by
      dsimp only [W]
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ * (j : ℝ))) 3, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (3 * δ)) j,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    calc
      (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4
        ≤ ((2 : ℝ) ^ (3 * δ)) ^ j *
            ((3 * dyadicFreqScale x r 0 * C₁) * ((2 : ℝ) ^ (1 - (N₀ : ℝ))) ^ j) ^ 4 := by
          rw [hW_inv3]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_j 4) (by positivity)
      _ = C₂ * (((2 : ℝ) ^ (3 * δ)) ^ j * (((2 : ℝ) ^ (1 - (N₀ : ℝ))) ^ j) ^ 4) := by
          dsimp only [C₂]
          ring
      _ = C₂ * ((2 : ℝ) ^ (3 * δ + 4 - 4 * (N₀ : ℝ))) ^ j := by
          congr 1
          rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (3 * δ)) j, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - (N₀ : ℝ))) (j * 4), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _) j,
            ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
  obtain ⟨B, hB_pos, hB⟩ := hshell_j_bound
  have hgeom_lt : (2 : ℝ) ^ (3 * δ + 4 - 4 * (N₀ : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (zpow_nonneg (hW_pos j).le _) (pow_nonneg (norm_nonneg _) 4)) hB
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hgeom_lt).mul_left B)

/-- **Dyadic Hölder decomposition**: for $r \ge 1$, $C^\infty$ weight
$w$ supported in $[0, 1]$, $x > 0$, $\theta \in \mathbb{R}$, $\chi \bmod r$, and $\delta > 0$,
setting $W_j = (2^{-\delta})^j$ and $\mathcal{W} = \sum_{j \ge 0} W_j$, we have
$|\sum_{1 \le n \le x} \chi(n) e(n\theta) w(n/x)|^4 \le
8 |\sum_{q \in \mathbb{Z}} \hat{f}_{r,\chi}((-k+qr)/r)\hat{f}_\infty((-k+qr)/r)|^4 +
8 \mathcal{W}^3 \sum_{j \ge 0} W_j^{-3} |\sum_{m \in I_j,\, m \not\equiv -k \bmod r}
\hat{f}_{r,\chi}(m/r)\hat{f}_\infty(m/r)|^4$. -/
theorem norm_weightedMixedCharSum_pow_four_le_dyadic {r : ℕ} (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ r) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (θ : ℝ) {x : ℝ} (hx : 0 < x)
    {δ : ℝ} (hδ : 0 < δ) :
    let W : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (-δ)) ^ j
    let shellSum : ℕ → ℂ := fun j ↦
      ∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
        modTwistFourier r χ θ m * archTwistFourier w θ x r m
    Summable (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4) ∧
      ‖weightedMixedCharSum χ w θ x‖ ^ 4 ≤
        8 * ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4 +
          8 * (∑' j : ℕ, W j) ^ 3 *
            ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4 := by
  intro W shellSum
  let k : ℤ := approxNum r θ
  let F : ℤ → ℂ := fun m ↦ modTwistFourier r χ θ m * archTwistFourier w θ x r m
  have hF_sum : Summable F :=
    summable_modTwistFourier_mul_archTwistFourier hr χ hw hsupp θ hx
  have hF_norm_sum : Summable (fun m : ℤ ↦ ‖F m‖) := hF_sum.norm
  -- Split `ℤ` into `{m | r ∣ k + m}` and `{m | ¬ (r ∣ k + m)}`.
  have hsplit_dvd :
      (∑' m : ℤ, F m) =
        (∑' m : {m : ℤ // (r : ℤ) ∣ k + m}, F m.1) +
          ∑' m : {m : ℤ // ¬ ((r : ℤ) ∣ k + m)}, F m.1 := by
    exact (Summable.tsum_subtype_add_tsum_subtype_compl hF_sum {m : ℤ | (r : ℤ) ∣ k + m}).symm
  -- Reindex the congruent part by `q ↦ -k + q * r`.
  let congEquiv : ℤ ≃ {m : ℤ // (r : ℤ) ∣ k + m} :=
    { toFun := fun q ↦ ⟨-k + q * (r : ℤ), ⟨q, by ring⟩⟩
      invFun := fun m ↦ (k + m.1) / (r : ℤ)
      left_inv := fun q ↦ by
        simp only
        have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        rw [show k + (-k + q * (r : ℤ)) = (r : ℤ) * q by ring, Int.mul_ediv_cancel_left _ hr0]
      right_inv := fun m ↦ by
        ext
        simp only
        obtain ⟨q, hq⟩ := m.2
        have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        rw [hq, Int.mul_ediv_cancel_left _ hr0]
        linarith }
  have hcong_eq :
      (∑' m : {m : ℤ // (r : ℤ) ∣ k + m}, F m.1) =
        ∑' q : ℤ, F (-k + q * (r : ℤ)) :=
    (congEquiv.tsum_eq fun m ↦ F m.1).symm
  -- Reindex the non-congruent part over dyadic shells `j : ℕ`.
  let shellSigmaEquiv :
      (Σ j : ℕ, {m : ℤ // m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))}) ≃
        {m : ℤ // ¬ ((r : ℤ) ∣ k + m)} :=
    { toFun := fun p ↦ ⟨p.2.1, (Finset.mem_filter.mp p.2.2).2⟩
      invFun := fun m ↦
        ⟨(exists_unique_mem_dyadicFreqSet hx r m.1).choose,
          ⟨m.1, Finset.mem_filter.mpr
            ⟨(exists_unique_mem_dyadicFreqSet hx r m.1).choose_spec.1, m.2⟩⟩⟩
      left_inv := fun p ↦ by
        obtain ⟨j, ⟨m, hm⟩⟩ := p
        obtain ⟨hj_mem, hnot⟩ := Finset.mem_filter.mp hm
        have hj_eq : (exists_unique_mem_dyadicFreqSet hx r m).choose = j :=
          ((exists_unique_mem_dyadicFreqSet hx r m).choose_spec.2 j hj_mem).symm
        subst hj_eq
        rfl
      right_inv := fun m ↦ by ext; rfl }
  have hnoncong_sum :
      Summable fun p : Σ j : ℕ,
          {m : ℤ // m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))} ↦
        F p.2.1 :=
    shellSigmaEquiv.summable_iff.mpr (hF_sum.subtype _)
  have hnoncong_eq :
      (∑' m : {m : ℤ // ¬ ((r : ℤ) ∣ k + m)}, F m.1) =
        ∑' j : ℕ, shellSum j := by
    rw [← shellSigmaEquiv.tsum_eq]
    change (∑' p : Σ j : ℕ,
        {m : ℤ // m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))}, F p.2.1) =
      ∑' j : ℕ, shellSum j
    rw [Summable.tsum_sigma hnoncong_sum]
    refine tsum_congr fun j ↦ ?_
    rw [tsum_fintype]
    dsimp only [shellSum, k, F]
    exact Finset.sum_coe_sort
      ((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)))
      (fun m ↦ modTwistFourier r χ θ m * archTwistFourier w θ x r m)
  have hshell_norm_sum : Summable (fun j : ℕ ↦ ‖shellSum j‖) := by
    have hnoncong_norm :
        Summable fun p : Σ j : ℕ,
            {m : ℤ // m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))} ↦
          ‖F p.2.1‖ :=
      shellSigmaEquiv.summable_iff.mpr (hF_norm_sum.subtype _)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (Summable.sigma hnoncong_norm)
    dsimp only [shellSum, k]
    rw [tsum_fintype, ← Finset.sum_coe_sort]
    exact norm_sum_le _ _
  have hW_pos : ∀ j : ℕ, 0 < W j := fun j ↦ pow_pos (Real.rpow_pos_of_pos (by norm_num) _) j
  have hW_sum : Summable W :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hweighted_sum : Summable (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4) :=
    summable_weighted_shellSum_pow_four hr hw hsupp θ hx hδ
      (fun m ↦ modTwistFourier r χ θ m) (fun m ↦ norm_modTwistFourier_le_one hr χ θ m)
  -- Take the limit of finite-prefix Hölder inequalities.
  have hholder_tsum :
      ‖∑' j : ℕ, shellSum j‖ ^ 4 ≤
        (∑' j : ℕ, W j) ^ 3 * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4 := by
    have hnorm_le_tsum : ‖∑' j : ℕ, shellSum j‖ ≤ ∑' j : ℕ, ‖shellSum j‖ :=
      norm_tsum_le_tsum_norm hshell_norm_sum
    have hpow4_le : ‖∑' j : ℕ, shellSum j‖ ^ 4 ≤ (∑' j : ℕ, ‖shellSum j‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le_tsum 4
    have hlim_lhs :
        Filter.Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, ‖shellSum j‖) ^ 4)
          Filter.atTop (nhds ((∑' j : ℕ, ‖shellSum j‖) ^ 4)) :=
      (hshell_norm_sum.hasSum.tendsto_sum_nat).pow 4
    have hlim_rhs :
        Filter.Tendsto
          (fun n : ℕ ↦ (∑ j ∈ Finset.range n, W j) ^ 3 *
            ∑ j ∈ Finset.range n, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4)
          Filter.atTop
          (nhds ((∑' j : ℕ, W j) ^ 3 * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4)) :=
      ((hW_sum.hasSum.tendsto_sum_nat).pow 3).mul hweighted_sum.hasSum.tendsto_sum_nat
    have hfin_le :
        ∀ n : ℕ, (∑ j ∈ Finset.range n, ‖shellSum j‖) ^ 4 ≤
          (∑ j ∈ Finset.range n, W j) ^ 3 *
            ∑ j ∈ Finset.range n, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4 :=
      fun n ↦ finset_sum_pow_four_weighted_le (Finset.range n)
        (fun j _ ↦ hW_pos j) (fun _ _ ↦ norm_nonneg _)
    exact hpow4_le.trans (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.of_forall hfin_le))
  refine ⟨hweighted_sum, ?_⟩
  rw [weightedMixedCharSum_eq_tsum_fourier hr χ hw hsupp θ hx]
  change ‖∑' m : ℤ, F m‖ ^ 4 ≤ _
  rw [hsplit_dvd, hcong_eq, hnoncong_eq]
  have htri : ‖(∑' q : ℤ, F (-k + q * (r : ℤ))) + ∑' j : ℕ, shellSum j‖ ≤
      ‖∑' q : ℤ, F (-k + q * (r : ℤ))‖ + ‖∑' j : ℕ, shellSum j‖ :=
    norm_add_le _ _
  calc
    ‖(∑' q : ℤ, F (-k + q * (r : ℤ))) + ∑' j : ℕ, shellSum j‖ ^ 4
      ≤ (‖∑' q : ℤ, F (-k + q * (r : ℤ))‖ + ‖∑' j : ℕ, shellSum j‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 4
    _ ≤ 8 * (‖∑' q : ℤ, F (-k + q * (r : ℤ))‖ ^ 4 + ‖∑' j : ℕ, shellSum j‖ ^ 4) :=
        real_add_pow_four_le _ _
    _ ≤ 8 * (‖∑' q : ℤ, F (-k + q * (r : ℤ))‖ ^ 4 +
          (∑' j : ℕ, W j) ^ 3 * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4) := by
        gcongr
    _ = 8 * ‖∑' q : ℤ, F (-k + q * (r : ℤ))‖ ^ 4 +
          8 * (∑' j : ℕ, W j) ^ 3 * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum j‖ ^ 4 := by
        ring

private lemma norm_sq_eq_re_mul_star_complex (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Fourth-moment character orthogonality on a dyadic shell**: for any
$C^\infty$ weight $w$ supported in $[0, 1]$ and any $A \in \mathbb{N}$, there exists $C_A > 0$
depending only on $w$ and $A$ such that for every prime $r$, $\theta \in \mathbb{R}$, $x > 0$,
and $j \in \mathbb{N}$,
$$\mathbb{E}_{\chi \bmod r} \left|\sum_{\substack{m \in I_j \\ m \not\equiv -k \bmod r}}
\frac{\chi(k + m)^{-1}}{r^{1/2}} \hat{f}_\infty\left(\frac{m}{r}\right)\right|^4 \le
C_A \left(\frac{x}{1 + (T_j x / r)^A \mathbf{1}_{j \ge 1}}\right)^4 \frac{1}{r^2}
\mathcal{N}_4(I_j).$$ -/
theorem charAvg_dyadicShell_pow_four_le {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hsupp : tsupport w ⊆ Set.Icc 0 1) (A : ℕ) :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ {r : ℕ}, r.Prime → ∀ (θ : ℝ) {x : ℝ}, 0 < x → ∀ (j : ℕ),
        charAvg r (fun χ : DirichletCharacter ℂ r ↦
          ‖∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
            χ ((approxNum r θ + m : ℤ) : ZMod r)⁻¹ *
              ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)‖ ^ 4) ≤
          C_A * (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
            ((r : ℝ) ^ 2)⁻¹ * (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ) := by
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_norm_archTwistFourier_le hw hsupp A
  refine ⟨(2 * 4 ^ A * C_f) ^ 4, by positivity, ?_⟩
  intro r hr θ x hx j
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : NeZero (Monoid.exponent (ZMod r)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod r)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hcard_units : (Nat.card (ZMod r)ˣ : ℂ) = ((r : ℝ) - 1 : ℝ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_sub hr.one_le,
      Nat.cast_one]
  let k : ℤ := approxNum r θ
  let I' : Finset ℤ := (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))
  let a : ℤ → ZMod r := fun m ↦ ((k + m : ℤ) : ZMod r)
  have ha_unit : ∀ m ∈ I', IsUnit (a m) := by
    intro m hm
    have hnot : ¬ ((r : ℤ) ∣ k + m) := (Finset.mem_filter.mp hm).2
    refine Ne.isUnit fun ha0 ↦ hnot ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k + m) r).mp ha0
  have hχ_inv (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : m ∈ I') :
      χ (a m)⁻¹ = χ⁻¹ (a m) := by
    obtain ⟨u, hu⟩ := ha_unit m hm
    rw [← hu, ← Units.val_inv_eq_inv_val, MulChar.inv_apply_unit]
  -- Factor out `(Real.sqrt r)⁻¹` and expand the fourth power via character orthogonality.
  let S (χ : DirichletCharacter ℂ r) : ℂ :=
    ∑ m ∈ I', χ⁻¹ (a m) * archTwistFourier w θ x r m
  have hfactor (χ : DirichletCharacter ℂ r) :
      ‖∑ m ∈ I', χ (a m)⁻¹ * ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)‖ ^ 4 =
        ((r : ℝ) ^ 2)⁻¹ * ‖S χ‖ ^ 4 := by
    have hsum_eq :
        (∑ m ∈ I', χ (a m)⁻¹ * ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)) =
          ((Real.sqrt r : ℂ)⁻¹) * S χ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hχ_inv χ m hm]
      ring
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hr_pos), mul_pow, inv_pow,
      show (Real.sqrt r) ^ 4 = (Real.sqrt r ^ 2) ^ 2 by ring, Real.sq_sqrt hr_pos.le]
  have hfactor' :
      (fun χ : DirichletCharacter ℂ r ↦
        ‖∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
          χ ((approxNum r θ + m : ℤ) : ZMod r)⁻¹ *
            ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)‖ ^ 4) =
      fun χ : DirichletCharacter ℂ r ↦ ((r : ℝ) ^ 2)⁻¹ * ‖S χ‖ ^ 4 :=
    funext hfactor
  rw [hfactor', charAvg_mul_left]
  have hexpand (χ : DirichletCharacter ℂ r) :
      ‖S χ‖ ^ 4 =
        (∑ q ∈ (I' ×ˢ I') ×ˢ (I' ×ˢ I'),
          (χ (a q.2.1 * a q.2.2) * χ⁻¹ (a q.1.1 * a q.1.2)) *
            (archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
              star (archTwistFourier w θ x r q.2.1) *
              star (archTwistFourier w θ x r q.2.2))).re := by
    have hpow4 : ‖S χ‖ ^ 4 = ‖S χ ^ 2‖ ^ 2 := by rw [norm_pow, ← pow_mul]
    have hsq : S χ ^ 2 =
        ∑ p ∈ I' ×ˢ I', χ⁻¹ (a p.1 * a p.2) *
          (archTwistFourier w θ x r p.1 * archTwistFourier w θ x r p.2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul]
      ring
    rw [hpow4, norm_sq_eq_re_mul_star_complex, hsq, star_sum, Finset.sum_mul_sum,
      ← Finset.sum_product']
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul, star_mul, MulChar.star_inv_apply_complex]
    ring
  simp_rw [hexpand]
  rw [charAvg_def, ← Complex.re_sum, Finset.sum_comm]
  have horth :
      (∑ q ∈ (I' ×ˢ I') ×ˢ (I' ×ˢ I'),
        ∑ χ : DirichletCharacter ℂ r,
          (χ (a q.2.1 * a q.2.2) * χ⁻¹ (a q.1.1 * a q.1.2)) *
            (archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
              star (archTwistFourier w θ x r q.2.1) *
              star (archTwistFourier w θ x r q.2.2))) =
      (((r : ℝ) - 1 : ℝ) : ℂ) *
        ∑ q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter
            (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
          archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
            star (archTwistFourier w θ x r q.2.1) *
            star (archTwistFourier w θ x r q.2.2) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.sum_mul]
    have hq11 : q.1.1 ∈ I' := (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1
    have hq12 : q.1.2 ∈ I' := (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2
    have hunit_prod : IsUnit (a q.1.1 * a q.1.2) :=
      (ha_unit q.1.1 hq11).mul (ha_unit q.1.2 hq12)
    rw [MulChar.sum_mul_inv_apply_of_isUnit (a q.2.1 * a q.2.2) hunit_prod, hcard_units]
    split_ifs <;> ring
  rw [horth, Complex.re_ofReal_mul]
  have hne : (r : ℝ) - 1 ≠ 0 := by linarith
  rw [inv_mul_cancel_left₀ hne]
  have hfilt_eq :
      ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2) =
        ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
          ((k : ZMod r) *
            ((q.1.1 : ZMod r) + (q.1.2 : ZMod r) - (q.2.1 : ZMod r) - (q.2.2 : ZMod r))) =
            ((q.2.1 : ZMod r) * (q.2.2 : ZMod r) - (q.1.1 : ZMod r) * (q.1.2 : ZMod r))) := by
    refine Finset.filter_congr fun q _ ↦ ?_
    dsimp only [a]
    push_cast
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  -- Bound `‖archTwistFourier w θ x r m‖` uniformly on `I'`.
  have harch_bound : ∀ m ∈ I',
      ‖archTwistFourier w θ x r m‖ ≤
        (2 * 4 ^ A * C_f) *
          (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) := by
    intro m hm
    have hm_set := (Finset.mem_filter.mp hm).1
    cases hj : j with
    | zero =>
      simp only [Nat.not_le.mpr zero_lt_one, ↓reduceIte, add_zero, div_one]
      have h0 := hCf hr.one_le θ hx m
      have hbase : (1 : ℝ) ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
        have : 0 ≤ x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by positivity
        linarith
      have hpow1 : (1 : ℝ) ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A := one_le_pow₀ hbase
      have hnorm_le : ‖archTwistFourier w θ x r m‖ ≤ C_f * x := by
        nlinarith [norm_nonneg (archTwistFourier w θ x r m)]
      have h24A : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ A := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ A := one_le_pow₀ (by norm_num)
        linarith
      calc
        ‖archTwistFourier w θ x r m‖ ≤ 1 * (C_f * x) := by rwa [one_mul]
        _ ≤ (2 * (4 : ℝ) ^ A) * (C_f * x) :=
            mul_le_mul_of_nonneg_right h24A (by positivity)
        _ = 2 * 4 ^ A * C_f * x := by ring
    | succ j' =>
      simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte]
      rw [hj, dyadicFreqSet_succ_def, Finset.mem_filter] at hm_set
      have hTj'_ge : 2 ≤ dyadicFreqScale x r j' := by
        rw [dyadicFreqScale_def]
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j' := one_le_pow₀ (by norm_num)
        have h2_le : 2 ≤ 2 + (r : ℝ) / x := by
          have : 0 ≤ (r : ℝ) / x := by positivity
          linarith
        nlinarith
      have hTj_eq : dyadicFreqScale x r (j' + 1) = 2 * dyadicFreqScale x r j' := by
        rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_succ']
        ring
      have hmax_ge : dyadicFreqScale x r (j' + 1) / 4 ≤ max (|(m : ℝ)| - 1) 0 := by
        have h1 : dyadicFreqScale x r (j' + 1) / 4 ≤ |(m : ℝ)| - 1 := by
          rw [hTj_eq]
          linarith [hm_set.2]
        exact h1.trans (le_max_left _ _)
      let y : ℝ := dyadicFreqScale x r (j' + 1) * x / (r : ℝ)
      have hy_nn : 0 ≤ y := by
        dsimp only [y]
        rw [dyadicFreqScale_def]
        positivity
      have hbase_ge : (1 + y) / 4 ≤ 1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by
        have h1 : y / 4 = x * (dyadicFreqScale x r (j' + 1) / 4) / (r : ℝ) := by
          dsimp only [y]
          ring
        have h2 : x * (dyadicFreqScale x r (j' + 1) / 4) / (r : ℝ) ≤
            x * max (|(m : ℝ)| - 1) 0 / (r : ℝ) := by gcongr
        linarith
      have hpow_A : 1 + y ^ A ≤ 2 * (1 + y) ^ A := by
        have hstep_all : ∀ m : ℕ, 1 + y ^ (m + 1) ≤ (1 + y) ^ (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            calc
              1 + y ^ (k + 2)
                ≤ (1 + y ^ (k + 1)) * (1 + y) := by
                  have hmul : (1 + y ^ (k + 1)) * (1 + y) - (1 + y ^ (k + 2)) =
                      y + y ^ (k + 1) := by ring
                  have hnn : 0 ≤ y + y ^ (k + 1) := by positivity
                  linarith
              _ ≤ (1 + y) ^ (k + 1) * (1 + y) :=
                  mul_le_mul_of_nonneg_right ih (by linarith)
              _ = (1 + y) ^ (k + 2) := by ring
        cases A with
        | zero => norm_num
        | succ n =>
          linarith [hstep_all n, pow_nonneg (by linarith : 0 ≤ 1 + y) (n + 1)]
      have hpow_ge :
          (1 + y ^ A) / (2 * 4 ^ A) ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A := by
        calc
          (1 + y ^ A) / (2 * 4 ^ A)
            ≤ (2 * (1 + y) ^ A) / (2 * 4 ^ A) := by gcongr
          _ = ((1 + y) / 4) ^ A := by
              rw [div_pow, mul_div_mul_left _ _ (by norm_num)]
          _ ≤ (1 + x * max (|(m : ℝ)| - 1) 0 / (r : ℝ)) ^ A :=
              pow_le_pow_left₀ (by positivity) hbase_ge A
      have hcf := hCf hr.one_le θ hx m
      have hstep : ‖archTwistFourier w θ x r m‖ * ((1 + y ^ A) / (2 * 4 ^ A)) ≤ C_f * x :=
        (mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)).trans hcf
      have hden_pos : 0 < 1 + y ^ A := by positivity
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hstep
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      linarith
  have hre_le :
      Complex.re (∑ q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter
          (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
        archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
          star (archTwistFourier w θ x r q.2.1) *
          star (archTwistFourier w θ x r q.2.2)) ≤
      (2 * 4 ^ A * C_f) ^ 4 *
        (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
        (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hM_nn : 0 ≤ (2 * 4 ^ A * C_f) *
        (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) := by
      have hTj_nn : 0 ≤ dyadicFreqScale x r j := by rw [dyadicFreqScale_def]; positivity
      split_ifs <;> positivity
    have hquad_le :
        ∀ q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
          ‖archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
            star (archTwistFourier w θ x r q.2.1) *
            star (archTwistFourier w θ x r q.2.2)‖ ≤
          ((2 * 4 ^ A * C_f) *
            (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0))) ^ 4 := by
      intro q hq
      have hq_mem := (Finset.mem_filter.mp hq).1
      have hq11 := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).1).1
      have hq12 := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).1).2
      have hq21 := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).2).1
      have hq22 := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).2).2
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star,
        show ∀ z : ℝ, z ^ 4 = z * z * z * z from fun z ↦ by ring]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (harch_bound q.1.1 hq11) (harch_bound q.1.2 hq12)
          (norm_nonneg _) hM_nn)
          (harch_bound q.2.1 hq21) (norm_nonneg _) (mul_nonneg hM_nn hM_nn))
        (harch_bound q.2.2 hq22) (norm_nonneg _) (mul_nonneg (mul_nonneg hM_nn hM_nn) hM_nn)
    calc
      ∑ q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
          ‖archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
            star (archTwistFourier w θ x r q.2.1) *
            star (archTwistFourier w θ x r q.2.2)‖
        ≤ ∑ _q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
            ((2 * 4 ^ A * C_f) *
              (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0))) ^ 4 :=
          Finset.sum_le_sum hquad_le
      _ = ((((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter
            (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2)).card : ℝ) *
            ((2 * 4 ^ A * C_f) *
              (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0))) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * 4 ^ A * C_f) ^ 4 *
            (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
            (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) := by
          rw [hfilt_eq]
          change (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) * _ = _
          ring
  calc
    ((r : ℝ) ^ 2)⁻¹ *
        Complex.re (∑ q ∈ ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter
            (fun q ↦ a q.2.1 * a q.2.2 = a q.1.1 * a q.1.2),
          archTwistFourier w θ x r q.1.1 * archTwistFourier w θ x r q.1.2 *
            star (archTwistFourier w θ x r q.2.1) *
            star (archTwistFourier w θ x r q.2.2))
      ≤ ((r : ℝ) ^ 2)⁻¹ * ((2 * 4 ^ A * C_f) ^ 4 *
          (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
          (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ)) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = (2 * 4 ^ A * C_f) ^ 4 *
          (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
          ((r : ℝ) ^ 2)⁻¹ * (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) := by ring

/-- **Complete dyadic fourth-moment reduction**: for any $C^\infty$ weight $w$ supported in
$[0, 1]$, $\delta > 0$, and $A \in \mathbb{N}$ with $4 + 3\delta < 4 A$, there exists $C > 0$
depending only on $w, \delta, A$ such that for every prime $r$, $\theta \in \mathbb{R}$, and
$x > 0$, the character-averaged fourth moment is bounded by the congruent residue-class
contribution plus the $j$-series of $\mathcal{N}_4(I_j)$. -/
theorem exists_charAvg_norm_weightedMixedCharSum_pow_four_le_dyadic
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : tsupport w ⊆ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) {A : ℕ} (hA : 4 + 3 * δ < 4 * (A : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ}, r.Prime → ∀ (θ : ℝ) {x : ℝ}, 0 < x →
        let W : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (-δ)) ^ j
        let term : ℕ → ℝ := fun j ↦
          (W j) ^ (-3 : ℤ) *
            (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
            ((r : ℝ) ^ 2)⁻¹ * (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ)
        Summable term ∧
          charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4) ≤
            8 * charAvg r (fun χ ↦ ‖∑' q : ℤ,
              modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
                archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) +
              C * ∑' j : ℕ, term j := by
  obtain ⟨C_A, hCA_pos, hCA⟩ := charAvg_dyadicShell_pow_four_le hw hsupp A
  let Wsum : ℝ := ∑' j : ℕ, ((2 : ℝ) ^ (-δ)) ^ j
  have hW_sum : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (-δ)) ^ j) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hWsum_pos : 0 < Wsum := by
    have h0 : ((2 : ℝ) ^ (-δ)) ^ 0 = 1 := pow_zero _
    exact (by norm_num : (0 : ℝ) < 1).trans_le
      (h0 ▸ Summable.le_tsum hW_sum 0 fun _ _ ↦ pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
  refine ⟨8 * Wsum ^ 3 * C_A, by positivity, ?_⟩
  intro r hr θ x hx W term
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  let k : ℤ := approxNum r θ
  let shellSum (χ : DirichletCharacter ℂ r) (j : ℕ) : ℂ :=
    ∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)),
      modTwistFourier r χ θ m * archTwistFourier w θ x r m
  let rawShellSum (χ : DirichletCharacter ℂ r) (j : ℕ) : ℂ :=
    ∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)),
      χ ((k + m : ℤ) : ZMod r)⁻¹ * ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)
  have hshell_le_raw (χ : DirichletCharacter ℂ r) (j : ℕ) :
      ‖shellSum χ j‖ ^ 4 ≤ ‖rawShellSum χ j‖ ^ 4 := by
    have heq : shellSum χ j = gaussNormFactor χ * rawShellSum χ j := by
      dsimp only [shellSum, rawShellSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [modTwistFourier_eq_of_not_dvd hr χ θ m (Finset.mem_filter.mp hm).2]
      ring
    rw [heq, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 4)
      (pow_le_one₀ (norm_nonneg _) (norm_gaussNormFactor_le_one hr χ))
  have hterm_nn : ∀ j : ℕ, 0 ≤ term j := fun j ↦ by
    dsimp only [term, W]
    positivity
  have hterm_sum : Summable term := by
    have hT0 : 2 ≤ dyadicFreqScale x r 0 := by
      rw [dyadicFreqScale_def]
      have : 0 ≤ (r : ℝ) / x := by positivity
      linarith
    let K₀ : ℝ := max 1 (((r : ℝ) / (x * dyadicFreqScale x r 0)) ^ (4 * A))
    have hK₀_ge : 1 ≤ K₀ := le_max_left _ _
    have hK₀_pos : 0 < K₀ := by positivity
    let C₁ : ℝ := 81 * (dyadicFreqScale x r 0) ^ 4 * ((r : ℝ) ^ 2)⁻¹ * (x ^ 4 * K₀)
    refine Summable.of_nonneg_of_le hterm_nn (fun j ↦ ?_)
      ((summable_geometric_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 * δ + 4 - 4 * (A : ℝ)))
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
          (by linarith : 3 * δ + 4 - 4 * (A : ℝ) < 0))).mul_left C₁)
    have hTj_eq : dyadicFreqScale x r j = (2 : ℝ) ^ j * dyadicFreqScale x r 0 := by
      rw [dyadicFreqScale_def, dyadicFreqScale_def, pow_zero, one_mul]
    have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hcard_le : (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) ≤
        81 * (dyadicFreqScale x r 0) ^ 4 * ((2 : ℝ) ^ j) ^ 4 := by
      have hsub : (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m)) ⊆
          Finset.Icc (-⌊dyadicFreqScale x r j⌋) ⌊dyadicFreqScale x r j⌋ := by
        intro m hm
        rw [mem_Icc_floor_iff_abs_le]
        exact abs_le_dyadicFreqScale_of_mem (Finset.mem_filter.mp hm).1
      have hTj_nn : 0 ≤ dyadicFreqScale x r j := by
        rw [dyadicFreqScale_def]; positivity
      have hfl_nn : 0 ≤ ⌊dyadicFreqScale x r j⌋ := Int.floor_nonneg.mpr hTj_nn
      have hI'_card :
          (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ) ≤
            3 * dyadicFreqScale x r 0 * (2 : ℝ) ^ j := by
        calc
          (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ)
            ≤ ((Finset.Icc (-⌊dyadicFreqScale x r j⌋) ⌊dyadicFreqScale x r j⌋).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = 2 * (⌊dyadicFreqScale x r j⌋ : ℝ) + 1 := by
              rw [Int.card_Icc]
              have hnonneg :
                  0 ≤ ⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ := by omega
              have h1 : ((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋).toNat : ℤ) =
                  ⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ :=
                Int.toNat_of_nonneg hnonneg
              have h2 :
                  (((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋).toNat : ℤ) : ℝ) =
                    ((⌊dyadicFreqScale x r j⌋ + 1 - -⌊dyadicFreqScale x r j⌋ : ℤ) : ℝ) := by
                exact_mod_cast h1
              push_cast at h2
              linarith
          _ ≤ 2 * dyadicFreqScale x r j + 1 := by linarith [Int.floor_le (dyadicFreqScale x r j)]
          _ ≤ 3 * dyadicFreqScale x r 0 * (2 : ℝ) ^ j := by
              rw [hTj_eq]; nlinarith
      have hN4_card : (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) ≤
          (((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card : ℝ) ^ 4 := by
        have hnat : dualQuadCongCount r k (dyadicFreqSet x r j) ≤
            ((dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ k + m))).card ^ 4 := by
          rw [dualQuadCongCount_def]
          refine (Finset.card_filter_le _ _).trans_eq ?_
          simp only [Finset.card_product]
          ring
        exact_mod_cast hnat
      calc
        (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ)
          ≤ (3 * dyadicFreqScale x r 0 * (2 : ℝ) ^ j) ^ 4 :=
            hN4_card.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hI'_card 4)
        _ = 81 * (dyadicFreqScale x r 0) ^ 4 * ((2 : ℝ) ^ j) ^ 4 := by ring
    have hfrac_le :
        (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 ≤
          x ^ 4 * K₀ * (((2 : ℝ) ^ j) ^ (4 * A))⁻¹ := by
      cases hj : j with
      | zero =>
        simp only [Nat.not_le.mpr zero_lt_one, ↓reduceIte, add_zero, div_one, pow_zero, one_pow,
          inv_one, mul_one]
        nlinarith [pow_pos hx 4]
      | succ j' =>
        simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte]
        let D : ℝ := dyadicFreqScale x r (j' + 1) * x / (r : ℝ)
        have hD_pos : 0 < D := by
          dsimp only [D]
          rw [dyadicFreqScale_def]
          positivity
        have hbase_le : x / (1 + D ^ A) ≤ x / D ^ A :=
          div_le_div_of_nonneg_left hx.le (pow_pos hD_pos A) (by linarith)
        have hpow4_le : (x / (1 + D ^ A)) ^ 4 ≤ (x / D ^ A) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hbase_le 4
        have hD_inv : D⁻¹ = ((r : ℝ) / (x * dyadicFreqScale x r 0)) * ((2 : ℝ) ^ (j' + 1))⁻¹ := by
          dsimp only [D]
          rw [← hj, hTj_eq, hj, inv_div]
          have hT0_ne : dyadicFreqScale x r 0 ≠ 0 := by linarith
          have h2_ne : ((2 : ℝ) ^ (j' + 1)) ≠ 0 := by positivity
          field_simp [hx.ne', hr_pos.ne', hT0_ne, h2_ne]
        have hpow_eq :
            (x / D ^ A) ^ 4 =
              x ^ 4 * ((r : ℝ) / (x * dyadicFreqScale x r 0)) ^ (4 * A) *
                (((2 : ℝ) ^ (j' + 1)) ^ (4 * A))⁻¹ := by
          rw [div_eq_mul_inv, ← inv_pow, hD_inv, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
            inv_pow]
          have h4A : A * 4 = 4 * A := Nat.mul_comm A 4
          rw [h4A]
          ring
        refine hpow4_le.trans ?_
        rw [hpow_eq]
        have hright_le : ((r : ℝ) / (x * dyadicFreqScale x r 0)) ^ (4 * A) ≤ K₀ :=
          le_max_right _ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hright_le (pow_nonneg hx.le 4)) (by positivity)
    have hW_inv3 : (W j) ^ (-3 : ℤ) = ((2 : ℝ) ^ (3 * δ)) ^ j := by
      dsimp only [W]
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ * (j : ℝ))) 3, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (3 * δ)) j,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have hprod_le :
        term j ≤
          C₁ * (((2 : ℝ) ^ (3 * δ)) ^ j * ((2 : ℝ) ^ j) ^ 4 * (((2 : ℝ) ^ j) ^ (4 * A))⁻¹) := by
      dsimp only [term]
      rw [hW_inv3]
      have h1 :
          ((2 : ℝ) ^ (3 * δ)) ^ j *
              (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
              ((r : ℝ) ^ 2)⁻¹ * (dualQuadCongCount r k (dyadicFreqSet x r j) : ℝ) ≤
            ((2 : ℝ) ^ (3 * δ)) ^ j * (x ^ 4 * K₀ * (((2 : ℝ) ^ j) ^ (4 * A))⁻¹) *
              ((r : ℝ) ^ 2)⁻¹ * (81 * (dyadicFreqScale x r 0) ^ 4 * ((2 : ℝ) ^ j) ^ 4) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) (by positivity))
          hcard_le (Nat.cast_nonneg _) (by positivity)
      refine h1.trans_eq ?_
      dsimp only [C₁]
      ring
    refine hprod_le.trans_eq ?_
    congr 1
    have hpow_comb :
        ((2 : ℝ) ^ (3 * δ)) ^ j * ((2 : ℝ) ^ j) ^ 4 * (((2 : ℝ) ^ j) ^ (4 * A))⁻¹ =
          ((2 : ℝ) ^ (3 * δ + 4 - 4 * (A : ℝ))) ^ j := by
      rw [← pow_mul, ← pow_mul,
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 * δ)) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) (j * 4),
        ← Real.rpow_natCast (2 : ℝ) (j * (4 * A)), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 * δ + 4 - 4 * (A : ℝ))) j,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    exact hpow_comb
  refine ⟨hterm_sum, ?_⟩
  have hsum_raw : ∀ χ : DirichletCharacter ℂ r,
      Summable (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) := by
    intro χ
    have hcoeff_le : ∀ m : ℤ,
        ‖χ ((k + m : ℤ) : ZMod r)⁻¹ * (Real.sqrt r : ℂ)⁻¹‖ ≤ 1 := by
      intro m
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hr_pos)]
      have hsqrt_ge : 1 ≤ Real.sqrt r := by
        rw [Real.le_sqrt (by norm_num) hr_pos.le]
        exact_mod_cast hr.one_le
      have hinv_le : (Real.sqrt r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
      calc
        ‖χ ((k + m : ℤ) : ZMod r)⁻¹‖ * (Real.sqrt r)⁻¹
          ≤ 1 * 1 :=
            mul_le_mul (norm_dirichletCharacter_le_one χ _) hinv_le (by positivity) zero_le_one
        _ = 1 := mul_one 1
    have heq_fn :
        (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) =
          (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) *
            ‖∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
              (χ ((k + m : ℤ) : ZMod r)⁻¹ * (Real.sqrt r : ℂ)⁻¹) *
                archTwistFourier w θ x r m‖ ^ 4) := by
      ext j
      congr 3
      dsimp only [rawShellSum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [heq_fn]
    exact summable_weighted_shellSum_pow_four hr.one_le hw hsupp θ hx hδ _ hcoeff_le
  have hpoint : ∀ χ : DirichletCharacter ℂ r,
      ‖weightedMixedCharSum χ w θ x‖ ^ 4 ≤
        8 * ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4 +
          (8 * Wsum ^ 3) * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4 := by
    intro χ
    obtain ⟨hsum_sh, hle_sh⟩ :=
      norm_weightedMixedCharSum_pow_four_le_dyadic hr.one_le χ hw hsupp θ hx hδ
    have htsum_le :
        (∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖shellSum χ j‖ ^ 4) ≤
          ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4 :=
      Summable.tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_left (hshell_le_raw χ j) (by positivity))
        hsum_sh (hsum_raw χ)
    have hWsum_eq : (∑' j : ℕ, W j) = Wsum := rfl
    rw [hWsum_eq] at hle_sh
    have hnonneg_coeff : 0 ≤ 8 * Wsum ^ 3 := by positivity
    nlinarith
  have havg_raw_le :
      charAvg r (fun χ ↦ ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) ≤
        C_A * ∑' j : ℕ, term j := by
    have hswap :
        charAvg r (fun χ ↦ ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) =
          ∑' j : ℕ, (W j) ^ (-3 : ℤ) * charAvg r (fun χ ↦ ‖rawShellSum χ j‖ ^ 4) := by
      rw [charAvg_def, ← Summable.tsum_finsetSum (fun χ _ ↦ hsum_raw χ), ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [charAvg_def, ← Finset.mul_sum, mul_left_comm]
    rw [hswap]
    have hshell_term_le : ∀ j : ℕ,
        (W j) ^ (-3 : ℤ) * charAvg r (fun χ ↦ ‖rawShellSum χ j‖ ^ 4) ≤ C_A * term j := by
      intro j
      have h1 := hCA hr θ hx j
      dsimp only [term, rawShellSum, k]
      have hW_nn : 0 ≤ (W j) ^ (-3 : ℤ) := by positivity
      calc
        (W j) ^ (-3 : ℤ) * charAvg r (fun χ ↦
            ‖∑ m ∈ (dyadicFreqSet x r j).filter (fun m ↦ ¬ ((r : ℤ) ∣ approxNum r θ + m)),
              χ ((approxNum r θ + m : ℤ) : ZMod r)⁻¹ *
                ((Real.sqrt r : ℂ)⁻¹ * archTwistFourier w θ x r m)‖ ^ 4)
          ≤ (W j) ^ (-3 : ℤ) * (C_A *
              (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
              ((r : ℝ) ^ 2)⁻¹ *
              (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hW_nn
        _ = C_A * ((W j) ^ (-3 : ℤ) *
              (x / (1 + if 1 ≤ j then (dyadicFreqScale x r j * x / (r : ℝ)) ^ A else 0)) ^ 4 *
              ((r : ℝ) ^ 2)⁻¹ *
              (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ)) := by ring
    have hsum_lhs :
        Summable (fun j : ℕ ↦ (W j) ^ (-3 : ℤ) * charAvg r (fun χ ↦ ‖rawShellSum χ j‖ ^ 4)) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (by positivity) (charAvg_nonneg hr.two_le fun _ ↦ by positivity))
        hshell_term_le (hterm_sum.mul_left C_A)
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hshell_term_le hsum_lhs (hterm_sum.mul_left C_A)
  calc
    charAvg r (fun χ ↦ ‖weightedMixedCharSum χ w θ x‖ ^ 4)
      ≤ charAvg r (fun χ ↦
          8 * ‖∑' q : ℤ,
            modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
              archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4 +
            (8 * Wsum ^ 3) * ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) :=
        charAvg_mono hr.two_le hpoint
    _ = 8 * charAvg r (fun χ ↦ ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) +
          (8 * Wsum ^ 3) *
            charAvg r (fun χ ↦ ∑' j : ℕ, (W j) ^ (-3 : ℤ) * ‖rawShellSum χ j‖ ^ 4) := by
        rw [charAvg_add, charAvg_mul_left, charAvg_mul_left]
    _ ≤ 8 * charAvg r (fun χ ↦ ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) +
          (8 * Wsum ^ 3) * (C_A * ∑' j : ℕ, term j) := by
        have hnonneg_coeff : 0 ≤ 8 * Wsum ^ 3 := by positivity
        gcongr
    _ = 8 * charAvg r (fun χ ↦ ‖∑' q : ℤ,
          modTwistFourier r χ θ (-approxNum r θ + q * (r : ℤ)) *
            archTwistFourier w θ x r (-approxNum r θ + q * (r : ℤ))‖ ^ 4) +
          (8 * Wsum ^ 3 * C_A) * ∑' j : ℕ, term j := by
        ring

end Papers.arxiv_2411_14181
