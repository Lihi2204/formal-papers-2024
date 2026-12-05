module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2404_16327.MowEquivalence

/-!
# Section IV: Beam-Sweeping Coverage, Spectral Metrics, and Simulation Benchmarks

This module formalizes Section IV of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`, lines 393–436),
under standard Lean axioms:

1. **Beam-Sweeping Contiguous Coverage (Section IV-A & Fig. 4)**: for any $1 \le K \le N$ and
   $m \mid N$ with $\gamma = 1 / K$, choosing $b_i = \frac{N}{2m}(2i - K) + \frac{1}{2}$
   ($i \in \mathbb{Z}_K$) steers the $K$ GSC beams to $u_0^{(i)} = (2(i+1) - 1)\gamma - 1$,
   whose coverage intervals $[u_0^{(i)} - \gamma, u_0^{(i)} + \gamma)$ form a pairwise-disjoint
   partition of $[-1, 1)$. Verified for all four Figure 4 configurations of length $N = 120$.
2. **Passband NRMSE, Stopband Leakage Ratio, and Discrete Parseval (Section IV-B, Eqs. (29)–(30))**:
   relation between `dftSpectrum` and `radiatedPower`, discrete Parseval identity
   $\frac{1}{N'} \sum_{i=0}^{N'-1} |G_i|^2 = E(\mathbf{g})$ for $N \le N'$ (in particular
   $N' = 4N$), non-negativity and zero-characterization of `passbandNRMSE`, and
   $0 \le \mathrm{stopbandLeakageRatio} \le 1$ for unit-energy sequences.
3. **Phase-Resolution Benchmarks (Section IV-B.1 Fig. 5 & Section IV-B.2 Fig. 6)**:
   - $N = 50, \gamma = 1/2, b = 1$: $m = 10$ vs $m = 1$ yields a $10$-fold phase coarsening
     ($2\pi / 10$ vs $2\pi / 100$).
   - $N = 462, \gamma = 1, b = 1/2$: $462$ is square-free and even, there are
     $\varphi(462) \cdot 462 = 55440$ Mow sequences of length $462$, $m = 1$ coincides with a Mow
     sequence of phase resolution $\pi / 462$, and $m = 21$ has half-integer phase resolution
     $\pi / 22 = 21 \cdot (\pi / 462)$, yielding an exact $21$-fold phase-resolution coarsening.

## Main declarations

* `Papers.arxiv_2404_16327.sweepDirection`, `Papers.arxiv_2404_16327.sweepOffset`,
  `Papers.arxiv_2404_16327.pairwiseDisjoint_gscBeamCoverage_sweep`,
  `Papers.arxiv_2404_16327.iUnion_gscBeamCoverage_sweep`: contiguous $K$-beam sweep partition.
* `Papers.arxiv_2404_16327.sum_norm_dftSpectrum_sq_eq_mul_sequenceEnergy`,
  `Papers.arxiv_2404_16327.passbandNRMSE_eq_zero_iff`,
  `Papers.arxiv_2404_16327.stopbandLeakageRatio_le_one`: spectral metric identities.
* `Papers.arxiv_2404_16327.fig5_gscPhaseRes_eq_ten_mul_gcPhaseRes`,
  `Papers.arxiv_2404_16327.card_mow_462_eq`,
  `Papers.arxiv_2404_16327.fig6_m1_eq_mowSeq`,
  `Papers.arxiv_2404_16327.nyquistGscHalfIntPhaseRes_462_21_eq_mul_mowPhaseRes`: Figure 5 and
  Figure 6 phase-resolution benchmarks.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open scoped BigOperators
open PaperLib.InformationTheory

/-! ### Section IV-A: Beam-Sweeping Tradeoffs and Contiguous Coverage of $[-1, 1)$ -/

/-- The $i$-th beam-pointing direction $u_0^{(i)} = (2(i + 1) - 1)\gamma - 1$ for a $K$-step beam
sweep with normalized bandwidth $\gamma = 1 / K$ ($i \in \mathbb{Z}_K$). -/
def sweepDirection (K : ℕ) (i : Fin K) : ℝ :=
  (2 * ((i.1 : ℝ) + 1) - 1) * (1 / (K : ℝ)) - 1

/-- Unfolding equation for `sweepDirection`. -/
theorem sweepDirection_def (K : ℕ) (i : Fin K) :
    sweepDirection K i = (2 * ((i.1 : ℝ) + 1) - 1) * (1 / (K : ℝ)) - 1 := by
  rfl

theorem sweepDirection_eq (K : ℕ) (i : Fin K) :
    sweepDirection K i = (2 * (i.1 : ℝ) + 1) / (K : ℝ) - 1 := by
  rw [sweepDirection_def]; ring

theorem sweepDirection_mem_Ioo (K : ℕ) (i : Fin K) :
    sweepDirection K i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h : sweepDirection K i = dftDirection K i := by rw [sweepDirection_eq, dftDirection_def]
  rw [h]
  exact dftDirection_mem_Ioo K i

theorem sweepDirection_mem_Ico (K : ℕ) (i : Fin K) :
    sweepDirection K i ∈ Set.Ico (-1 : ℝ) 1 :=
  let h := sweepDirection_mem_Ioo K i; ⟨h.1.le, h.2⟩

/-- Frequency offset parameter $b_i = \frac{N}{2m}(2i - K) + \frac{1}{2}$ that steers a length-$N$
GSC beam with step divisor $m$ and bandwidth $\gamma = 1 / K$ to `sweepDirection K i`. -/
def sweepOffset (N m K : ℕ) (i : Fin K) : ℝ :=
  ((N : ℝ) / (2 * (m : ℝ))) * (2 * (i.1 : ℝ) - (K : ℝ)) + 1 / 2

/-- Unfolding equation for `sweepOffset`. -/
theorem sweepOffset_def (N m K : ℕ) (i : Fin K) :
    sweepOffset N m K i = ((N : ℝ) / (2 * (m : ℝ))) * (2 * (i.1 : ℝ) - (K : ℝ)) + 1 / 2 := by
  rfl

/-- The beam-pointing direction of the $i$-th sweep GSC sequence equals `sweepDirection K i`. -/
theorem gscBeamDir_sweep {N m K : ℕ} (hN : 0 < N) (hm : 0 < m) (hK : 0 < K) (i : Fin K) :
    gscBeamDir N m (1 / (K : ℝ)) (sweepOffset N m K i) = sweepDirection K i := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [gscBeamDir_def]
  have hunred :
      (2 / (N : ℝ)) * (m : ℝ) * (1 / (K : ℝ)) * (sweepOffset N m K i - 1 / 2) + 1 / (K : ℝ) =
        sweepDirection K i := by
    rw [sweepOffset_def, sweepDirection_def]
    field_simp [hNR, hmR, hKR]
    ring
  rw [hunred]
  exact modIco_eq_self (sweepDirection_mem_Ico K i)

/-- The angular coverage interval of the $i$-th sweep GSC beam is
$\left[\frac{2i}{K} - 1, \frac{2(i + 1)}{K} - 1\right)$. -/
theorem gscBeamCoverage_sweep {N m K : ℕ} (hN : 0 < N) (hm : 0 < m) (hK : 0 < K) (i : Fin K) :
    gscBeamCoverage N m (1 / (K : ℝ)) (sweepOffset N m K i) =
      Set.Ico (2 * (i.1 : ℝ) / (K : ℝ) - 1) (2 * ((i.1 : ℝ) + 1) / (K : ℝ) - 1) := by
  rw [gscBeamCoverage_def, gscBeamDir_sweep hN hm hK i, sweepDirection_eq]
  congr 1 <;> ring

/-- Distinct beams in the $K$-step GSC beam sweep have disjoint angular coverage intervals. -/
theorem pairwiseDisjoint_gscBeamCoverage_sweep {N m K : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hK : 0 < K) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (gscBeamCoverage N m (1 / (K : ℝ)) (sweepOffset N m K i))
      (gscBeamCoverage N m (1 / (K : ℝ)) (sweepOffset N m K j)) := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [gscBeamCoverage_sweep hN hm hK i, gscBeamCoverage_sweep hN hm hK j, Set.disjoint_left]
  intro x hxi hxj
  rw [Set.mem_Ico] at hxi hxj
  have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : 2 * ((i.1 : ℝ) + 1) / (K : ℝ) ≤ 2 * (j.1 : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hKR.le
    linarith [hxi.2, hxj.1]
  · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : 2 * ((j.1 : ℝ) + 1) / (K : ℝ) ≤ 2 * (i.1 : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hKR.le
    linarith [hxj.2, hxi.1]

/-- The $K$ coverage intervals of the GSC beam sweep contiguously partition $[-1, 1)$. -/
theorem iUnion_gscBeamCoverage_sweep {N m K : ℕ} (hN : 0 < N) (hm : 0 < m) (hK : 0 < K) :
    (⋃ i : Fin K, gscBeamCoverage N m (1 / (K : ℝ)) (sweepOffset N m K i)) =
      Set.Ico (-1 : ℝ) 1 := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  ext x
  simp only [Set.mem_iUnion, gscBeamCoverage_sweep hN hm hK, Set.mem_Ico]
  constructor
  · rintro ⟨i, hleft, hright⟩
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    have hiK : (i.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have hL : 0 ≤ 2 * (i.1 : ℝ) / (K : ℝ) := by positivity
    have hR : 2 * ((i.1 : ℝ) + 1) / (K : ℝ) ≤ 2 := by rw [div_le_iff₀ hKR]; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx_low, hx_high⟩
    set y : ℝ := (x + 1) * (K : ℝ) / 2
    have hy_nonneg : 0 ≤ y := div_nonneg (mul_nonneg (by linarith) hKR.le) (by norm_num)
    have hy_lt : y < (K : ℝ) := by
      dsimp [y]
      have h1 : x + 1 < 2 := by linarith
      have h2 : (x + 1) * (K : ℝ) < 2 * (K : ℝ) := mul_lt_mul_of_pos_right h1 hKR
      linarith
    have hfloor_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_nonneg
    have hfloor_lt : ⌊y⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hy_lt)
    set k : ℕ := ⌊y⌋.toNat
    have hk_cast_int : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfloor_nonneg
    have hk_lt : k < K := by rw [← Int.ofNat_lt, hk_cast_int]; exact hfloor_lt
    have hk_cast_real : (k : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast hk_cast_int
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hle : (k : ℝ) ≤ y := by rw [hk_cast_real]; exact Int.floor_le y
      dsimp [y] at hle
      have hdiv : 2 * (k : ℝ) / (K : ℝ) ≤ x + 1 := (div_le_iff₀ hKR).mpr (by linarith)
      linarith
    · have hlt : y < (k : ℝ) + 1 := by rw [hk_cast_real]; exact Int.lt_floor_add_one y
      dsimp [y] at hlt
      have hdiv : x + 1 < 2 * ((k : ℝ) + 1) / (K : ℝ) := (lt_div_iff₀ hKR).mpr (by linarith)
      linarith

/-- Figure 4(a) ($N = 120, \gamma = 1/2, m = 15$): valid Theorem-1 parameters and contiguous
2-beam coverage of $[-1, 1)$. -/
theorem fig4_a_coverage :
    15 ∣ 120 ∧ (1 / (120 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1) ∧
      (⋃ i : Fin 2, gscBeamCoverage 120 15 (1 / (2 : ℝ)) (sweepOffset 120 15 2 i)) =
        Set.Ico (-1 : ℝ) 1 :=
  ⟨by decide, by norm_num, iUnion_gscBeamCoverage_sweep (by decide) (by decide) (by decide)⟩

/-- Figure 4(b) ($N = 120, \gamma = 1/5, m = 24$): valid Theorem-1 parameters and contiguous
5-beam coverage of $[-1, 1)$. -/
theorem fig4_b_coverage :
    24 ∣ 120 ∧ (1 / (120 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 1) ∧
      (⋃ i : Fin 5, gscBeamCoverage 120 24 (1 / (5 : ℝ)) (sweepOffset 120 24 5 i)) =
        Set.Ico (-1 : ℝ) 1 :=
  ⟨by decide, by norm_num, iUnion_gscBeamCoverage_sweep (by decide) (by decide) (by decide)⟩

/-- Figure 4(c) ($N = 120, \gamma = 1/7, m = 30$): valid Theorem-1 parameters and contiguous
7-beam coverage of $[-1, 1)$. -/
theorem fig4_c_coverage :
    30 ∣ 120 ∧ (1 / (120 : ℝ) ≤ 1 / 7 ∧ (1 / 7 : ℝ) ≤ 1) ∧
      (⋃ i : Fin 7, gscBeamCoverage 120 30 (1 / (7 : ℝ)) (sweepOffset 120 30 7 i)) =
        Set.Ico (-1 : ℝ) 1 :=
  ⟨by decide, by norm_num, iUnion_gscBeamCoverage_sweep (by decide) (by decide) (by decide)⟩

/-- Figure 4(d) ($N = 120, \gamma = 1/13, m = 40$): valid Theorem-1 parameters and contiguous
13-beam coverage of $[-1, 1)$. -/
theorem fig4_d_coverage :
    40 ∣ 120 ∧ (1 / (120 : ℝ) ≤ 1 / 13 ∧ (1 / 13 : ℝ) ≤ 1) ∧
      (⋃ i : Fin 13, gscBeamCoverage 120 40 (1 / (13 : ℝ)) (sweepOffset 120 40 13 i)) =
        Set.Ico (-1 : ℝ) 1 :=
  ⟨by decide, by norm_num, iUnion_gscBeamCoverage_sweep (by decide) (by decide) (by decide)⟩

/-! ### Section IV-B: Spectral Metrics and Discrete Parseval Identity -/

/-- The squared magnitude of the $N'$-point DFT spectrum at bin $i$ coincides with the radiated
power spectrum evaluated at directional cosine $u = 2 i / N'$. -/
theorem norm_dftSpectrum_sq_eq_radiatedPower {N N' : ℕ} (g : Fin N → ℂ) (i : Fin N') :
    ‖dftSpectrum g N' i‖ ^ 2 = radiatedPower g (2 * (i.1 : ℝ) / (N' : ℝ)) := by
  rw [dftSpectrum_def, radiatedPower_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2; push_cast; ring

private theorem sum_exp_dft_orthogonality {N' : ℕ} (hN' : 0 < N') (d : ℤ)
    (hd_abs : |d| < (N' : ℤ)) :
    (∑ i : Fin N', Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (d : ℝ) / (N' : ℝ)))) =
      if d = 0 then (N' : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp
  · set z : ℂ := Complex.exp (-Complex.I * (2 * Real.pi * (d : ℝ) / (N' : ℝ)))
    have hsum :
        (∑ i : Fin N', Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (d : ℝ) / (N' : ℝ)))) =
          ∑ i ∈ Finset.range N', z ^ i := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Complex.exp (-Complex.I * (2 * Real.pi * (i : ℝ) * (d : ℝ) / (N' : ℝ))))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hz_pow : z ^ N' = 1 := by
      have hN'C : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have harg :
          (N' : ℂ) * (-Complex.I * (2 * (Real.pi : ℂ) * (d : ℂ) / (N' : ℂ))) =
            ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN'C]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-d)
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hN'R : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
      have him : -(2 * Real.pi * (d : ℝ) / (N' : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have hcast :
            (2 * (Real.pi : ℂ) * ((d : ℝ) : ℂ) / ((N' : ℝ) : ℂ)) =
              ((2 * Real.pi * (d : ℝ) / (N' : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast] at hk
        have h2 := congrArg Complex.im hk
        simp at h2
        linarith
      have hdiv : -(d : ℝ) = (k : ℝ) * (N' : ℝ) := by
        have h1 : -(d : ℝ) / (N' : ℝ) = (k : ℝ) := by
          have h2 : 2 * Real.pi * (-(d : ℝ) / (N' : ℝ)) = 2 * Real.pi * (k : ℝ) := by
            calc
              2 * Real.pi * (-(d : ℝ) / (N' : ℝ)) = -(2 * Real.pi * (d : ℝ) / (N' : ℝ)) := by ring
              _ = (k : ℝ) * (2 * Real.pi) := him
              _ = 2 * Real.pi * (k : ℝ) := by ring
          exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h2
        exact (div_eq_iff hN'R.ne').mp h1
      have hZ : -d = k * (N' : ℤ) := by exact_mod_cast hdiv
      have hd_eq : d = (-k) * (N' : ℤ) := by linarith
      have hk_ne : k ≠ 0 := by
        rintro rfl
        simp only [neg_zero, zero_mul] at hd_eq
        exact hd hd_eq
      have h1 : (1 : ℤ) ≤ |-k| := Int.one_le_abs (neg_ne_zero.mpr hk_ne)
      have hle : (N' : ℤ) ≤ |d| := by
        rw [hd_eq, abs_mul, abs_of_pos (by exact_mod_cast hN' : (0 : ℤ) < (N' : ℤ))]
        nlinarith
      omega
    have hgeom : (∑ i ∈ Finset.range N', z ^ i) * (z - 1) = 0 := by
      rw [geom_sum_mul, hz_pow, sub_self]
    rw [hsum]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Discrete Parseval identity for the zero-padded $N'$-point DFT ($0 < N'$ and $N \le N'$, in
particular $N' = 4N$ in Section IV-B):
$\sum_{i=0}^{N'-1} \left|\sum_{n=0}^{N-1} g_n e^{-j \frac{2\pi}{N'} i n}\right|^2
= N' \sum_{n=0}^{N-1} |g_n|^2$. -/
theorem sum_norm_dftSpectrum_sq_eq_mul_sequenceEnergy {N N' : ℕ} (hN' : 0 < N') (hNN' : N ≤ N')
    (g : Fin N → ℂ) :
    (∑ i : Fin N', ‖dftSpectrum g N' i‖ ^ 2) = (N' : ℝ) * sequenceEnergy g := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, sequenceEnergy_def, Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp_rw [dftSpectrum_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ n : Fin N, ∑ i : Fin N', ∑ m : Fin N,
          g n * Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (n.1 : ℝ) / (N' : ℝ))) *
            (starRingEnd ℂ) (g m *
              Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ))))) =
        ∑ n : Fin N, ∑ m : Fin N,
          g n * starRingEnd ℂ (g m) *
            ∑ i : Fin N',
              Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) *
                (((n.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℝ) / (N' : ℝ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj :
        starRingEnd ℂ
            (Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ)))) =
          Complex.exp (Complex.I * (2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ))) := by
      rw [← Complex.exp_conj]
      congr 1
      have h1 :
          -Complex.I *
              (2 * (Real.pi : ℂ) * ((i.1 : ℝ) : ℂ) * ((m.1 : ℝ) : ℂ) / ((N' : ℝ) : ℂ)) =
            -Complex.I * ((2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      push_cast; ring
    rw [map_mul, hconj]
    calc
      g n * Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (n.1 : ℝ) / (N' : ℝ))) *
          (starRingEnd ℂ (g m) *
            Complex.exp (Complex.I * (2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ)))) =
        g n * starRingEnd ℂ (g m) *
          (Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) * (n.1 : ℝ) / (N' : ℝ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (i.1 : ℝ) * (m.1 : ℝ) / (N' : ℝ)))) := by ring
      _ = g n * starRingEnd ℂ (g m) *
          Complex.exp (-Complex.I * (2 * Real.pi * (i.1 : ℝ) *
            (((n.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℝ) / (N' : ℝ))) := by
        rw [← Complex.exp_add]
        congr 2; push_cast; ring
  rw [hswap]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
    ring
  · intro m _ hm
    have hne : (n.1 : ℤ) - (m.1 : ℤ) ≠ 0 := by
      intro h0
      apply hm
      ext
      omega
    have habs : |(n.1 : ℤ) - (m.1 : ℤ)| < (N' : ℤ) := by
      have hn : (n.1 : ℤ) < (N' : ℤ) := by exact_mod_cast lt_of_lt_of_le n.2 hNN'
      have hm' : (m.1 : ℤ) < (N' : ℤ) := by exact_mod_cast lt_of_lt_of_le m.2 hNN'
      rw [abs_lt]
      omega
    rw [sum_exp_dft_orthogonality hN' _ habs, ite_eq_right hne, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ n))

theorem passbandNRMSE_nonneg {N N' : ℕ} (g : Fin N → ℂ) (γ : ℝ) (Ip : Finset (Fin N')) :
    0 ≤ passbandNRMSE g γ Ip := by
  rw [passbandNRMSE_def]
  exact Real.sqrt_nonneg _

theorem stopbandLeakageRatio_nonneg {N N' : ℕ} (g : Fin N → ℂ) (Ip : Finset (Fin N')) :
    0 ≤ stopbandLeakageRatio g Ip := by
  rw [stopbandLeakageRatio_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any sequence $\mathbf{g}$ of length $N \le N'$ ($N' > 0$), the stopband leakage ratio
is bounded above by the sequence energy $E(\mathbf{g})$ (hence $\le 1$ for any unit-energy
sequence, justifying the term "ratio"). -/
theorem stopbandLeakageRatio_le_sequenceEnergy {N N' : ℕ} (hN' : 0 < N') (hNN' : N ≤ N')
    (g : Fin N → ℂ) (Ip : Finset (Fin N')) :
    stopbandLeakageRatio g Ip ≤ sequenceEnergy g := by
  have hN'R : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
  rw [stopbandLeakageRatio_def]
  have hle :
      (∑ i ∈ Finset.univ \ Ip, ‖dftSpectrum g N' i‖ ^ 2) ≤
        ∑ i : Fin N', ‖dftSpectrum g N' i‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  calc
    (1 / (N' : ℝ)) * ∑ i ∈ Finset.univ \ Ip, ‖dftSpectrum g N' i‖ ^ 2 ≤
        (1 / (N' : ℝ)) * ∑ i : Fin N', ‖dftSpectrum g N' i‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / (N' : ℝ)) * ((N' : ℝ) * sequenceEnergy g) := by
      rw [sum_norm_dftSpectrum_sq_eq_mul_sequenceEnergy hN' hNN' g]
    _ = sequenceEnergy g := by field_simp [hN'R.ne']

theorem stopbandLeakageRatio_le_one {N N' : ℕ} (hN' : 0 < N') (hNN' : N ≤ N')
    {g : Fin N → ℂ} (hg : sequenceEnergy g = 1) (Ip : Finset (Fin N')) :
    stopbandLeakageRatio g Ip ≤ 1 := by
  simpa [hg] using stopbandLeakageRatio_le_sequenceEnergy hN' hNN' g Ip

/-- When $\mathcal{I}_p$ is nonempty, the passband NRMSE vanishes if and only if the DFT power
spectrum achieves the ideal flat passband gain $1 / \gamma$ at every passband bin. -/
theorem passbandNRMSE_eq_zero_iff {N N' : ℕ} (g : Fin N → ℂ) (γ : ℝ) {Ip : Finset (Fin N')}
    (hIp : Ip.Nonempty) :
    passbandNRMSE g γ Ip = 0 ↔ ∀ i ∈ Ip, γ * ‖dftSpectrum g N' i‖ ^ 2 = 1 := by
  have hcard_pos : (0 : ℝ) < (Ip.card : ℝ) := Nat.cast_pos.mpr hIp.card_pos
  have hsum_nonneg : 0 ≤ ∑ i ∈ Ip, (γ * ‖dftSpectrum g N' i‖ ^ 2 - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_nonneg :
      0 ≤ (1 / (Ip.card : ℝ)) * ∑ i ∈ Ip, (γ * ‖dftSpectrum g N' i‖ ^ 2 - 1) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr hcard_pos.le) hsum_nonneg
  rw [passbandNRMSE_def, Real.sqrt_eq_zero hprod_nonneg,
    mul_eq_zero_iff_left (one_div_ne_zero hcard_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [sq_eq_zero_iff, sub_eq_zero]

/-! ### Section IV-B.1 (Figure 5): Length-$50$ GSC vs GC Phase-Resolution Benchmark -/

/-- For the Figure 5 benchmark ($N = 50, \gamma = 1/2, b = 1$), the $m = 10$ GSC sequence has
phase resolution exactly $10$ times coarser than the $m = 1$ GC sequence. -/
theorem fig5_gscPhaseRes_eq_ten_mul_gcPhaseRes :
    gscPhaseRes 50 10 1 2 = 10 * gcPhaseRes 50 1 2 := by
  simpa using gscPhaseRes_p_eq_one (N := 50) (m := 10) (q := 2) (by decide) (by decide) (by decide)

theorem fig5_gcPhaseRes_eq : gcPhaseRes 50 1 2 = 2 * Real.pi / 100 := by
  rw [gcPhaseRes_def]; norm_num

theorem fig5_gscPhaseRes_eq : gscPhaseRes 50 10 1 2 = 2 * Real.pi / 10 := by
  rw [gscPhaseRes_def]; norm_num

/-! ### Section IV-B.2 (Figure 6): Length-$462$ GSC vs Mow Phase-Resolution Benchmark -/

/-- The benchmark length $N = 462 = 2 \cdot 3 \cdot 7 \cdot 11$ is square-free (square part
$m_{\mathrm{mow}} = 1$, square-free part $s = 462$). -/
theorem squarefree_462 : Squarefree (462 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 462 := Nat.le_of_dvd (by decide) hx
  have hlt : x < 22 := by nlinarith
  have hdec : ∀ y < 22, y * y ∣ 462 → y = 1 := by decide
  rw [Nat.isUnit_iff]
  exact hdec x hlt hx

theorem even_462 : Even (462 : ℕ) :=
  ⟨231, rfl⟩

/-- Exact count of $(\alpha, \beta)$ Mow sequence parameter pairs for length $N = 462$
($s = 462, m = 1$): $\varphi(462) \cdot 462 = 120 \cdot 462 = 55440$ (Section IV-B.2). -/
theorem card_mow_462_eq : Nat.totient 462 * 462 = 55440 := by
  have h462 : (462 : ℕ) = 2 * (3 * (7 * 11)) := by norm_num
  rw [h462,
    Nat.totient_mul (by decide : Nat.Coprime 2 (3 * (7 * 11))),
    Nat.totient_mul (by decide : Nat.Coprime 3 (7 * 11)),
    Nat.totient_mul (by decide : Nat.Coprime 7 11),
    Nat.totient_prime (by decide : Nat.Prime 2),
    Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 7),
    Nat.totient_prime (by decide : Nat.Prime 11)]

/-- Mow sequence for the length-$462$ ($s = 462, m = 1$) benchmark with $r = 0$ ($b = 1 / 2$). -/
def fig6MowSequence : MowSequence 462 1 :=
  mowSequenceOfEvenS 462 1 squarefree_462 (by decide) 0

/-- At $m = 1$, the length-$462$ Nyquist GSC sequence with $\gamma = 1, b = 1/2$ coincides with
the Mow sequence `mowSeq fig6MowSequence`. -/
theorem fig6_m1_eq_mowSeq :
    gscSeq 462 1 1 (1 / 2 : ℝ) = mowSeq fig6MowSequence := by
  have h := gscSeq_nyquist_eq_mowSeq_of_even 462 1 squarefree_462 even_462 (by decide) 0
  have hb : (2 * ((0 : ℤ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) := by norm_num
  simpa [fig6MowSequence, hb] using h

/-- At $m = 1$, each entry of the length-$462$ benchmark equals
$\frac{1}{\sqrt{462}} \omega_{462}^{n^2 / 2}$, lying simultaneously in the Mow, GC, and GSC
families. -/
theorem fig6_m1_apply (n : Fin 462) :
    gscSeq 462 1 1 (1 / 2 : ℝ) n =
      (1 / Real.sqrt (462 : ℝ) : ℝ) * omegaNExp 462 ((n.1 : ℝ) ^ 2 / 2) := by
  rw [gscSeq_nyquist_one_apply]
  congr 2; ring

theorem mowPhaseRes_462_1 : mowPhaseRes 462 1 = Real.pi / 462 := by
  rw [mowPhaseRes_def, ite_eq_left ⟨even_462, odd_one⟩]
  norm_num

theorem nyquistGscHalfIntPhaseRes_462_1 :
    nyquistGscHalfIntPhaseRes 462 1 = Real.pi / 462 := by
  rw [nyquistGscHalfIntPhaseRes_def]; norm_num

theorem nyquistGscHalfIntPhaseRes_462_21 :
    nyquistGscHalfIntPhaseRes 462 21 = Real.pi / 22 := by
  rw [nyquistGscHalfIntPhaseRes_def]; norm_num

/-- For the Figure 6 benchmark ($N = 462, \gamma = 1, b = 1/2$), increasing $m$ from $1$ to $21$
coarsens the true half-integer phase resolution from $\frac{\pi}{462} = R_{\mathrm{mow}}(462, 1)$
to $\frac{\pi}{22}$, an exact factor of $21$ (Section IV-B.2). -/
theorem nyquistGscHalfIntPhaseRes_462_21_eq_mul_mowPhaseRes :
    nyquistGscHalfIntPhaseRes 462 21 = 21 * mowPhaseRes 462 1 := by
  rw [nyquistGscHalfIntPhaseRes_462_21, mowPhaseRes_462_1]
  ring

theorem mowPhaseRes_462_1_lt_nyquistGscHalfIntPhaseRes_462_21 :
    mowPhaseRes 462 1 < nyquistGscHalfIntPhaseRes 462 21 := by
  simpa using
    mowPhaseRes_lt_nyquistGscHalfIntPhaseRes (s := 462) (m_mow := 1) (m_gsc := 21)
      (by decide) even_462 odd_one (by decide) (by decide)

end Papers.arxiv_2404_16327
