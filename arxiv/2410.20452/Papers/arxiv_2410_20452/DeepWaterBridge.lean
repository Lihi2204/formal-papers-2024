module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_20452.SpectralOperator
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicDtN
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Regularity

import Mathlib.Analysis.PSeries

/-!
# Formal Bridge Between `babenkoDeepWaterCLM` and `periodicDtN`

This module bridges the two realizations of the deep-water Babenko Dirichlet-to-Neumann operator
$K_\infty = -\mathcal{H}\partial_u$ used in the formalization:

1. `babenkoDeepWaterCLM` (`SpectralOperator.lean`), defined as the Fourier multiplier
   `|k| : H^{m+1}_{\mathrm{per}}([0, 2\pi]) \toL[\mathbb{R}] H^m_{\mathrm{per}}([0, 2\pi])`, for
   which `tendsto_babenkoFiniteDepthCLM_atTop` proves the deep-water limit $K_h \to K_\infty$; and
2. `periodicDtN` (`PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.PeriodicDtN`), the
   pointwise Cauchy principal-value operator $f \mapsto -\mathcal{H}(f')$ used in Theorems 1–2
   (including subcritical exponents $\beta \in (0, 1/2]$ whose functions lie outside
   $H^1_{\mathrm{per}}([0, 2\pi])$).

Via a Fourier Cauchy–Schwarz Morrey embedding $H^1_{\mathrm{per}}([0, 2\pi]) \hookrightarrow
C^{0, 1/2}_{2\pi}(\mathbb{R})$, Privalov's theorem, and Fejér uniqueness, we show that
`periodicDtN` and `babenkoDeepWaterCLM` agree pointwise everywhere and almost everywhere in $L^2$
on $H^2_{\mathrm{per}}([0, 2\pi])$ and on every finite-frequency trigonometric polynomial
`freqTrunc S u`, uniquely identifying `babenkoDeepWaterCLM 0` on $H^1_{\mathrm{per}}([0, 2\pi])$
as the continuous extension of `periodicDtN` and transferring $K_h u \to K_\infty u$ to
`periodicDtN`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.periodicSobolevLift`,
  `Papers.arxiv_2410_20452.periodic_periodicSobolevLift`,
  `Papers.arxiv_2410_20452.continuous_periodicSobolevLift`:
  canonical continuous `2π`-periodic real-line representative of `u ∈ H^1_per([0, 2π])`.
* `Papers.arxiv_2410_20452.hasPeriodicDtN_periodicSobolevLift_of_H2`,
  `Papers.arxiv_2410_20452.periodicDtN_periodicSobolevLift_eq_of_H2`,
  `Papers.arxiv_2410_20452.babenkoDeepWaterCLM_toL2_ae_eq_periodicDtN_of_H2`:
  pointwise and almost-everywhere $L^2$ identification on $H^2_{\mathrm{per}}([0, 2\pi])$.
* `Papers.arxiv_2410_20452.tendsto_freqTrunc_and_periodicDtN_eq`,
  `Papers.arxiv_2410_20452.eq_babenkoDeepWaterCLM_zero_of_eq_periodicDtN_on_H2`:
  dense trigonometric-polynomial approximation and uniqueness of the continuous extension from
  `H^2_per([0, 2π])` to `H^1_per([0, 2π]) →L[ℝ] H^0_per([0, 2π])`.
* `Papers.arxiv_2410_20452.tendsto_babenkoFiniteDepthCLM_to_periodicDtN`:
  pointwise deep-water convergence $K_h u(x) \to \mathrm{periodicDtN}\, u(x)$ as $h \to +\infty$
  for `u ∈ H^2_per([0, 2π])`.
* `Papers.arxiv_2410_20452.exists_deepWaterBridge_witness`:
  concrete non-vacuity witness on `firstCosineMode 2`.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Deep-water limit $K_\infty = \lim_{h \to \infty} K_h = -\mathcal{H}\partial_u$ equivalence
    between Fourier-multiplier and principal-value integral realizations.

## Formalization Notes

- `babenkoDeepWaterCLM` acts on Sobolev spaces $H^{m+1}_{\mathrm{per}} \to H^m_{\mathrm{per}}$,
  while Theorems 1 and 2 require evaluating $K_\infty$ pointwise on $|u|^\beta$ including
  $\beta \in (0, 1/2]$ (where $|u|^\beta \notin H^1_{\mathrm{per}}$). Separating the bridge into
  this module formally ties the Sobolev deep-water limit in `SpectralOperator.lean` to the
  pointwise principal-value operator `periodicDtN` in `LeadingExponent.lean` and
  `PeakedStokesExponents.lean`.
-/

public section

namespace Papers.arxiv_2410_20452

open scoped ENNReal NNReal Topology
open Filter MeasureTheory PaperLib.MeasureTheory UnitAddTorus

local instance instFactTwoMulPiPosBridge : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Canonical continuous `2π`-periodic real-line representative of
`u : UnitAddTorus.PeriodicSobolev 1 (2 * Real.pi) 1`, obtained by evaluating
`PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) u` along `torusLift1D (2 * Real.pi)`. -/
@[expose] noncomputable def periodicSobolevLift
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) (x : ℝ) : ℝ :=
  PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) u (torusLift1D (2 * Real.pi) x)

/-- Definitional unfolding of `Papers.arxiv_2410_20452.periodicSobolevLift`. -/
theorem periodicSobolevLift_def (u : PeriodicSobolev 1 (2 * Real.pi) 1) (x : ℝ) :
    periodicSobolevLift u x =
      PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) u (torusLift1D (2 * Real.pi) x) :=
  rfl

/-- `periodicSobolevLift u` is `2π`-periodic on `ℝ`. -/
theorem periodic_periodicSobolevLift (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    Function.Periodic (periodicSobolevLift u) (2 * Real.pi) := fun x ↦ by
  simp only [periodicSobolevLift_def, torusLift1D_add_period Real.two_pi_pos.ne']

/-- `periodicSobolevLift u` is continuous on `ℝ`. -/
theorem continuous_periodicSobolevLift (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    Continuous (periodicSobolevLift u) :=
  (PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) u).continuous.comp
    (continuous_torusLift1D (2 * Real.pi))

private lemma periodicFreqSq_two_pi_eq (k : Fin 1 → ℤ) :
    periodicFreqSq (2 * Real.pi) k = (k 0 : ℝ) ^ 2 := by
  simp only [periodicFreqSq_def, Fin.sum_univ_one, Fin.isValue]
  have hpi : (2 * Real.pi * (k 0 : ℝ) / (2 * Real.pi)) = (k 0 : ℝ) := by
    field_simp [Real.two_pi_pos.ne']
  rw [hpi]

private lemma summable_inv_one_add_sq_finOne :
    Summable fun k : Fin 1 → ℤ ↦ (1 + (k 0 : ℝ) ^ 2)⁻¹ := by
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.summable_iff]
  have hZ : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
      let delta0 : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
      have hdelta : Summable delta0 :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk
          simp [delta0, hk]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((Real.summable_one_div_nat_pow.mpr one_lt_two).add hdelta)
      rcases eq_or_ne n 0 with rfl | hn
      · simp [delta0]
      · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hn)
        have hle1 : (1 + (n : ℝ) ^ 2)⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
          rw [one_div]
          exact inv_anti₀ hpos (by linarith)
        exact hle1.trans (le_add_of_nonneg_right (by dsimp only [delta0]; split_ifs <;> norm_num))
    refine ⟨hnat, ?_⟩
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  refine hZ.congr fun n ↦ ?_
  simp [e]

private lemma hb_sum_le_aux (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (S : Finset (Fin 1 → ℤ)) :
    ∑ k ∈ S,
        (if k = 0 then (0 : ℝ)
          else min (2 : ℝ) (|(k 0 : ℝ)| * t) / Real.sqrt (1 + (k 0 : ℝ) ^ 2)) ^ 2 ≤
      18 * t := by
  let b : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k = 0 then 0 else min (2 : ℝ) (|(k 0 : ℝ)| * t) / Real.sqrt (1 + (k 0 : ℝ) ^ 2)
  change ∑ k ∈ S, b k ^ 2 ≤ 18 * t
  let N : ℕ := Nat.floor t⁻¹
  have ht_inv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hN_pos : 1 ≤ N := Nat.floor_pos.mpr ht_inv_gt.le
  have hN_le : (N : ℝ) ≤ t⁻¹ := Nat.floor_le (inv_nonneg.mpr ht0.le)
  have ht_inv_lt : t⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  let M : ℕ := max N (S.sup fun k ↦ (k 0).natAbs)
  have hNM : N ≤ M := le_max_left _ _
  let T : Finset (Fin 1 → ℤ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun n _ ↦ n)
  have hST : S ⊆ T := fun k hk ↦ by
    simp only [T, Finset.mem_image, Finset.mem_Icc]
    refine ⟨k 0, ⟨?_, ?_⟩, funext fun i ↦ by fin_cases i; rfl⟩
    · have hle := Finset.le_sup (f := fun k : Fin 1 → ℤ ↦ (k 0).natAbs) hk
      have h1' : ((k 0).natAbs : ℤ) ≤ (M : ℤ) :=
        Int.ofNat_le.mpr (hle.trans (le_max_right _ _))
      linarith [neg_abs_le (k 0), Int.natCast_natAbs (k 0)]
    · have hle := Finset.le_sup (f := fun k : Fin 1 → ℤ ↦ (k 0).natAbs) hk
      have h1' : ((k 0).natAbs : ℤ) ≤ (M : ℤ) :=
        Int.ofNat_le.mpr (hle.trans (le_max_right _ _))
      linarith [le_abs_self (k 0), Int.natCast_natAbs (k 0)]
  let g : ℤ → ℝ := fun n ↦
    if n = 0 then 0 else (min (2 : ℝ) (|(n : ℝ)| * t)) ^ 2 / (1 + (n : ℝ) ^ 2)
  have hg0 (n : ℤ) : 0 ≤ g n := by
    dsimp only [g]; split_ifs <;> positivity
  have hg_neg (n : ℤ) : g (-n) = g n := by
    dsimp only [g]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, neg_ne_zero.mpr hn]
  have hsum_ST : ∑ k ∈ S, b k ^ 2 ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n := by
    have h1' : ∑ k ∈ S, b k ^ 2 ≤ ∑ k ∈ T, b k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _
    refine h1'.trans_eq ?_
    rw [Finset.sum_image (fun a _ c _ hac ↦ congrFun hac 0)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hk0 : (fun (_ : Fin 1) ↦ (0 : ℤ)) = 0 := rfl
      simp [b, g, hk0]
    · have hk0 : (fun (_ : Fin 1) ↦ n) ≠ 0 := fun h ↦ hn (congrFun h 0)
      have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      simp only [b, g, hn, hk0, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le]
  let posIcc : Finset ℤ := (Finset.Icc 1 M).image (fun m : ℕ ↦ (m : ℤ))
  let negIcc : Finset ℤ := (Finset.Icc 1 M).image (fun m : ℕ ↦ -(m : ℤ))
  have hIcc_split : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ insert 0 (posIcc ∪ negIcc) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_insert, Finset.mem_union]
    simp only [posIcc, negIcc, Finset.mem_image, Finset.mem_Icc]
    rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
    · right; right; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · left; rfl
    · right; left; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
  have h0_mem : (0 : ℤ) ∉ posIcc ∪ negIcc := by
    simp only [posIcc, negIcc, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨m, hm, hm0⟩ | ⟨m, hm, hm0⟩) <;> omega
  have hdisj : Disjoint posIcc negIcc := by
    rw [Finset.disjoint_left]
    simp only [posIcc, negIcc, Finset.mem_image, Finset.mem_Icc]
    rintro x ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, hm⟩
    omega
  have hsum_Z_le : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n ≤
      2 * ∑ m ∈ Finset.Icc 1 M, g (m : ℤ) := by
    have hsub : ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n ≤
        ∑ n ∈ insert 0 (posIcc ∪ negIcc), g n :=
      Finset.sum_le_sum_of_subset_of_nonneg hIcc_split fun n _ _ ↦ hg0 n
    rw [Finset.sum_insert h0_mem, Finset.sum_union hdisj] at hsub
    dsimp only [posIcc, negIcc] at hsub
    have hpos_sum : ∑ x ∈ (Finset.Icc 1 M).image (fun m : ℕ ↦ (m : ℤ)), g x =
        ∑ m ∈ Finset.Icc 1 M, g (m : ℤ) :=
      Finset.sum_image fun a _ b _ h ↦ Int.ofNat.inj h
    have hneg_sum : ∑ x ∈ (Finset.Icc 1 M).image (fun m : ℕ ↦ -(m : ℤ)), g x =
        ∑ m ∈ Finset.Icc 1 M, g (-(m : ℤ)) :=
      Finset.sum_image fun a _ b _ h ↦ Int.ofNat.inj (neg_inj.mp h)
    rw [hpos_sum, hneg_sum] at hsub
    have hpos_sum_eq : ∑ m ∈ Finset.Icc 1 M, g (-(m : ℤ)) =
        ∑ m ∈ Finset.Icc 1 M, g (m : ℤ) :=
      Finset.sum_congr rfl fun m _ ↦ hg_neg (m : ℤ)
    have hg00 : g 0 = 0 := by simp [g]
    rw [hg00, zero_add, hpos_sum_eq, ← two_mul] at hsub
    exact hsub
  have hIcc_nat_split :
      Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ico (N + 1) (M + 1) := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj_nat : Disjoint (Finset.Icc 1 N) (Finset.Ico (N + 1) (M + 1)) := by
    rw [Finset.disjoint_left]
    intro m h1' h2'
    simp only [Finset.mem_Icc, Finset.mem_Ico] at h1' h2'
    omega
  have hhead_le : ∑ m ∈ Finset.Icc 1 N, g (m : ℤ) ≤ t := by
    have hterm_le : ∀ m ∈ Finset.Icc 1 N, g (m : ℤ) ≤ t ^ 2 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℤ) ≠ 0 := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hmin0 : 0 ≤ min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) :=
        le_min (by norm_num) (mul_nonneg (abs_nonneg _) ht0.le)
      have hmin_le : min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ≤ (m : ℝ) * t := by
        have h1' : |((m : ℤ) : ℝ)| * t = (m : ℝ) * t := by
          simp [abs_of_pos hm_pos]
        exact (min_le_right (2 : ℝ) _).trans_eq h1'
      have hsq : min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ^ 2 ≤ ((m : ℝ) * t) ^ 2 :=
        pow_le_pow_left₀ hmin0 hmin_le 2
      dsimp only [g]
      simp only [hm0, ↓reduceIte]
      calc min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ^ 2 / (1 + ((m : ℤ) : ℝ) ^ 2)
          ≤ ((m : ℝ) * t) ^ 2 / (1 + (m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by simpa using hsq) (by positivity)
        _ ≤ ((m : ℝ) * t) ^ 2 / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) (by linarith)
        _ = t ^ 2 := by field_simp [hm_pos.ne']
    calc ∑ m ∈ Finset.Icc 1 N, g (m : ℤ)
        ≤ ∑ _ ∈ Finset.Icc 1 N, t ^ 2 := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * t ^ 2 := by simp [Nat.card_Icc]
      _ ≤ t⁻¹ * t ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg _)
      _ = t := by field_simp [ht0.ne']
  have htail_le : ∑ m ∈ Finset.Ico (N + 1) (M + 1), g (m : ℤ) ≤ 8 * t := by
    have hterm_le : ∀ m ∈ Finset.Ico (N + 1) (M + 1),
        g (m : ℤ) ≤ 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm2 : 2 ≤ m := by omega
      have hm0 : (m : ℤ) ≠ 0 := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hmin0 : 0 ≤ min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) :=
        le_min (by norm_num) (mul_nonneg (abs_nonneg _) ht0.le)
      have hmin_le : min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ≤ 2 := min_le_left _ _
      have hsq : min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ hmin0 hmin_le 2
        linarith
      have hden : ((m : ℝ) - 1) * (m : ℝ) ≤ 1 + ((m : ℤ) : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        calc ((m : ℝ) - 1) * (m : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := by ring
          _ ≤ 1 + (m : ℝ) ^ 2 := by linarith
          _ = 1 + ((m : ℤ) : ℝ) ^ 2 := by norm_cast
      dsimp only [g]
      simp only [hm0, ↓reduceIte]
      calc min (2 : ℝ) (|((m : ℤ) : ℝ)| * t) ^ 2 / (1 + ((m : ℤ) : ℝ) ^ 2)
          ≤ 4 / (1 + ((m : ℤ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ 4 / (((m : ℝ) - 1) * (m : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos hm1_pos hm_pos) hden
        _ = 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
            field_simp [hm1_pos.ne', hm_pos.ne']; ring
    have htele : ∀ d : ℕ,
        ∑ k ∈ Finset.Ico N (N + d), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((N + d : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : N ≤ N + d), ih]
        push_cast
        ring
    have hshift :
        ∑ m ∈ Finset.Ico (N + 1) (M + 1), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          ∑ k ∈ Finset.Ico N M, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      have himg : Finset.Ico (N + 1) (M + 1) = (Finset.Ico N M).image (· + 1) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_image]
        constructor
        · intro hm; exact ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ Nat.succ_inj.mp h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have hsum_tele :
        ∑ m ∈ Finset.Ico (N + 1) (M + 1), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤
          1 / (N : ℝ) := by
      rw [hshift]
      have hM_eq : M = N + (M - N) := (Nat.add_sub_of_le hNM).symm
      rw [hM_eq, htele (M - N)]
      have : (0 : ℝ) ≤ 1 / ((N + (M - N) : ℕ) : ℝ) := by positivity
      linarith
    have hN_inv_le : 1 / (N : ℝ) ≤ 2 * t := by
      have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
      have hN_posR : (0 : ℝ) < N := by linarith
      have ht_inv_twoN : t⁻¹ < 2 * (N : ℝ) := by linarith
      rw [div_le_iff₀ hN_posR]
      calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht0.ne').symm
        _ ≤ (2 * (N : ℝ)) * t := mul_le_mul_of_nonneg_right ht_inv_twoN.le ht0.le
        _ = 2 * t * (N : ℝ) := by ring
    calc ∑ m ∈ Finset.Ico (N + 1) (M + 1), g (m : ℤ)
        ≤ ∑ m ∈ Finset.Ico (N + 1) (M + 1),
            4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := Finset.sum_le_sum hterm_le
      _ = 4 * ∑ m ∈ Finset.Ico (N + 1) (M + 1),
            (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 4 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hsum_tele (by norm_num)
      _ ≤ 4 * (2 * t) := mul_le_mul_of_nonneg_left hN_inv_le (by norm_num)
      _ = 8 * t := by ring
  calc ∑ k ∈ S, b k ^ 2
      ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n := hsum_ST
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, g (m : ℤ) := hsum_Z_le
    _ = 2 * ((∑ m ∈ Finset.Icc 1 N, g (m : ℤ)) +
          ∑ m ∈ Finset.Ico (N + 1) (M + 1), g (m : ℤ)) := by
        rw [hIcc_nat_split, Finset.sum_union hdisj_nat]
    _ ≤ 2 * (t + 8 * t) :=
        mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le) (by norm_num)
    _ = 18 * t := by ring

private lemma ha_sum_le_aux (v : PeriodicSobolev 1 (2 * Real.pi) 1)
    (S : Finset (Fin 1 → ℤ)) :
    ∑ k ∈ S,
        (Real.sqrt (1 + (k 0 : ℝ) ^ 2) *
          (|torusCosCoeff v.val k| + |torusSinCoeff v.val k|)) ^ 2 ≤
      2 * (2 * Real.pi)⁻¹ * ‖v‖ ^ 2 := by
  have hhs := (PeriodicSobolev.hasSum_norm_sq v).mul_left (2 * (2 * Real.pi)⁻¹)
  have hterm (k : Fin 1 → ℤ) :
      (Real.sqrt (1 + (k 0 : ℝ) ^ 2) *
          (|torusCosCoeff v.val k| + |torusSinCoeff v.val k|)) ^ 2 ≤
        2 * (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) := by
    have hpos : 0 ≤ 1 + (k 0 : ℝ) ^ 2 := by positivity
    have hpi : 2 * (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ 1 = 2 := by
      field_simp [Real.two_pi_pos.ne']
    rw [mul_pow, Real.sq_sqrt hpos, ← mul_assoc, ← mul_assoc, hpi, pow_one,
      periodicFreqSq_two_pi_eq]
    nlinarith [sq_nonneg (|torusCosCoeff v.val k| - |torusSinCoeff v.val k|),
      sq_abs (torusCosCoeff v.val k), sq_abs (torusSinCoeff v.val k)]
  calc ∑ k ∈ S, (Real.sqrt (1 + (k 0 : ℝ) ^ 2) *
          (|torusCosCoeff v.val k| + |torusSinCoeff v.val k|)) ^ 2
      ≤ ∑ k ∈ S, 2 * (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ 1 *
          (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ ≤ ∑' k, 2 * (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ 1 *
          (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) :=
        hhs.summable.sum_le_tsum S (fun k _ ↦
          mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (pow_nonneg Real.two_pi_pos.le 1)
              (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 1 k).le) (by positivity)))
    _ = 2 * (2 * Real.pi)⁻¹ * ‖v‖ ^ 2 := hhs.tsum_eq

private lemma holderWith_periodicSobolevLift (v : PeriodicSobolev 1 (2 * Real.pi) 1) :
    ∃ C : ℝ≥0, HolderWith C (1 / 2 : ℝ≥0) (periodicSobolevLift v) := by
  let Cval : ℝ :=
    max (2 * ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖)
      (Real.sqrt (18 / Real.pi) * ‖v‖)
  have hC0 : 0 ≤ Cval := le_max_of_le_left (by positivity)
  let C : ℝ≥0 := ⟨Cval, hC0⟩
  refine ⟨C, fun x y ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  change |periodicSobolevLift v x - periodicSobolevLift v y| ≤ Cval * |x - y| ^ (1 / 2 : ℝ)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases h1 : 1 ≤ |x - y|
  · have hnorm (z : ℝ) : |periodicSobolevLift v z| ≤
        ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ := by
      simpa [periodicSobolevLift_def, Real.norm_eq_abs] using
        (PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v).norm_coe_le_norm
          (torusLift1D (2 * Real.pi) z)
    have hdiff : |periodicSobolevLift v x - periodicSobolevLift v y| ≤
        2 * ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ := by
      calc |periodicSobolevLift v x - periodicSobolevLift v y|
          ≤ |periodicSobolevLift v x| + |periodicSobolevLift v y| := abs_sub _ _
        _ ≤ ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ +
              ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ :=
            add_le_add (hnorm x) (hnorm y)
        _ = 2 * ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ := by ring
    have hrpow : (1 : ℝ) ≤ |x - y| ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    calc |periodicSobolevLift v x - periodicSobolevLift v y|
        ≤ Cval * 1 := by rw [mul_one]; exact hdiff.trans (le_max_left _ _)
      _ ≤ Cval * |x - y| ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow hC0
  · push Not at h1
    let c := fun k ↦ torusCosCoeff v.val k
    let s := fun k ↦ torusSinCoeff v.val k
    let term : ℝ → (Fin 1 → ℤ) → ℝ := fun z k ↦
      c k * (mFourier k (torusLift1D (2 * Real.pi) z)).re -
        s k * (mFourier k (torusLift1D (2 * Real.pi) z)).im
    have hterm_eq (z : ℝ) (k : Fin 1 → ℤ) :
        term z k = c k * Real.cos ((k 0 : ℝ) * z) - s k * Real.sin ((k 0 : ℝ) * z) := by
      obtain ⟨hre, him⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) k z
      have harg : 2 * Real.pi * (k 0 : ℝ) * z / (2 * Real.pi) = (k 0 : ℝ) * z := by
        field_simp [Real.two_pi_pos.ne']
      rw [harg] at hre him
      simp only [term, hre, him]
    have hcoeff_sum : Summable fun k : Fin 1 → ℤ ↦ |c k| + |s k| := by
      have hmem := (memPeriodicSobolev_iff (2 * Real.pi) 1 v.val).1 v.mem
      have hinv := summable_inv_one_add_sq_finOne
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hmem.mul_left 2).add (hinv.mul_left 2))
      have hpos : 0 < 1 + (k 0 : ℝ) ^ 2 := by positivity
      have hsq1 : |c k| ≤ ((1 + (k 0 : ℝ) ^ 2) * c k ^ 2 + (1 + (k 0 : ℝ) ^ 2)⁻¹) := by
        have hmul := mul_nonneg hpos.le (sq_nonneg (|c k| - (1 + (k 0 : ℝ) ^ 2)⁻¹))
        have hexp : (1 + (k 0 : ℝ) ^ 2) * (|c k| - (1 + (k 0 : ℝ) ^ 2)⁻¹) ^ 2 =
            (1 + (k 0 : ℝ) ^ 2) * c k ^ 2 - 2 * |c k| + (1 + (k 0 : ℝ) ^ 2)⁻¹ := by
          rw [← sq_abs (c k)]
          field_simp [hpos.ne']
          ring
        linarith [hmul, hexp, abs_nonneg (c k)]
      have hsq2 : |s k| ≤ ((1 + (k 0 : ℝ) ^ 2) * s k ^ 2 + (1 + (k 0 : ℝ) ^ 2)⁻¹) := by
        have hmul := mul_nonneg hpos.le (sq_nonneg (|s k| - (1 + (k 0 : ℝ) ^ 2)⁻¹))
        have hexp : (1 + (k 0 : ℝ) ^ 2) * (|s k| - (1 + (k 0 : ℝ) ^ 2)⁻¹) ^ 2 =
            (1 + (k 0 : ℝ) ^ 2) * s k ^ 2 - 2 * |s k| + (1 + (k 0 : ℝ) ^ 2)⁻¹ := by
          rw [← sq_abs (s k)]
          field_simp [hpos.ne']
          ring
        linarith [hmul, hexp, abs_nonneg (s k)]
      have hfreq : (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 * (c k ^ 2 + s k ^ 2) =
          (1 + (k 0 : ℝ) ^ 2) * c k ^ 2 + (1 + (k 0 : ℝ) ^ 2) * s k ^ 2 := by
        rw [pow_one, periodicFreqSq_two_pi_eq]; ring
      dsimp only [c, s] at hsq1 hsq2 ⊢
      rw [hfreq]
      have hnonneg : 0 ≤ (1 + (k 0 : ℝ) ^ 2) * torusCosCoeff v.val k ^ 2 +
          (1 + (k 0 : ℝ) ^ 2) * torusSinCoeff v.val k ^ 2 := by positivity
      linarith
    have hterm_sum (z : ℝ) : Summable (term z) := by
      refine Summable.of_norm_bounded hcoeff_sum fun k ↦ ?_
      rw [hterm_eq z k, Real.norm_eq_abs]
      calc |c k * Real.cos ((k 0 : ℝ) * z) - s k * Real.sin ((k 0 : ℝ) * z)|
          ≤ |c k * Real.cos ((k 0 : ℝ) * z)| + |s k * Real.sin ((k 0 : ℝ) * z)| := abs_sub _ _
        _ = |c k| * |Real.cos ((k 0 : ℝ) * z)| + |s k| * |Real.sin ((k 0 : ℝ) * z)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |c k| * 1 + |s k| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |c k| + |s k| := by ring
    have hdiff_eq : periodicSobolevLift v x - periodicSobolevLift v y =
        ∑' k : Fin 1 → ℤ, (term x k - term y k) := by
      simp only [periodicSobolevLift_def, PeriodicSobolev.continuousRepOneCLM_apply_eq_tsum]
      exact ((hterm_sum x).tsum_sub (hterm_sum y)).symm
    let t := |x - y|
    let a : (Fin 1 → ℤ) → ℝ := fun k ↦ Real.sqrt (1 + (k 0 : ℝ) ^ 2) * (|c k| + |s k|)
    let b : (Fin 1 → ℤ) → ℝ := fun k ↦
      if k = 0 then 0 else min (2 : ℝ) (|(k 0 : ℝ)| * t) / Real.sqrt (1 + (k 0 : ℝ) ^ 2)
    have hterm_bd (k : Fin 1 → ℤ) : |term x k - term y k| ≤ a k * b k := by
      by_cases hk : k = 0
      · subst hk
        simp only [hterm_eq, Fin.isValue, Pi.zero_apply, Int.cast_zero, zero_mul, Real.cos_zero,
          mul_one, Real.sin_zero, mul_zero, sub_zero, sub_self, abs_zero, b, ↓reduceIte, mul_zero,
          le_refl]
      · have hpos : 0 < 1 + (k 0 : ℝ) ^ 2 := by positivity
        have hsqrt_pos : 0 < Real.sqrt (1 + (k 0 : ℝ) ^ 2) := Real.sqrt_pos.mpr hpos
        have hcos_bd : |Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)| ≤
            min (2 : ℝ) (|(k 0 : ℝ)| * t) := by
          refine le_min ?_ ?_
          · calc |Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)|
                ≤ |Real.cos ((k 0 : ℝ) * x)| + |Real.cos ((k 0 : ℝ) * y)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              _ = 2 := by norm_num
          · calc |Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)|
                ≤ |(k 0 : ℝ) * x - (k 0 : ℝ) * y| := Real.abs_cos_sub_cos_le _ _
              _ = |(k 0 : ℝ)| * t := by rw [← mul_sub, abs_mul]
        have hsin_bd : |Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y)| ≤
            min (2 : ℝ) (|(k 0 : ℝ)| * t) := by
          refine le_min ?_ ?_
          · calc |Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y)|
                ≤ |Real.sin ((k 0 : ℝ) * x)| + |Real.sin ((k 0 : ℝ) * y)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              _ = 2 := by norm_num
          · calc |Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y)|
                ≤ |(k 0 : ℝ) * x - (k 0 : ℝ) * y| := Real.abs_sin_sub_sin_le _ _
              _ = |(k 0 : ℝ)| * t := by rw [← mul_sub, abs_mul]
        have heq_sub : term x k - term y k =
            c k * (Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)) -
              s k * (Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y)) := by
          rw [hterm_eq x k, hterm_eq y k]; ring
        have hbd1 : |term x k - term y k| ≤ (|c k| + |s k|) * min (2 : ℝ) (|(k 0 : ℝ)| * t) := by
          rw [heq_sub]
          calc |c k * (Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)) -
                  s k * (Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y))|
              ≤ |c k| * |Real.cos ((k 0 : ℝ) * x) - Real.cos ((k 0 : ℝ) * y)| +
                  |s k| * |Real.sin ((k 0 : ℝ) * x) - Real.sin ((k 0 : ℝ) * y)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
            _ ≤ |c k| * min (2 : ℝ) (|(k 0 : ℝ)| * t) +
                  |s k| * min (2 : ℝ) (|(k 0 : ℝ)| * t) :=
                add_le_add (mul_le_mul_of_nonneg_left hcos_bd (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hsin_bd (abs_nonneg _))
            _ = (|c k| + |s k|) * min (2 : ℝ) (|(k 0 : ℝ)| * t) := by ring
        have hab : a k * b k = (|c k| + |s k|) * min (2 : ℝ) (|(k 0 : ℝ)| * t) := by
          simp only [a, b, hk, ↓reduceIte]
          field_simp [hsqrt_pos.ne']
        exact hbd1.trans_eq hab.symm
    have ha_sq_sum : Summable fun k : Fin 1 → ℤ ↦ a k ^ 2 := by
      have hmem := (memPeriodicSobolev_iff (2 * Real.pi) 1 v.val).1 v.mem
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hmem.mul_left 2)
      have hpos : 0 ≤ 1 + (k 0 : ℝ) ^ 2 := by positivity
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt hpos, pow_one, periodicFreqSq_two_pi_eq]
      nlinarith [sq_nonneg (|c k| - |s k|), sq_abs (c k), sq_abs (s k)]
    have hb_sq_sum : Summable fun k : Fin 1 → ℤ ↦ b k ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (summable_inv_one_add_sq_finOne.mul_left 4)
      by_cases hk : k = 0
      · subst hk; simp [b]
      · have hpos : 0 < 1 + (k 0 : ℝ) ^ 2 := by positivity
        simp only [b, hk, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le]
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
        have hmin : min (2 : ℝ) (|(k 0 : ℝ)| * t) ≤ 2 := min_le_left _ _
        have hmin0 : 0 ≤ min (2 : ℝ) (|(k 0 : ℝ)| * t) :=
          le_min (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        nlinarith
    have hab_sum : Summable fun k : Fin 1 → ℤ ↦ a k * b k := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (by positivity) (by dsimp only [b]; split_ifs <;> positivity))
        (fun k ↦ by nlinarith [sq_nonneg (a k - b k)])
        ((ha_sq_sum.add hb_sq_sum).mul_left (1 / 2))
    have hfin_le (S : Finset (Fin 1 → ℤ)) :
        ∑ k ∈ S, a k * b k ≤ Real.sqrt (18 / Real.pi) * ‖v‖ * t ^ (1 / 2 : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
        (by dsimp only [b]; split_ifs <;> positivity)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
      refine hsqrt.trans ?_
      have h1_le := Real.sqrt_le_sqrt (ha_sum_le_aux v S)
      have h2_le := Real.sqrt_le_sqrt (hb_sum_le_aux t hxy_pos h1 S)
      refine (mul_le_mul h1_le h2_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : 2 * (2 * Real.pi)⁻¹ * ‖v‖ ^ 2 * (18 * t) =
          (18 / Real.pi) * ‖v‖ ^ 2 * t := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg v)]
      simp_rw [Real.sqrt_eq_rpow]
    have htsum_bd : ∑' k : Fin 1 → ℤ, a k * b k ≤
        Real.sqrt (18 / Real.pi) * ‖v‖ * t ^ (1 / 2 : ℝ) :=
      le_of_tendsto hab_sum.hasSum (Eventually.of_forall hfin_le)
    have hnorm_bd : |periodicSobolevLift v x - periodicSobolevLift v y| ≤
        Real.sqrt (18 / Real.pi) * ‖v‖ * t ^ (1 / 2 : ℝ) := by
      rw [hdiff_eq]
      have hdiff_sum : Summable fun k : Fin 1 → ℤ ↦ term x k - term y k :=
        (hterm_sum x).sub (hterm_sum y)
      calc |∑' k : Fin 1 → ℤ, (term x k - term y k)|
          ≤ ∑' k : Fin 1 → ℤ, |term x k - term y k| :=
            norm_tsum_le_tsum_norm hdiff_sum.norm
        _ ≤ ∑' k : Fin 1 → ℤ, a k * b k :=
            le_of_tendsto_of_tendsto hdiff_sum.norm.hasSum hab_sum.hasSum
              (Eventually.of_forall fun S ↦ Finset.sum_le_sum fun k _ ↦ hterm_bd k)
        _ ≤ Real.sqrt (18 / Real.pi) * ‖v‖ * t ^ (1 / 2 : ℝ) := htsum_bd
    exact hnorm_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (abs_nonneg _) _))

private lemma memHolder_periodicSobolevLift (v : PeriodicSobolev 1 (2 * Real.pi) 1) :
    MemHolder (1 / 2 : ℝ≥0) (periodicSobolevLift v) := by
  obtain ⟨C, hC⟩ := holderWith_periodicSobolevLift v
  exact hC.memHolder

private noncomputable def periodicSobolevLiftHolder
    (v : PeriodicSobolev 1 (2 * Real.pi) 1) :
    TauCeti.PeriodicHolderSpace (2 * Real.pi) (1 / 2 : ℝ≥0) ℝ :=
  TauCeti.PeriodicHolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (periodicSobolevLift v)
      (continuous_periodicSobolevLift v)
      ‖PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v‖ fun x ↦ by
        simpa [periodicSobolevLift_def] using
          (PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v).norm_coe_le_norm
            (torusLift1D (2 * Real.pi) x))
    (memHolder_periodicSobolevLift v)
    (periodic_periodicSobolevLift v)

private theorem periodicSobolevLiftHolder_apply (v : PeriodicSobolev 1 (2 * Real.pi) 1)
    (x : ℝ) : periodicSobolevLiftHolder v x = periodicSobolevLift v x := by
  exact TauCeti.PeriodicHolderSpace.ofBoundedContinuousFunction_apply _
    (memHolder_periodicSobolevLift v) (periodic_periodicSobolevLift v) x

private lemma fourierCoeffL_compLeft_ofReal_eq_zero {β : ℝ≥0} (k : ℤ)
    (v : TauCeti.PeriodicHolderSpace (2 * Real.pi) β ℝ)
    (hcos : ∫ t in (0 : ℝ)..(2 * Real.pi), v t * Real.cos ((k : ℝ) * t) = 0)
    (hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), v t * Real.sin ((k : ℝ) * t) = 0) :
    TauCeti.PeriodicHolderSpace.fourierCoeffL k
      (TauCeti.PeriodicHolderSpace.compLeftL Complex.ofRealCLM v) = 0 := by
  rw [TauCeti.PeriodicHolderSpace.fourierCoeffL_def]
  have hfun :
      (fun t : ℝ ↦
        Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) •
          TauCeti.PeriodicHolderSpace.compLeftL Complex.ofRealCLM v t) =
      fun t : ℝ ↦
        (((v t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) -
          ((v t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [TauCeti.PeriodicHolderSpace.compLeftL_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      show -((k : ℂ) * (t : ℂ) * Complex.I) = (-((k : ℝ) * t) : ℝ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ ((v t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (v.continuous.mul (by fun_prop))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ((v t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp
      (v.continuous.mul (by fun_prop))).mul continuous_const).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcos, hsin]
  simp

private theorem intervalIntegral_periodicSobolevLift_mul_cos_sin
    (w : PeriodicSobolev 1 (2 * Real.pi) 1) (k : Fin 1 → ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), periodicSobolevLift w t * Real.cos ((k 0 : ℝ) * t) =
      (2 * Real.pi) * torusCosCoeff w.val k ∧
    ∫ t in (0 : ℝ)..(2 * Real.pi), periodicSobolevLift w t * Real.sin ((k 0 : ℝ) * t) =
      -(2 * Real.pi) * torusSinCoeff w.val k := by
  let g : C(UnitAddTorus (Fin 1), ℝ) := PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) w
  have hcos_ae : torusCosCoeff w.val k = torusCosCoeff (g : UnitAddTorus (Fin 1) → ℝ) k :=
    (PeriodicSobolev.torusCosCoeff_continuousRepOneCLM (L := 2 * Real.pi) w k).symm
  have hsin_ae : torusSinCoeff w.val k = torusSinCoeff (g : UnitAddTorus (Fin 1) → ℝ) k :=
    (PeriodicSobolev.torusSinCoeff_continuousRepOneCLM (L := 2 * Real.pi) w k).symm
  let Φcos : UnitAddTorus (Fin 1) → ℝ := fun z ↦ (mFourier (-k) z).re * g z
  let Φsin : UnitAddTorus (Fin 1) → ℝ := fun z ↦ (mFourier (-k) z).im * g z
  have hΦcos_cont : Continuous Φcos :=
    (Complex.continuous_re.comp (mFourier (-k)).continuous).mul g.continuous
  have hΦsin_cont : Continuous Φsin :=
    (Complex.continuous_im.comp (mFourier (-k)).continuous).mul g.continuous
  have hcos_lift (t : ℝ) :
      Φcos (torusLift1D (2 * Real.pi) t) =
        periodicSobolevLift w t * Real.cos ((k 0 : ℝ) * t) := by
    obtain ⟨hre, _⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) (-k) t
    have harg : 2 * Real.pi * ((-k) 0 : ℝ) * t / (2 * Real.pi) = -((k 0 : ℝ) * t) := by
      simp only [Pi.neg_apply, Int.cast_neg]
      field_simp [Real.two_pi_pos.ne']
    rw [harg, Real.cos_neg] at hre
    simp only [Φcos, hre, periodicSobolevLift_def, g]
    ring
  have hsin_lift (t : ℝ) :
      Φsin (torusLift1D (2 * Real.pi) t) =
        -(periodicSobolevLift w t * Real.sin ((k 0 : ℝ) * t)) := by
    obtain ⟨_, him⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) (-k) t
    have harg : 2 * Real.pi * ((-k) 0 : ℝ) * t / (2 * Real.pi) = -((k 0 : ℝ) * t) := by
      simp only [Pi.neg_apply, Int.cast_neg]
      field_simp [Real.two_pi_pos.ne']
    rw [harg, Real.sin_neg] at him
    simp only [Φsin, him, periodicSobolevLift_def, g]
    ring
  have hlift_cos := intervalIntegral_torusLift1D Real.two_pi_pos Φcos
    hΦcos_cont.aestronglyMeasurable 0
  have hlift_sin := intervalIntegral_torusLift1D Real.two_pi_pos Φsin
    hΦsin_cont.aestronglyMeasurable 0
  rw [zero_add] at hlift_cos hlift_sin
  constructor
  · rw [hcos_ae, torusCosCoeff_def]
    simp_rw [smul_eq_mul, ← hcos_lift]
    rw [hlift_cos, integral_periodicBoxMeasure_real Real.two_pi_pos.le Φcos, pow_one]
  · rw [hsin_ae, torusSinCoeff_def]
    have hneg_eq :
        ∫ t in (0 : ℝ)..(2 * Real.pi), periodicSobolevLift w t * Real.sin ((k 0 : ℝ) * t) =
          -(∫ t in (0 : ℝ)..(2 * Real.pi), Φsin (torusLift1D (2 * Real.pi) t)) := by
      simp_rw [hsin_lift, intervalIntegral.integral_neg, neg_neg]
    rw [hneg_eq, hlift_sin, integral_periodicBoxMeasure_real Real.two_pi_pos.le Φsin, pow_one]
    simp only [Φsin, smul_eq_mul]; ring

/-- For every `u ∈ H^2_per([0, 2π])` and every `x : ℝ`, the continuous representative of `u`
admits a pointwise periodic Dirichlet-to-Neumann value `HasPeriodicDtN` equal to the continuous
representative of `babenkoDeepWaterCLM 1 u`. -/
theorem hasPeriodicDtN_periodicSobolevLift_of_H2 (u : PeriodicSobolev 1 (2 * Real.pi) 2)
    (x : ℝ) :
    HasPeriodicDtN (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)) x
      (periodicSobolevLift (babenkoDeepWaterCLM 1 u) x) := by
  let f : ℝ → ℝ := periodicSobolevLift (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)
  let w : PeriodicSobolev 1 (2 * Real.pi) 1 := periodicPartialDeriv 1 (2 * Real.pi) 1 0 u
  let hw : TauCeti.PeriodicHolderSpace (2 * Real.pi) (1 / 2 : ℝ≥0) ℝ :=
    periodicSobolevLiftHolder w
  let Hg : TauCeti.PeriodicHolderSpace (2 * Real.pi) (1 / 2 : ℝ≥0) ℝ :=
    TauCeti.PeriodicHolderSpace.periodicHilbertL
      (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) hw
  let Kf : TauCeti.PeriodicHolderSpace (2 * Real.pi) (1 / 2 : ℝ≥0) ℝ :=
    periodicSobolevLiftHolder (babenkoDeepWaterCLM 1 u)
  have hderiv_f : deriv f = (hw : ℝ → ℝ) := by
    funext y
    have hd := PeriodicSobolev.hasDerivAt_continuousRepOne_lift (L := 2 * Real.pi) u y
    have hf_eq : f = fun t ↦
        PeriodicSobolev.continuousRepOneCLM (2 * Real.pi)
          (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u) (torusLift1D (2 * Real.pi) t) :=
      funext fun t ↦ periodicSobolevLift_def _ t
    rw [hf_eq, hd.deriv, periodicSobolevLiftHolder_apply, periodicSobolevLift_def]
  have hpv : HasPeriodicHilbertPV (hw : ℝ → ℝ) x (-Hg x) := by
    have hpr := hasPeriodicHilbertPV_of_periodicHolder
      (by norm_num : (0 : ℝ≥0) < 1 / 2) hw x
    simpa only [Hg, TauCeti.PeriodicHolderSpace.periodicHilbertL_apply] using hpr
  have hdtn_Hg : HasPeriodicDtN f x (Hg x) := by
    rw [hasPeriodicDtN_def, hderiv_f]
    exact hpv
  have hHg_eq_Kf : Hg = Kf := by
    suffices hdiff : Hg - Kf = 0 by exact sub_eq_zero.mp hdiff
    have hc : TauCeti.PeriodicHolderSpace.compLeftL Complex.ofRealCLM (Hg - Kf) = 0 := by
      refine TauCeti.PeriodicHolderSpace.eq_zero_of_forall_fourierCoeffL_eq_zero fun k ↦ ?_
      refine fourierCoeffL_compLeft_ofReal_eq_zero k (Hg - Kf) ?_ ?_
      · simp_rw [TauCeti.PeriodicHolderSpace.sub_apply, sub_mul]
        have hi1 : IntervalIntegrable (fun t ↦ Hg t * Real.cos ((k : ℝ) * t)) volume 0
            (2 * Real.pi) :=
          (Hg.continuous.mul (by fun_prop)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t ↦ Kf t * Real.cos ((k : ℝ) * t)) volume 0
            (2 * Real.pi) :=
          (Kf.continuous.mul (by fun_prop)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero]
        let kn : Fin 1 → ℤ := fun _ ↦ k
        have hk0 : (kn 0 : ℝ) = (k : ℝ) := rfl
        have hKf_int :
            ∫ t in (0 : ℝ)..(2 * Real.pi), Kf t * Real.cos ((k : ℝ) * t) =
              (2 * Real.pi) * |(k : ℝ)| * torusCosCoeff u.val kn := by
          simp_rw [Kf, periodicSobolevLiftHolder_apply]
          rw [← hk0,
            (intervalIntegral_periodicSobolevLift_mul_cos_sin (babenkoDeepWaterCLM 1 u) kn).1,
            torusCosCoeff_babenkoDeepWaterCLM, hk0]
          ring
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have hk_nat : 1 ≤ (-k).natAbs := by omega
          have hkn : ((-k).natAbs : ℝ) = -(k : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega), Int.cast_neg]
          have hcos_neg : ∀ t : ℝ, Real.cos ((k : ℝ) * t) =
              Real.cos ((((-k).natAbs : ℕ) : ℝ) * t) := fun t ↦ by
            rw [hkn, neg_mul, Real.cos_neg]
          have hsin_neg : ∀ t : ℝ, Real.sin ((((-k).natAbs : ℕ) : ℝ) * t) =
              -Real.sin ((k : ℝ) * t) := fun t ↦ by
            rw [hkn, neg_mul, Real.sin_neg]
          have hHg_int :
              ∫ t in (0 : ℝ)..(2 * Real.pi), Hg t * Real.cos ((k : ℝ) * t) =
                (2 * Real.pi) * |(k : ℝ)| * torusCosCoeff u.val kn := by
            simp_rw [hcos_neg]
            rw [TauCeti.PeriodicHolderSpace.integral_periodicHilbertL_mul_cos
              (by norm_num) (by norm_num) hk_nat hw]
            dsimp only [hw]
            simp_rw [hsin_neg, mul_neg, intervalIntegral.integral_neg, neg_neg,
              periodicSobolevLiftHolder_apply]
            rw [← hk0, (intervalIntegral_periodicSobolevLift_mul_cos_sin w kn).2,
              torusSinCoeff_periodicPartialDeriv (L := 2 * Real.pi) 0 u kn]
            have hpi : 2 * Real.pi * (kn 0 : ℝ) / (2 * Real.pi) = (k : ℝ) := by
              rw [hk0]; field_simp [Real.two_pi_pos.ne']
            rw [hpi, abs_of_neg (Int.cast_lt_zero.mpr hk_neg)]
            ring
          exact hHg_int.trans hKf_int.symm
        · simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hKf_int ⊢
          rw [TauCeti.PeriodicHolderSpace.integral_periodicHilbertL _ _ hw, hKf_int]
          simp
        · have hk_nat : 1 ≤ k.natAbs := by omega
          have hkn : (k.natAbs : ℝ) = (k : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
          have hHg_int :
              ∫ t in (0 : ℝ)..(2 * Real.pi), Hg t * Real.cos ((k : ℝ) * t) =
                (2 * Real.pi) * |(k : ℝ)| * torusCosCoeff u.val kn := by
            simp_rw [← hkn]
            rw [TauCeti.PeriodicHolderSpace.integral_periodicHilbertL_mul_cos
              (by norm_num) (by norm_num) hk_nat hw, hkn]
            dsimp only [hw]
            simp_rw [periodicSobolevLiftHolder_apply]
            rw [← hk0, (intervalIntegral_periodicSobolevLift_mul_cos_sin w kn).2,
              torusSinCoeff_periodicPartialDeriv (L := 2 * Real.pi) 0 u kn]
            have hpi : 2 * Real.pi * (kn 0 : ℝ) / (2 * Real.pi) = (k : ℝ) := by
              rw [hk0]; field_simp [Real.two_pi_pos.ne']
            rw [hpi, abs_of_pos (Int.cast_pos.mpr hk_pos)]
            ring
          exact hHg_int.trans hKf_int.symm
      · simp_rw [TauCeti.PeriodicHolderSpace.sub_apply, sub_mul]
        have hi1 : IntervalIntegrable (fun t ↦ Hg t * Real.sin ((k : ℝ) * t)) volume 0
            (2 * Real.pi) :=
          (Hg.continuous.mul (by fun_prop)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t ↦ Kf t * Real.sin ((k : ℝ) * t)) volume 0
            (2 * Real.pi) :=
          (Kf.continuous.mul (by fun_prop)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero]
        let kn : Fin 1 → ℤ := fun _ ↦ k
        have hk0 : (kn 0 : ℝ) = (k : ℝ) := rfl
        have hKf_int :
            ∫ t in (0 : ℝ)..(2 * Real.pi), Kf t * Real.sin ((k : ℝ) * t) =
              -(2 * Real.pi) * |(k : ℝ)| * torusSinCoeff u.val kn := by
          simp_rw [Kf, periodicSobolevLiftHolder_apply]
          rw [← hk0,
            (intervalIntegral_periodicSobolevLift_mul_cos_sin (babenkoDeepWaterCLM 1 u) kn).2,
            torusSinCoeff_babenkoDeepWaterCLM, hk0]
          ring
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have hk_nat : 1 ≤ (-k).natAbs := by omega
          have hkn : ((-k).natAbs : ℝ) = -(k : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega), Int.cast_neg]
          have hsin_neg : ∀ t : ℝ, Real.sin ((k : ℝ) * t) =
              -Real.sin ((((-k).natAbs : ℕ) : ℝ) * t) := fun t ↦ by
            rw [hkn, neg_mul, Real.sin_neg, neg_neg]
          have hcos_neg : ∀ t : ℝ, Real.cos ((((-k).natAbs : ℕ) : ℝ) * t) =
              Real.cos ((k : ℝ) * t) := fun t ↦ by
            rw [hkn, neg_mul, Real.cos_neg]
          have hHg_int :
              ∫ t in (0 : ℝ)..(2 * Real.pi), Hg t * Real.sin ((k : ℝ) * t) =
                -(2 * Real.pi) * |(k : ℝ)| * torusSinCoeff u.val kn := by
            simp_rw [hsin_neg, mul_neg, intervalIntegral.integral_neg]
            rw [TauCeti.PeriodicHolderSpace.integral_periodicHilbertL_mul_sin
              (by norm_num) (by norm_num) hk_nat hw]
            dsimp only [hw]
            simp_rw [hcos_neg, periodicSobolevLiftHolder_apply]
            rw [← hk0, (intervalIntegral_periodicSobolevLift_mul_cos_sin w kn).1,
              torusCosCoeff_periodicPartialDeriv (L := 2 * Real.pi) 0 u kn]
            have hpi : 2 * Real.pi * (kn 0 : ℝ) / (2 * Real.pi) = (k : ℝ) := by
              rw [hk0]; field_simp [Real.two_pi_pos.ne']
            rw [hpi, abs_of_neg (Int.cast_lt_zero.mpr hk_neg)]
            ring
          exact hHg_int.trans hKf_int.symm
        · simp
        · have hk_nat : 1 ≤ k.natAbs := by omega
          have hkn : (k.natAbs : ℝ) = (k : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
          simp_rw [← hkn]
          rw [TauCeti.PeriodicHolderSpace.integral_periodicHilbertL_mul_sin
            (by norm_num) (by norm_num) hk_nat hw, hkn]
          dsimp only [hw]
          simp_rw [periodicSobolevLiftHolder_apply]
          rw [← hk0, (intervalIntegral_periodicSobolevLift_mul_cos_sin w kn).1,
            torusCosCoeff_periodicPartialDeriv (L := 2 * Real.pi) 0 u kn]
          have hpi : 2 * Real.pi * (kn 0 : ℝ) / (2 * Real.pi) = (k : ℝ) := by
            rw [hk0]; field_simp [Real.two_pi_pos.ne']
          rw [hpi, hKf_int, abs_of_pos (Int.cast_pos.mpr hk_pos)]
          ring
    exact TauCeti.PeriodicHolderSpace.ext fun t ↦ by
      have ht := congrArg
        (fun z : TauCeti.PeriodicHolderSpace (2 * Real.pi) (1 / 2) ℂ ↦ (z t).re) hc
      simpa [TauCeti.PeriodicHolderSpace.compLeftL_apply] using ht
  have hval_eq : Hg x = periodicSobolevLift (babenkoDeepWaterCLM 1 u) x := by
    rw [hHg_eq_Kf, periodicSobolevLiftHolder_apply]
  exact hval_eq ▸ hdtn_Hg

/-- Pointwise identification `periodicDtN (periodicSobolevLift (toLower _ u)) x =
periodicSobolevLift (babenkoDeepWaterCLM 1 u) x` for every `u ∈ H^2_per([0, 2π])` and
`x : ℝ`. -/
theorem periodicDtN_periodicSobolevLift_eq_of_H2 (u : PeriodicSobolev 1 (2 * Real.pi) 2)
    (x : ℝ) :
    periodicDtN (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)) x =
      periodicSobolevLift (babenkoDeepWaterCLM 1 u) x :=
  (hasPeriodicDtN_periodicSobolevLift_of_H2 u x).periodicDtN_eq

private lemma ae_volume_torusLift1D_of_ae_periodicBoxMeasure
    {P : UnitAddTorus (Fin 1) → Prop}
    (hP : ∀ᵐ z ∂(periodicBoxMeasure 1 (2 * Real.pi)), P z) :
    ∀ᵐ x ∂volume, P (torusLift1D (2 * Real.pi) x) := by
  let s : ℤ → Set ℝ := fun n ↦ Set.Ioc (2 * Real.pi * n) (2 * Real.pi * n + 2 * Real.pi)
  have hcover : (⋃ n : ℤ, s n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, s]
    let m : ℤ := Int.ceil (x / (2 * Real.pi)) - 1
    refine ⟨m, ?_, ?_⟩
    · have hlt : (m : ℝ) < x / (2 * Real.pi) := by
        dsimp only [m]
        push_cast
        have := Int.ceil_lt_add_one (x / (2 * Real.pi))
        linarith
      calc 2 * Real.pi * (m : ℝ) < 2 * Real.pi * (x / (2 * Real.pi)) :=
            mul_lt_mul_of_pos_left hlt Real.two_pi_pos
        _ = x := by field_simp [Real.two_pi_pos.ne']
    · have hle : x / (2 * Real.pi) ≤ (m : ℝ) + 1 := by
        dsimp only [m]
        push_cast
        linarith [Int.le_ceil (x / (2 * Real.pi))]
      calc x = 2 * Real.pi * (x / (2 * Real.pi)) := by field_simp [Real.two_pi_pos.ne']
        _ ≤ 2 * Real.pi * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hle Real.two_pi_pos.le
        _ = 2 * Real.pi * (m : ℝ) + 2 * Real.pi := by ring
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ P (torusLift1D (2 * Real.pi) x)} ⊆
      ⋃ n : ℤ, ({x : ℝ | ¬ P (torusLift1D (2 * Real.pi) x)} ∩ s n) := by
    intro x hx
    have hmem : x ∈ ⋃ n : ℤ, s n := hcover ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hae_n := ae_torusLift1D_of_ae_periodicBoxMeasure Real.two_pi_pos hP (2 * Real.pi * n)
  rw [ae_iff] at hae_n
  rwa [Measure.restrict_apply' measurableSet_Ioc] at hae_n

/-- Almost-everywhere $L^2$ identification on `H^2_per([0, 2π])`: `(babenkoDeepWaterCLM 0
(toLower _ u)).toL2` agrees almost everywhere on `ℝ` under `torusLift1D (2 * Real.pi)` with
`periodicDtN (periodicSobolevLift (toLower _ u))`. -/
theorem babenkoDeepWaterCLM_toL2_ae_eq_periodicDtN_of_H2
    (u : PeriodicSobolev 1 (2 * Real.pi) 2) :
    ∀ᵐ x ∂volume,
      (babenkoDeepWaterCLM 0 (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)).toL2
          (torusLift1D (2 * Real.pi) x) =
        periodicDtN
          (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)) x := by
  have hval_eq :
      (babenkoDeepWaterCLM 0 (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)).toL2 =
        (babenkoDeepWaterCLM 1 u).val := by
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [PeriodicSobolev.toL2_apply, torusCosCoeff_babenkoDeepWaterCLM,
        PeriodicSobolev.val_toLower]
    · simp only [PeriodicSobolev.toL2_apply, torusSinCoeff_babenkoDeepWaterCLM,
        PeriodicSobolev.val_toLower]
  have hae_torus :
      ∀ᵐ z ∂(periodicBoxMeasure 1 (2 * Real.pi)),
        (babenkoDeepWaterCLM 0 (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)).toL2 z =
          PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) (babenkoDeepWaterCLM 1 u) z := by
    rw [hval_eq]
    exact PeriodicSobolev.continuousRepOneCLM_ae_eq (L := 2 * Real.pi) (babenkoDeepWaterCLM 1 u)
  filter_upwards [ae_volume_torusLift1D_of_ae_periodicBoxMeasure hae_torus] with x hx
  rw [hx]
  exact (periodicDtN_periodicSobolevLift_eq_of_H2 u x).symm

/-- Density bridge on `H^1_per([0, 2π])`: for every `u ∈ H^1_per([0, 2π])`, its finite-frequency
truncations `freqTrunc S u` converge to `u` in `H^1_per`, `babenkoDeepWaterCLM 0 (freqTrunc S u)`
converges to `babenkoDeepWaterCLM 0 u` in `H^0_per`, and on each `freqTrunc S u` the pointwise
operator `periodicDtN` agrees everywhere with `babenkoDeepWaterCLM 1` and a.e. with
`babenkoDeepWaterCLM 0`. -/
theorem tendsto_freqTrunc_and_periodicDtN_eq (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    Tendsto (fun S : Finset (Fin 1 → ℤ) ↦ PeriodicSobolev.freqTrunc S u) atTop (𝓝 u) ∧
    Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
        babenkoDeepWaterCLM 0 (PeriodicSobolev.freqTrunc S u))
      atTop (𝓝 (babenkoDeepWaterCLM 0 u)) ∧
    (∀ S : Finset (Fin 1 → ℤ), ∃ w : PeriodicSobolev 1 (2 * Real.pi) 2,
      PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) w = PeriodicSobolev.freqTrunc S u ∧
      (∀ x : ℝ, periodicDtN (periodicSobolevLift (PeriodicSobolev.freqTrunc S u)) x =
        periodicSobolevLift (babenkoDeepWaterCLM 1 w) x) ∧
      (∀ᵐ x ∂volume,
        (babenkoDeepWaterCLM 0 (PeriodicSobolev.freqTrunc S u)).toL2
            (torusLift1D (2 * Real.pi) x) =
          periodicDtN (periodicSobolevLift (PeriodicSobolev.freqTrunc S u)) x)) := by
  refine ⟨PeriodicSobolev.tendsto_freqTrunc u,
    (babenkoDeepWaterCLM 0).continuous.continuousAt.tendsto.comp
      (PeriodicSobolev.tendsto_freqTrunc u), fun S ↦ ?_⟩
  let T : Finset (Fin 1 → ℤ) := S ∪ S.image Neg.neg
  have hT_symm (k : Fin 1 → ℤ) : -k ∈ T ↔ k ∈ T := by
    simp only [T, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hk | ⟨j, hj, hjk⟩)
      · right; exact ⟨-k, hk, by simp⟩
      · left; rw [← neg_neg k, ← hjk, neg_neg]; exact hj
    · rintro (hk | ⟨j, hj, hjk⟩)
      · right; exact ⟨k, hk, rfl⟩
      · left; rw [← hjk, neg_neg]; exact hj
  let w : PeriodicSobolev 1 (2 * Real.pi) 2 :=
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ if k ∈ T then torusCosCoeff u.val k else 0)
      (fun k ↦ if k ∈ T then torusSinCoeff u.val k else 0)
      (fun k ↦ by
        by_cases hk : k ∈ T
        · simp [hk, (hT_symm k).mpr hk, torusCosCoeff_neg]
        · have hnk : -k ∉ T := mt (hT_symm k).mp hk
          simp [hk, hnk])
      (fun k ↦ by
        by_cases hk : k ∈ T
        · simp [hk, (hT_symm k).mpr hk, torusSinCoeff_neg]
        · have hnk : -k ∉ T := mt (hT_symm k).mp hk
          simp [hk, hnk])
      (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [hk])
  have hw_eq : PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) w = PeriodicSobolev.freqTrunc S u := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [PeriodicSobolev.val_toLower, w,
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, PeriodicSobolev.torusCosCoeff_freqTrunc,
        T]
    · simp only [PeriodicSobolev.val_toLower, w,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, PeriodicSobolev.torusSinCoeff_freqTrunc,
        T]
  refine ⟨w, hw_eq, fun x ↦ ?_, ?_⟩
  · rw [← hw_eq]
    exact periodicDtN_periodicSobolevLift_eq_of_H2 w x
  · rw [← hw_eq]
    exact babenkoDeepWaterCLM_toL2_ae_eq_periodicDtN_of_H2 w

private lemma eq_of_torusLift1D_ae_eq
    {f g : Lp ℝ 2 (periodicBoxMeasure 1 (2 * Real.pi))}
    (h : ∀ᵐ x ∂volume, f (torusLift1D (2 * Real.pi) x) = g (torusLift1D (2 * Real.pi) x)) :
    f = g := by
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · have hF_int (u : Lp ℝ 2 (periodicBoxMeasure 1 (2 * Real.pi))) :
        Integrable (fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).re * u z)
          (periodicBoxMeasure 1 (2 * Real.pi)) := by
      refine Integrable.bdd_mul ((Lp.memLp u).integrable one_le_two)
        (Complex.continuous_re.comp (mFourier (-k)).continuous).aestronglyMeasurable
        (c := (1 : ℝ)) (Eventually.of_forall fun z ↦ ?_)
      obtain ⟨t, rfl⟩ := surjective_torusLift1D Real.two_pi_pos.ne' z
      obtain ⟨hre, _⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) (-k) t
      rw [Real.norm_eq_abs, hre]
      exact Real.abs_cos_le_one _
    have hcos_eq (u : Lp ℝ 2 (periodicBoxMeasure 1 (2 * Real.pi))) :
        (2 * Real.pi) * torusCosCoeff u k =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).re *
              u (torusLift1D (2 * Real.pi) t) := by
      have hlift := intervalIntegral_torusLift1D Real.two_pi_pos
        (fun z ↦ (mFourier (-k) z).re * u z) (hF_int u).aestronglyMeasurable 0
      rw [zero_add] at hlift
      rw [hlift, integral_periodicBoxMeasure_real Real.two_pi_pos.le, pow_one]
      simp only [torusCosCoeff_def, smul_eq_mul]
    have hIoc : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        (mFourier (-k) (torusLift1D (2 * Real.pi) x)).re * f (torusLift1D (2 * Real.pi) x) =
          (mFourier (-k) (torusLift1D (2 * Real.pi) x)).re *
            g (torusLift1D (2 * Real.pi) x) := by
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [hx]
    have hint_eq :
        ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).re *
              f (torusLift1D (2 * Real.pi) t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).re *
              g (torusLift1D (2 * Real.pi) t) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_congr_ae hIoc
    exact mul_left_cancel₀ Real.two_pi_pos.ne'
      ((hcos_eq f).trans (hint_eq.trans (hcos_eq g).symm))
  · have hF_int (u : Lp ℝ 2 (periodicBoxMeasure 1 (2 * Real.pi))) :
        Integrable (fun z : UnitAddTorus (Fin 1) ↦ (mFourier (-k) z).im * u z)
          (periodicBoxMeasure 1 (2 * Real.pi)) := by
      refine Integrable.bdd_mul ((Lp.memLp u).integrable one_le_two)
        (Complex.continuous_im.comp (mFourier (-k)).continuous).aestronglyMeasurable
        (c := (1 : ℝ)) (Eventually.of_forall fun z ↦ ?_)
      obtain ⟨t, rfl⟩ := surjective_torusLift1D Real.two_pi_pos.ne' z
      obtain ⟨_, him⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) (-k) t
      rw [Real.norm_eq_abs, him]
      exact Real.abs_sin_le_one _
    have hsin_eq (u : Lp ℝ 2 (periodicBoxMeasure 1 (2 * Real.pi))) :
        (2 * Real.pi) * torusSinCoeff u k =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).im *
              u (torusLift1D (2 * Real.pi) t) := by
      have hlift := intervalIntegral_torusLift1D Real.two_pi_pos
        (fun z ↦ (mFourier (-k) z).im * u z) (hF_int u).aestronglyMeasurable 0
      rw [zero_add] at hlift
      rw [hlift, integral_periodicBoxMeasure_real Real.two_pi_pos.le, pow_one]
      simp only [torusSinCoeff_def, smul_eq_mul]
    have hIoc : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        (mFourier (-k) (torusLift1D (2 * Real.pi) x)).im * f (torusLift1D (2 * Real.pi) x) =
          (mFourier (-k) (torusLift1D (2 * Real.pi) x)).im *
            g (torusLift1D (2 * Real.pi) x) := by
      filter_upwards [ae_restrict_of_ae h] with x hx
      rw [hx]
    have hint_eq :
        ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).im *
              f (torusLift1D (2 * Real.pi) t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (mFourier (-k) (torusLift1D (2 * Real.pi) t)).im *
              g (torusLift1D (2 * Real.pi) t) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_congr_ae hIoc
    exact mul_left_cancel₀ Real.two_pi_pos.ne'
      ((hsin_eq f).trans (hint_eq.trans (hsin_eq g).symm))

/-- Uniqueness of the continuous extension to `H^1_per([0, 2π])`: any bounded linear operator
`T : H^1_per([0, 2π]) →L[ℝ] H^0_per([0, 2π])` agreeing almost everywhere with `periodicDtN` on
`H^2_per([0, 2π])` equals `babenkoDeepWaterCLM 0` on all of `H^1_per([0, 2π])`. -/
theorem eq_babenkoDeepWaterCLM_zero_of_eq_periodicDtN_on_H2
    (T : PeriodicSobolev 1 (2 * Real.pi) 1 →L[ℝ] PeriodicSobolev 1 (2 * Real.pi) 0)
    (hT : ∀ u : PeriodicSobolev 1 (2 * Real.pi) 2, ∀ᵐ x ∂volume,
      (T (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)).toL2
          (torusLift1D (2 * Real.pi) x) =
        periodicDtN
          (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) u)) x) :
    T = babenkoDeepWaterCLM 0 := by
  have hH2 (w : PeriodicSobolev 1 (2 * Real.pi) 2) :
      T (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) w) =
        babenkoDeepWaterCLM 0 (PeriodicSobolev.toLower (by norm_num : 1 ≤ 2) w) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusLift1D_ae_eq ?_
    filter_upwards [hT w, babenkoDeepWaterCLM_toL2_ae_eq_periodicDtN_of_H2 w] with x hx1 hx2
    simp only [PeriodicSobolev.toL2_apply] at hx1 hx2
    exact hx1.trans hx2.symm
  ext1 u
  obtain ⟨ht1, ht2, hS⟩ := tendsto_freqTrunc_and_periodicDtN_eq u
  have htT : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦ T (PeriodicSobolev.freqTrunc S u))
      atTop (𝓝 (T u)) :=
    T.continuous.continuousAt.tendsto.comp ht1
  have hEq : (fun S : Finset (Fin 1 → ℤ) ↦ T (PeriodicSobolev.freqTrunc S u)) =
      fun S : Finset (Fin 1 → ℤ) ↦ babenkoDeepWaterCLM 0 (PeriodicSobolev.freqTrunc S u) := by
    funext S
    obtain ⟨w, hw, _⟩ := hS S
    rw [← hw]
    exact hH2 w
  rw [hEq] at htT
  exact tendsto_nhds_unique htT ht2

/-- Deep-water convergence to the pointwise operator `periodicDtN` on `H^2_per([0, 2π])`:
for every `u ∈ H^2_per([0, 2π])` and every `x : ℝ`, the continuous representative of
`K_h u = babenkoFiniteDepthCLM h hh 1 u` converges to
`periodicDtN (periodicSobolevLift (toLower _ u)) x` as `h → +∞`. -/
theorem tendsto_babenkoFiniteDepthCLM_to_periodicDtN
    (u : PeriodicSobolev 1 (2 * Real.pi) 2) (x : ℝ) :
    Tendsto (fun h : ℝ ↦
        if hh : 0 < h then periodicSobolevLift (babenkoFiniteDepthCLM h hh 1 u) x else 0)
      atTop
      (𝓝 (periodicDtN (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num) u)) x)) := by
  have heval_cont : Continuous fun v : PeriodicSobolev 1 (2 * Real.pi) 1 ↦
      periodicSobolevLift v x := by
    have hev : Continuous fun f : C(UnitAddTorus (Fin 1), ℝ) ↦
        f (torusLift1D (2 * Real.pi) x) :=
      Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦
        (ContinuousMap.norm_coe_le_norm (g - f) _).trans_lt
          (by simpa [dist_eq_norm] using hg)⟩
    have hfun : (fun v : PeriodicSobolev 1 (2 * Real.pi) 1 ↦ periodicSobolevLift v x) =
        fun v ↦ PeriodicSobolev.continuousRepOneCLM (2 * Real.pi) v
          (torusLift1D (2 * Real.pi) x) :=
      funext fun v ↦ periodicSobolevLift_def v x
    rw [hfun]
    exact hev.comp (PeriodicSobolev.continuousRepOneCLM (2 * Real.pi)).continuous
  have ht := heval_cont.continuousAt.tendsto.comp (tendsto_babenkoFiniteDepthCLM_atTop 1 u)
  rw [← periodicDtN_periodicSobolevLift_eq_of_H2 u x] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  dsimp only [Function.comp_def]
  simp [hh]

/-- Concrete non-vacuity witness for the Sobolev-to-pointwise bridge: on the first cosine mode
in `H^2_per([0, 2π])`, the pointwise operator `periodicDtN` agrees with `babenkoDeepWaterCLM 1`,
evaluates to a nonzero value at `0`, and arises as the deep-water limit of
`babenkoFiniteDepthCLM h hh 1`. -/
theorem exists_deepWaterBridge_witness :
    ∃ u : PeriodicSobolev 1 (2 * Real.pi) 2,
      periodicDtN (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num) u)) 0 =
        periodicSobolevLift (babenkoDeepWaterCLM 1 u) 0 ∧
      periodicDtN (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num) u)) 0 ≠ 0 ∧
      Tendsto (fun h : ℝ ↦
          if hh : 0 < h then periodicSobolevLift (babenkoFiniteDepthCLM h hh 1 u) 0 else 0)
        atTop
        (𝓝 (periodicDtN
          (periodicSobolevLift (PeriodicSobolev.toLower (by norm_num) u)) 0)) := by
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0
  let u : PeriodicSobolev 1 (2 * Real.pi) 2 :=
    PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0)
      (fun k ↦ by
        by_cases h1 : k = k1
        · subst h1; simp [c]
        · by_cases h2 : k = -k1
          · subst h2; simp [c]
          · simp [c, h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
              show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)])
      (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [c, hk.1, hk.2])
  refine ⟨u, periodicDtN_periodicSobolevLift_eq_of_H2 u 0, ?_,
    tendsto_babenkoFiniteDepthCLM_to_periodicDtN u 0⟩
  rw [periodicDtN_periodicSobolevLift_eq_of_H2, periodicSobolevLift_def,
    PeriodicSobolev.continuousRepOneCLM_apply_eq_tsum]
  have hk_ne : k1 ≠ -k1 := fun h ↦ by
    have := congrFun h 0
    simp only [k1, Pi.neg_apply] at this
    omega
  have hsum : ∑' k : Fin 1 → ℤ,
      (torusCosCoeff (babenkoDeepWaterCLM 1 u).val k *
          (mFourier k (torusLift1D (2 * Real.pi) 0)).re -
        torusSinCoeff (babenkoDeepWaterCLM 1 u).val k *
          (mFourier k (torusLift1D (2 * Real.pi) 0)).im) = 2 := by
    have hcoeff (k : Fin 1 → ℤ) :
        torusCosCoeff (babenkoDeepWaterCLM 1 u).val k *
            (mFourier k (torusLift1D (2 * Real.pi) 0)).re -
          torusSinCoeff (babenkoDeepWaterCLM 1 u).val k *
            (mFourier k (torusLift1D (2 * Real.pi) 0)).im =
          if k = k1 ∨ k = -k1 then (1 : ℝ) else 0 := by
      obtain ⟨hre, him⟩ := mFourier_torusLift1D_re_im (2 * Real.pi) k 0
      rw [mul_zero, zero_div, Real.cos_zero] at hre
      rw [mul_zero, zero_div, Real.sin_zero] at him
      rw [hre, him, torusCosCoeff_babenkoDeepWaterCLM, torusSinCoeff_babenkoDeepWaterCLM]
      simp only [u, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, mul_one, mul_zero, sub_zero, c]
      by_cases h1 : k = k1
      · subst h1; simp [k1]
      · by_cases h2 : k = -k1
        · subst h2; simp [k1]
        · simp [h1, h2]
    simp_rw [hcoeff]
    rw [tsum_eq_sum (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]]
    rw [Finset.sum_pair hk_ne]
    norm_num
  rw [hsum]
  norm_num

end Papers.arxiv_2410_20452
