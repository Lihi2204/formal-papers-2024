module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.SpectralTailExhaustion
public import Papers.arxiv_2402_05697.MainEquationTransfer

/-!
# Canonical Spectral Pairing for Simple-Zero Regular Operators

This module defines the canonical `SpectralPairing L Ltilde` between two regular discontinuous
Sturm–Liouville operators `L` and `Ltilde` sharing `(T, b, a₁, a₂, d₁)` and having simple spectra,
and constructs it via `exists_spectralPairing` using Rouché zero-count equality on the
low-lying prefix and aligned asymptotic tails `(rhoBranch1, rhoBranch2)`.

## Main declarations

* `SpectralPairing`: canonical pairing structure matching finite low-lying eigenvalues inside
  `ball 0 ((rSeq N₀) ^ 2)` and asymptotic tails `rhoBranch1`/`rhoBranch2`, with scaling weights
  `θ_k` and exhausting index sets `pairFinset N`.
* `exists_spectralPairing`: existence of `SpectralPairing L Ltilde`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 354–367.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Canonical pairing between all simple eigenvalues of `L` and `Ltilde` sharing
`(T, b, a₁, a₂, d₁)`. For `n < K_init`, the pairing matches the finite prefix inside
`ball 0 ((rSeq N₀) ^ 2)` of equal cardinality; for `n = K_init + 2 * m`, it pairs
`L.lambdaBranch1 (k₁ + m)` with `Ltilde.lambdaBranch1 (k₁ + m)`; for `n = K_init + 2 * m + 1`,
it pairs `L.lambdaBranch2 (k₂ + m)` with `Ltilde.lambdaBranch2 (k₂ + m)`. -/
structure SpectralPairing (L Ltilde : JumpSturmLiouville) where
  /-- Paired enumeration of eigenvalues `λ_n` of `L`. -/
  lam : ℕ → ℂ
  /-- Paired enumeration of eigenvalues `λ̃_n` of `Ltilde`. -/
  lamt : ℕ → ℂ
  /-- Chosen square roots `ρ_n` satisfying `ρ_n ^ 2 = λ_n`. -/
  rho : ℕ → ℂ
  /-- Chosen square roots `ρ̃_n` satisfying `ρ̃_n ^ 2 = λ̃_n`. -/
  rhot : ℕ → ℂ
  /-- Weyl residues `M_n = Res(M, λ_n)` of `L`. -/
  Mseq : ℕ → ℂ
  /-- Weyl residues `M̃_n = Res(M̃, λ̃_n)` of `Ltilde`. -/
  Mtseq : ℕ → ℂ
  /-- Positive scaling weights `θ_n > 0` keeping paired terms bounded on `[0, b]`. -/
  theta : ℕ → ℝ
  /-- Shared modulus `r₁ = |a₁| > 0` on `(0, b)`. -/
  r₁ : ℝ
  /-- Shared modulus `r₂ = |a₂| > 0` on `(b, T)`. -/
  r₂ : ℝ
  /-- Shared argument `φ₁ = arg(a₁) ∈ (φ₂, π)`. -/
  φ₁ : ℝ
  /-- Shared argument `φ₂ = arg(a₂) ∈ [0, φ₁)`. -/
  φ₂ : ℝ
  hr₁ : 0 < r₁
  hr₂ : 0 < r₂
  hφ₂ : 0 ≤ φ₂
  hφ₁₂ : φ₂ < φ₁
  hφ₁ : φ₁ < Real.pi
  ha₁_polar : L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))
  ha₂_polar : L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ))
  rho_sq : ∀ k : ℕ, rho k ^ 2 = lam k
  rhot_sq : ∀ k : ℕ, rhot k ^ 2 = lamt k
  lam_inj : Function.Injective lam
  lam_mem : ∀ k : ℕ, L.charDelta (lam k) = 0
  lam_unique : ∀ z : ℂ, L.charDelta z = 0 → ∃! k : ℕ, lam k = z
  lamt_inj : Function.Injective lamt
  lamt_mem : ∀ k : ℕ, Ltilde.charDelta (lamt k) = 0
  lamt_unique : ∀ z : ℂ, Ltilde.charDelta z = 0 → ∃! k : ℕ, lamt k = z
  Mseq_eq : ∀ k : ℕ, Mseq k = weylRes L (lam k)
  Mtseq_eq : ∀ k : ℕ, Mtseq k = weylRes Ltilde (lamt k)
  theta_pos : ∀ k : ℕ, 0 < theta k
  /-- Number of paired eigenvalues inside the initial finite disk `ball 0 ((rSeq N₀)^2)`. -/
  K_init : ℕ
  /-- Starting index `k₁` of the asymptotic branch `rhoBranch1` after the finite prefix. -/
  k₁ : ℕ
  /-- Starting index `k₂` of the asymptotic branch `rhoBranch2` after the finite prefix. -/
  k₂ : ℕ
  rho_prefix : ∀ n : ℕ, n < K_init → theta n = 1
  rho_branch1 : ∀ m : ℕ,
    rho (K_init + 2 * m) = L.rhoBranch1 (k₁ + m) ∧
    rhot (K_init + 2 * m) = Ltilde.rhoBranch1 (k₁ + m) ∧
    theta (K_init + 2 * m) = 1
  rho_branch2 : ∀ m : ℕ,
    rho (K_init + 2 * m + 1) = L.rhoBranch2 (k₂ + m) ∧
    rhot (K_init + 2 * m + 1) = Ltilde.rhoBranch2 (k₂ + m) ∧
    theta (K_init + 2 * m + 1) =
      Real.exp (-((k₂ + m : ℝ) * Real.pi * r₁ * L.l₁ / (r₂ * L.l₂)) *
        Real.cos (alphaAngle φ₁ φ₂))
  /-- Off-spectrum angular/radial safety margin `δ > 0`. -/
  delta : ℝ
  delta_pos : 0 < delta
  /-- Increasing sequence of off-spectrum `ρ`-contour radii `rSeq N → ∞`. -/
  rSeq : ℕ → ℝ
  rSeq_strictMono : StrictMono rSeq
  rSeq_tendsto : Tendsto rSeq atTop atTop
  rSeq_ge_one : ∀ N : ℕ, 1 ≤ rSeq N
  rSeq_offSpectrum : ∀ N : ℕ, ∀ ρ : ℂ,
    ‖ρ‖ = rSeq N → ρ ∈ offSpectrumGDelta L delta ∩ offSpectrumGDelta Ltilde delta
  /-- Threshold contour index `N₀` separating the finite prefix from asymptotic branches. -/
  N₀ : ℕ
  /-- Finite set of paired eigenvalue indices inside `ball 0 ((rSeq N)^2)`. -/
  pairFinset : ℕ → Finset ℕ
  pairFinset_image_lam : ∀ N ≥ N₀,
    (pairFinset N).image lam = charDeltaZeroFinset L ((rSeq N) ^ 2)
  pairFinset_image_lamt : ∀ N ≥ N₀,
    (pairFinset N).image lamt = charDeltaZeroFinset Ltilde ((rSeq N) ^ 2)
  eventually_mem_pairFinset : ∀ k : ℕ, ∀ᶠ N in atTop, k ∈ pairFinset N

private lemma branch_tail_injective {K_init k₁ k₂ K_cut1 K_cut2 : ℕ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    {S₀ : Finset ℂ} (enum : Fin K_init ≃ S₀) {rb1 rb2 : ℕ → ℂ}
    (hk1_cut : K_cut1 ≤ k₁) (hk2_cut : K_cut2 ≤ k₂)
    (hk1_r : ∀ k : ℕ, ‖rb1 k‖ < r₀ ↔ k < k₁)
    (hk2_r : ∀ k : ℕ, ‖rb2 k‖ < r₀ ↔ k < k₂)
    (hmono1 : ∀ ⦃a b : ℕ⦄, K_cut1 ≤ a → a < b → ‖rb1 a‖ < ‖rb1 b‖)
    (hmono2 : ∀ ⦃a b : ℕ⦄, K_cut2 ≤ a → a < b → ‖rb2 a‖ < ‖rb2 b‖)
    (hdisj : ∀ a b, k₁ ≤ a → k₂ ≤ b → rb1 a ^ 2 ≠ rb2 b ^ 2)
    (hball : ∀ n, (if hn : n < K_init then (enum ⟨n, hn⟩).1
      else if (n - K_init) % 2 = 0 then rb1 (k₁ + (n - K_init) / 2) ^ 2
      else rb2 (k₂ + (n - K_init) / 2) ^ 2) ∈ ball 0 (r₀ ^ 2) ↔ n < K_init) :
    Function.Injective (fun n : ℕ ↦ if hn : n < K_init then (enum ⟨n, hn⟩).1
      else if (n - K_init) % 2 = 0 then rb1 (k₁ + (n - K_init) / 2) ^ 2
      else rb2 (k₂ + (n - K_init) / 2) ^ 2) := by
  intro a b hab
  by_cases ha : a < K_init <;> by_cases hb' : b < K_init
  · have ha' : (enum ⟨a, ha⟩).1 = (enum ⟨b, hb'⟩).1 := by simpa [ha, hb'] using hab
    exact congrArg Fin.val (enum.injective (Subtype.ext ha'))
  · exfalso; dsimp only at hab; have hb0 := (hball a).mpr ha
    rw [hab, hball b] at hb0; exact hb' hb0
  · exfalso; dsimp only at hab; have hb0 := (hball b).mpr hb'
    rw [← hab, hball a] at hb0; exact ha hb0
  · dsimp only at hab
    simp only [ha, hb', ↓reduceDIte] at hab
    split_ifs at hab with hae hbe hbe2
    · rw [sq_eq_sq_iff_eq_or_eq_neg] at hab
      have hidx : (a - K_init) / 2 = (b - K_init) / 2 := by
        have hnorm : ‖rb1 (k₁ + (a - K_init) / 2)‖ = ‖rb1 (k₁ + (b - K_init) / 2)‖ := by
          rcases hab with heq | heq <;> simp [heq]
        rcases lt_trichotomy ((a - K_init) / 2) ((b - K_init) / 2) with hlt | hEq | hgt
        · exfalso; have :=
            hmono1 (by omega) (by omega : k₁ + (a - K_init) / 2 < k₁ + (b - K_init) / 2)
          linarith
        · exact hEq
        · exfalso; have :=
            hmono1 (by omega) (by omega : k₁ + (b - K_init) / 2 < k₁ + (a - K_init) / 2)
          linarith
      rcases hab with _ | heq
      · omega
      · exfalso
        rw [hidx] at heq
        have h0 : rb1 (k₁ + (b - K_init) / 2) = 0 := by linear_combination heq / 2
        have hge1 : r₀ ≤ ‖rb1 (k₁ + (b - K_init) / 2)‖ :=
          not_lt.mp (mt (hk1_r _).mp (by omega))
        rw [h0, norm_zero] at hge1; linarith
    · exact absurd hab (hdisj _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · exact absurd hab.symm (hdisj _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    · rw [sq_eq_sq_iff_eq_or_eq_neg] at hab
      have hidx : (a - K_init) / 2 = (b - K_init) / 2 := by
        have hnorm : ‖rb2 (k₂ + (a - K_init) / 2)‖ = ‖rb2 (k₂ + (b - K_init) / 2)‖ := by
          rcases hab with heq | heq <;> simp [heq]
        rcases lt_trichotomy ((a - K_init) / 2) ((b - K_init) / 2) with hlt | hEq | hgt
        · exfalso; have :=
            hmono2 (by omega) (by omega : k₂ + (a - K_init) / 2 < k₂ + (b - K_init) / 2)
          linarith
        · exact hEq
        · exfalso; have :=
            hmono2 (by omega) (by omega : k₂ + (b - K_init) / 2 < k₂ + (a - K_init) / 2)
          linarith
      rcases hab with _ | heq
      · omega
      · exfalso
        rw [hidx] at heq
        have h0 : rb2 (k₂ + (b - K_init) / 2) = 0 := by linear_combination heq / 2
        have hge1 : r₀ ≤ ‖rb2 (k₂ + (b - K_init) / 2)‖ :=
          not_lt.mp (mt (hk2_r _).mp (by omega))
        rw [h0, norm_zero] at hge1; linarith

private lemma branch_tail_surjective (L : JumpSturmLiouville) {K_init k₁ k₂ : ℕ}
    {r₀ R_tail : ℝ} (hr₀ : 1 ≤ r₀) (hRt : R_tail ≤ r₀)
    {S₀ : Finset ℂ} (hS₀ : S₀ = charDeltaZeroFinset L (r₀ ^ 2))
    (hsph0 : ∀ z ∈ sphere 0 (r₀ ^ 2), L.charDelta z ≠ 0)
    (enum : Fin K_init ≃ S₀) {K1_t K2_t : ℕ}
    (htail : ∀ z : ℂ, R_tail ≤ ‖z‖ → L.charDelta (z ^ 2) = 0 →
      (∃ m ≥ K1_t, L.rhoBranch1 m = z ∨ L.rhoBranch1 m = -z) ∨
      (∃ m ≥ K2_t, L.rhoBranch2 m = z ∨ L.rhoBranch2 m = -z))
    (hk1_r : ∀ k : ℕ, ‖L.rhoBranch1 k‖ < r₀ ↔ k < k₁)
    (hk2_r : ∀ k : ℕ, ‖L.rhoBranch2 k‖ < r₀ ↔ k < k₂) :
    ∀ z : ℂ, L.charDelta z = 0 →
      ∃ k : ℕ, (if hn : k < K_init then (enum ⟨k, hn⟩).1
        else if (k - K_init) % 2 = 0 then L.lambdaBranch1 (k₁ + (k - K_init) / 2)
        else L.lambdaBranch2 (k₂ + (k - K_init) / 2)) = z := by
  intro z hz0
  have hr₀_pos : 0 < r₀ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hr₀)
  by_cases hball : z ∈ ball 0 (r₀ ^ 2)
  · have hzS : z ∈ S₀ := by
      rw [hS₀, mem_charDeltaZeroFinset L hr₀_pos hsph0 z]
      exact ⟨hball, hz0⟩
    refine ⟨(enum.symm ⟨z, hzS⟩).1, ?_⟩
    have hlt := (enum.symm ⟨z, hzS⟩).2
    simp only [hlt, ↓reduceDIte]
    exact congrArg Subtype.val (enum.apply_symm_apply ⟨z, hzS⟩)
  · rw [mem_ball, dist_zero_right, not_lt] at hball
    set w : ℂ := sqrtUpperHalf z
    have hw_sq : w ^ 2 = z := sq_sqrtUpperHalf z
    have hw_ge : r₀ ≤ ‖w‖ := by
      have hsq : r₀ ^ 2 ≤ ‖w‖ ^ 2 := by rw [← norm_pow, hw_sq]; exact hball
      nlinarith [norm_nonneg w]
    rcases htail w (hRt.trans hw_ge) (by simpa [hw_sq] using hz0) with
        ⟨m, _, hmeq⟩ | ⟨m, _, hmeq⟩
    · have hm_ge : k₁ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hnorm : ‖L.rhoBranch1 m‖ < r₀ := (hk1_r m).mpr hlt
        have hwm : ‖w‖ = ‖L.rhoBranch1 m‖ := by rcases hmeq with h | h <;> simp [h]
        linarith
      refine ⟨K_init + 2 * (m - k₁), ?_⟩
      have hn_ge : ¬ (K_init + 2 * (m - k₁) < K_init) := by omega
      have hev : (K_init + 2 * (m - k₁) - K_init) % 2 = 0 := by omega
      have hdiv : (K_init + 2 * (m - k₁) - K_init) / 2 = m - k₁ := by omega
      simp only [hn_ge, hev, hdiv, Nat.add_sub_of_le hm_ge, L.lambdaBranch1_def,
        ↓reduceDIte, ↓reduceIte]
      rcases hmeq with h | h <;> simp [h, ← hw_sq]
    · have hm_ge : k₂ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hnorm : ‖L.rhoBranch2 m‖ < r₀ := (hk2_r m).mpr hlt
        have hwm : ‖w‖ = ‖L.rhoBranch2 m‖ := by rcases hmeq with h | h <;> simp [h]
        linarith
      refine ⟨K_init + 2 * (m - k₂) + 1, ?_⟩
      have hn_ge : ¬ (K_init + 2 * (m - k₂) + 1 < K_init) := by omega
      have hodd : (K_init + 2 * (m - k₂) + 1 - K_init) % 2 ≠ 0 := by omega
      have hdiv : (K_init + 2 * (m - k₂) + 1 - K_init) / 2 = m - k₂ := by omega
      simp only [hn_ge, hodd, hdiv, Nat.add_sub_of_le hm_ge, L.lambdaBranch2_def,
        ↓reduceDIte, ↓reduceIte]
      rcases hmeq with h | h <;> simp [h, ← hw_sq]

private lemma pairFinset_image_eq_charDeltaZeroFinset (L : JumpSturmLiouville)
    {K_init k₁ k₂ m₁ m₂ : ℕ} {r₀ rN : ℝ} (hr₀ : 1 ≤ r₀) (hrN : r₀ ≤ rN)
    (hsphN : ∀ z ∈ sphere 0 (rN ^ 2), L.charDelta z ≠ 0)
    (pf : Finset ℕ)
    (hpf_mem : ∀ n : ℕ, n ∈ pf ↔
      (n < K_init ∨ (∃ m, n = K_init + 2 * m ∧ k₁ + m < m₁) ∨
        (∃ m, n = K_init + 2 * m + 1 ∧ k₂ + m < m₂)))
    (lam : ℕ → ℂ)
    (hlam_mem : ∀ n, L.charDelta (lam n) = 0)
    (hlam_surj : ∀ z : ℂ, L.charDelta z = 0 → ∃ n : ℕ, lam n = z)
    (hlam_ball : ∀ n, lam n ∈ ball 0 (r₀ ^ 2) ↔ n < K_init)
    (hlam_b1 : ∀ n, ¬ n < K_init → (n - K_init) % 2 = 0 →
      lam n = L.rhoBranch1 (k₁ + (n - K_init) / 2) ^ 2)
    (hlam_b2 : ∀ n, ¬ n < K_init → (n - K_init) % 2 ≠ 0 →
      lam n = L.rhoBranch2 (k₂ + (n - K_init) / 2) ^ 2)
    (hm1 : ∀ k : ℕ, ‖L.rhoBranch1 k‖ < rN ↔ k < m₁)
    (hm2 : ∀ k : ℕ, ‖L.rhoBranch2 k‖ < rN ↔ k < m₂) :
    pf.image lam = charDeltaZeroFinset L (rN ^ 2) := by
  have hrN1 : 1 ≤ rN := hr₀.trans hrN
  have hrN_pos : 0 < rN ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hrN1)
  have hmonoN : r₀ ^ 2 ≤ rN ^ 2 := by nlinarith
  ext z
  rw [Finset.mem_image, mem_charDeltaZeroFinset L hrN_pos hsphN z]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨?_, hlam_mem n⟩
    rw [hpf_mem] at hn
    rcases hn with hlt | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
    · have h0 := (hlam_ball n).mpr hlt
      rw [mem_ball, dist_zero_right] at h0 ⊢
      exact lt_of_lt_of_le h0 hmonoN
    · have hnorm : ‖L.rhoBranch1 (k₁ + m)‖ < rN := (hm1 (k₁ + m)).mpr hm
      have hn_ge : ¬ (K_init + 2 * m < K_init) := by omega
      have hev : (K_init + 2 * m - K_init) % 2 = 0 := by omega
      have hdiv : (K_init + 2 * m - K_init) / 2 = m := by omega
      rw [hlam_b1 _ hn_ge hev, hdiv, mem_ball, dist_zero_right, norm_pow]
      nlinarith [norm_nonneg (L.rhoBranch1 (k₁ + m))]
    · have hnorm : ‖L.rhoBranch2 (k₂ + m)‖ < rN := (hm2 (k₂ + m)).mpr hm
      have hn_ge : ¬ (K_init + 2 * m + 1 < K_init) := by omega
      have hodd : (K_init + 2 * m + 1 - K_init) % 2 ≠ 0 := by omega
      have hdiv : (K_init + 2 * m + 1 - K_init) / 2 = m := by omega
      rw [hlam_b2 _ hn_ge hodd, hdiv, mem_ball, dist_zero_right, norm_pow]
      nlinarith [norm_nonneg (L.rhoBranch2 (k₂ + m))]
  · rintro ⟨hball, hz0⟩
    obtain ⟨n, rfl⟩ := hlam_surj z hz0
    refine ⟨n, (hpf_mem n).mpr ?_, rfl⟩
    by_cases hn : n < K_init
    · exact Or.inl hn
    · rw [mem_ball, dist_zero_right] at hball
      by_cases hev : (n - K_init) % 2 = 0
      · rw [hlam_b1 n hn hev, norm_pow] at hball
        have hnorm : ‖L.rhoBranch1 (k₁ + (n - K_init) / 2)‖ < rN := by
          nlinarith [norm_nonneg (L.rhoBranch1 (k₁ + (n - K_init) / 2))]
        exact Or.inr (Or.inl ⟨(n - K_init) / 2, by omega, (hm1 _).mp hnorm⟩)
      · rw [hlam_b2 n hn hev, norm_pow] at hball
        have hnorm : ‖L.rhoBranch2 (k₂ + (n - K_init) / 2)‖ < rN := by
          nlinarith [norm_nonneg (L.rhoBranch2 (k₂ + (n - K_init) / 2))]
        exact Or.inr (Or.inr ⟨(n - K_init) / 2, by omega, (hm2 _).mp hnorm⟩)

/-- Existence of a canonical `SpectralPairing L Ltilde` for any pair of regular simple-zero
operators `L, Ltilde` sharing `(T, b, a₁, a₂, d₁)`. -/
theorem exists_spectralPairing
    (L Ltilde : JumpSturmLiouville) [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0) :
    Nonempty (SpectralPairing L Ltilde) := by
  classical
  let F := canonicalBirkhoffSectorFSS L
  let Ft := canonicalBirkhoffSectorFSS Ltilde
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁_p, ha₂_p⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  obtain ⟨δ, hδ, r, hr_mono, hr_tend, hr_ge1, hr_off⟩ :=
    exists_joint_offSpectrum_circle_seq L Ltilde F Ft
  obtain ⟨R_rouche, _, hrouche⟩ :=
    card_charDeltaZeroFinset_eq_of_joint_offSpectrum L Ltilde hT hb ha₁ ha₂ hd₁
      hsimple hsimple_tilde hδ
  obtain ⟨R_t1, K1_t1, K2_t1, _, htail1⟩ := large_zero_in_tail_branches L F
  obtain ⟨R_t2, K1_t2, K2_t2, _, htail2⟩ := large_zero_in_tail_branches Ltilde Ft
  obtain ⟨K_m1, s1, hs1, hstep1⟩ := rhoBranch1_norm_strictMono_tail L F
  obtain ⟨K_mt1, st1, hst1, hstept1⟩ := rhoBranch1_norm_strictMono_tail Ltilde Ft
  obtain ⟨K_m2, s2, hs2, hstep2⟩ := rhoBranch2_norm_strictMono_tail L F
  obtain ⟨K_mt2, st2, hst2, hstept2⟩ := rhoBranch2_norm_strictMono_tail Ltilde Ft
  obtain ⟨kb1, M_im1, _, him_b1, _, _, _⟩ := branch1_tail_properties L F rfl
  obtain ⟨kbt1, M_imt1, _, him_bt1, _, _, _⟩ := branch1_tail_properties Ltilde Ft ha₁.symm
  obtain ⟨kb2, _, him_b2_tend, _⟩ := branch2_tail_properties_im L F rfl
  obtain ⟨kbt2, _, him_bt2_tend, _⟩ := branch2_tail_properties_im Ltilde Ft ha₁.symm
  obtain ⟨k_ρ1, C_ρ1, _, hrho1⟩ := rhoBranch1_asymptotics L F
  obtain ⟨k_ρt1, C_ρt1, _, hrhott1⟩ := rhoBranch1_asymptotics Ltilde Ft
  obtain ⟨k_ρ2, C_ρ2, _, hrho2⟩ := rhoBranch2_asymptotics L F
  obtain ⟨k_ρt2, C_ρt2, _, hrhott2⟩ := rhoBranch2_asymptotics Ltilde Ft
  set M_all : ℝ := max M_im1 M_imt1
  have him2_ev : ∀ᶠ k in atTop, M_all + 1 ≤ (L.rhoBranch2 k * L.a₁).im := by
    have h1 := (tendsto_atTop.mp him_b2_tend) (M_all + 1)
    rw [eventually_atTop] at h1 ⊢
    obtain ⟨N, hN⟩ := h1
    exact ⟨N + kb2, fun k hk ↦ by
      have := hN (k - kb2) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this⟩
  have himt2_ev : ∀ᶠ k in atTop, M_all + 1 ≤ (Ltilde.rhoBranch2 k * L.a₁).im := by
    have h1 := (tendsto_atTop.mp him_bt2_tend) (M_all + 1)
    rw [eventually_atTop] at h1 ⊢
    obtain ⟨N, hN⟩ := h1
    exact ⟨N + kbt2, fun k hk ↦ by
      have := hN (k - kbt2) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this⟩
  obtain ⟨K_im2, hK_im2⟩ := eventually_atTop.mp him2_ev
  obtain ⟨K_imt2, hK_imt2⟩ := eventually_atTop.mp himt2_ev
  set K_cut1 : ℕ :=
    max (max (max K_m1 K_mt1) (max k_ρ1 k_ρt1))
      (max (max kb1 kbt1) (max K1_t1 K1_t2 + Nat.ceil ((C_ρ1 + C_ρt1) / δ) + 1))
  set K_cut2 : ℕ :=
    max (max (max K_m2 K_mt2) (max k_ρ2 k_ρt2))
      (max (max kb2 kbt2) (max (max K2_t1 K2_t2) (max K_im2 K_imt2) +
        Nat.ceil ((C_ρ2 + C_ρt2) / δ) + 1))
  have hm1_props :=
    tail_norm_strictMono_and_tendsto (f := fun k ↦ ‖L.rhoBranch1 k‖) (K := K_cut1) hs1
      (fun k hk ↦ hstep1 k ((le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans hk))))
  have hmt1_props :=
    tail_norm_strictMono_and_tendsto (f := fun k ↦ ‖Ltilde.rhoBranch1 k‖) (K := K_cut1) hst1
      (fun k hk ↦ hstept1 k ((le_max_right _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans hk))))
  have hm2_props :=
    tail_norm_strictMono_and_tendsto (f := fun k ↦ ‖L.rhoBranch2 k‖) (K := K_cut2) hs2
      (fun k hk ↦ hstep2 k ((le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans hk))))
  have hmt2_props :=
    tail_norm_strictMono_and_tendsto (f := fun k ↦ ‖Ltilde.rhoBranch2 k‖) (K := K_cut2) hst2
      (fun k hk ↦ hstept2 k ((le_max_right _ _).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans hk))))
  set B_cut : ℝ :=
    ((Finset.range (K_cut1 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k ↦ ‖L.rhoBranch1 k‖ + ‖Ltilde.rhoBranch1 k‖)) +
    ((Finset.range (K_cut2 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k ↦ ‖L.rhoBranch2 k‖ + ‖Ltilde.rhoBranch2 k‖)) + 1
  set R_min : ℝ := max (max R_rouche (max R_t1 R_t2)) B_cut
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hr_tend R_min
  have hrN_ge : ∀ N ≥ N₀, R_min ≤ r N := fun N hN ↦ hN₀ N hN
  have hdiff_b1 : ∀ k ≥ K_cut1, ‖L.rhoBranch1 k - Ltilde.rhoBranch1 k‖ < δ := by
    intro k hk
    have hk1 : k_ρ1 ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    have hk2 : k_ρt1 ≤ k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    have hk_d : (C_ρ1 + C_ρt1) / δ < (k : ℝ) := by
      have hnat : Nat.ceil ((C_ρ1 + C_ρt1) / δ) + 1 ≤ k :=
        le_trans (by omega) ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
      have hcast : ((Nat.ceil ((C_ρ1 + C_ρt1) / δ) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil ((C_ρ1 + C_ρt1) / δ)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk_d
    have h1 := (hrho1 k hk1).2.2.2.1
    have h2 := (hrhott1 k hk2).2.2.2.1
    have heq_c := shared_asympRhoBranch1_eq hb ha₁ ha₂ hd₁ k
    calc
      ‖L.rhoBranch1 k - Ltilde.rhoBranch1 k‖
          = ‖(L.rhoBranch1 k - L.asympRhoBranch1 k) -
              (Ltilde.rhoBranch1 k - Ltilde.asympRhoBranch1 k)‖ := by rw [heq_c]; ring_nf
      _ ≤ ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ +
            ‖Ltilde.rhoBranch1 k - Ltilde.asympRhoBranch1 k‖ := norm_sub_le _ _
      _ ≤ C_ρ1 / (k : ℝ) + C_ρt1 / (k : ℝ) := add_le_add h1 h2
      _ = (C_ρ1 + C_ρt1) / (k : ℝ) := by ring
      _ < δ := (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hδ).mp hk_d |>.trans_eq (mul_comm _ _))
  have hdiff_b2 : ∀ k ≥ K_cut2, ‖L.rhoBranch2 k - Ltilde.rhoBranch2 k‖ < δ := by
    intro k hk
    have hk1 : k_ρ2 ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    have hk2 : k_ρt2 ≤ k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
    have hk_d : (C_ρ2 + C_ρt2) / δ < (k : ℝ) := by
      have hnat : Nat.ceil ((C_ρ2 + C_ρt2) / δ) + 1 ≤ k :=
        le_trans (by omega) ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
      have hcast : ((Nat.ceil ((C_ρ2 + C_ρt2) / δ) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil ((C_ρ2 + C_ρt2) / δ)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk_d
    have h1 := (hrho2 k hk1).2.2.2.1
    have h2 := (hrhott2 k hk2).2.2.2.1
    have heq_c := shared_asympRhoBranch2_eq hT hb ha₁ ha₂ hd₁ k
    calc
      ‖L.rhoBranch2 k - Ltilde.rhoBranch2 k‖
          = ‖(L.rhoBranch2 k - L.asympRhoBranch2 k) -
              (Ltilde.rhoBranch2 k - Ltilde.asympRhoBranch2 k)‖ := by rw [heq_c]; ring_nf
      _ ≤ ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ +
            ‖Ltilde.rhoBranch2 k - Ltilde.asympRhoBranch2 k‖ := norm_sub_le _ _
      _ ≤ C_ρ2 / (k : ℝ) + C_ρt2 / (k : ℝ) := add_le_add h1 h2
      _ = (C_ρ2 + C_ρt2) / (k : ℝ) := by ring
      _ < δ := (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hδ).mp hk_d |>.trans_eq (mul_comm _ _))
  have hb1_lt_cut : ∀ N ≥ N₀, ∀ k ≤ K_cut1, ‖L.rhoBranch1 k‖ < r N ∧
      ‖Ltilde.rhoBranch1 k‖ < r N := by
    intro N hN k hk
    have hle : ‖L.rhoBranch1 k‖ + ‖Ltilde.rhoBranch1 k‖ ≤ B_cut - 1 := by
      have hmem : k ∈ Finset.range (K_cut1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsup1 := Finset.le_sup' (fun m ↦ ‖L.rhoBranch1 m‖ + ‖Ltilde.rhoBranch1 m‖) hmem
      have hsup2_nn : 0 ≤
          (Finset.range (K_cut2 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun m ↦ ‖L.rhoBranch2 m‖ + ‖Ltilde.rhoBranch2 m‖) :=
        le_trans (by positivity) (Finset.le_sup' (fun m ↦ ‖L.rhoBranch2 m‖ + ‖Ltilde.rhoBranch2 m‖)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
      dsimp only [B_cut]; linarith
    have hrB : B_cut ≤ r N := (le_max_right _ _).trans (hrN_ge N hN)
    exact ⟨by linarith [norm_nonneg (Ltilde.rhoBranch1 k)],
      by linarith [norm_nonneg (L.rhoBranch1 k)]⟩
  have hb2_lt_cut : ∀ N ≥ N₀, ∀ k ≤ K_cut2, ‖L.rhoBranch2 k‖ < r N ∧
      ‖Ltilde.rhoBranch2 k‖ < r N := by
    intro N hN k hk
    have hle : ‖L.rhoBranch2 k‖ + ‖Ltilde.rhoBranch2 k‖ ≤ B_cut - 1 := by
      have hmem : k ∈ Finset.range (K_cut2 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsup2 := Finset.le_sup' (fun m ↦ ‖L.rhoBranch2 m‖ + ‖Ltilde.rhoBranch2 m‖) hmem
      have hsup1_nn : 0 ≤
          (Finset.range (K_cut1 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun m ↦ ‖L.rhoBranch1 m‖ + ‖Ltilde.rhoBranch1 m‖) :=
        le_trans (by positivity) (Finset.le_sup' (fun m ↦ ‖L.rhoBranch1 m‖ + ‖Ltilde.rhoBranch1 m‖)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
      dsimp only [B_cut]; linarith
    have hrB : B_cut ≤ r N := (le_max_right _ _).trans (hrN_ge N hN)
    exact ⟨by linarith [norm_nonneg (Ltilde.rhoBranch2 k)],
      by linarith [norm_nonneg (L.rhoBranch2 k)]⟩
  have hr_ge_rouche : ∀ N ≥ N₀, R_rouche ≤ r N := fun N hN ↦
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hrN_ge N hN)
  have hr_ge_t1 : ∀ N ≥ N₀, R_t1 ≤ r N := fun N hN ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (hrN_ge N hN))
  have hr_ge_t2 : ∀ N ≥ N₀, R_t2 ≤ r N := fun N hN ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (hrN_ge N hN))
  have hr_ge : ∀ N : ℕ, 1 ≤ r N := fun N ↦ hr_ge1.trans (hr_mono.monotone (Nat.zero_le N))
  have hjoint_N (N : ℕ) (hN : N ≥ N₀) := hrouche (r N) (hr_ge_rouche N hN) (hr_off N)
  have hthresh1 (N : ℕ) (hN : N ≥ N₀) :=
    rhoBranch_pair_threshold_exists L Ltilde hδ (hr_ge N) (hr_off N)
      K_cut1 k_ρ1 k_ρt1 hm1_props.2.1 hm1_props.2.2
      (fun k hk ↦ by have h := (hrho1 k hk).2.1; rwa [L.lambdaBranch1_def] at h)
      (fun k hk ↦ by have h := (hrhott1 k hk).2.1; rwa [Ltilde.lambdaBranch1_def] at h)
      ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
       (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      hdiff_b1 (hb1_lt_cut N hN)
  have hthresh2 (N : ℕ) (hN : N ≥ N₀) :=
    rhoBranch_pair_threshold_exists L Ltilde hδ (hr_ge N) (hr_off N)
      K_cut2 k_ρ2 k_ρt2 hm2_props.2.1 hm2_props.2.2
      (fun k hk ↦ by have h := (hrho2 k hk).2.1; rwa [L.lambdaBranch2_def] at h)
      (fun k hk ↦ by have h := (hrhott2 k hk).2.1; rwa [Ltilde.lambdaBranch2_def] at h)
      ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
       (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      hdiff_b2 (hb2_lt_cut N hN)
  obtain ⟨k₁, hk₁_spec⟩ := hthresh1 N₀ le_rfl
  obtain ⟨k₂, hk₂_spec⟩ := hthresh2 N₀ le_rfl
  set S₀ : Finset ℂ := charDeltaZeroFinset L ((r N₀) ^ 2)
  set St₀ : Finset ℂ := charDeltaZeroFinset Ltilde ((r N₀) ^ 2)
  have hcard_eq : S₀.card = St₀.card := (hjoint_N N₀ le_rfl).2
  obtain ⟨K_init, hK_init⟩ : ∃ K_init : ℕ, S₀.card = K_init := ⟨S₀.card, rfl⟩
  obtain ⟨enumL⟩ : Nonempty (Fin K_init ≃ S₀) :=
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hK_init])).symm⟩
  obtain ⟨enumLt⟩ : Nonempty (Fin K_init ≃ St₀) :=
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hcard_eq, hK_init])).symm⟩
  let lam : ℕ → ℂ := fun n ↦
    if hn : n < K_init then (enumL ⟨n, hn⟩).1
    else if (n - K_init) % 2 = 0 then L.rhoBranch1 (k₁ + (n - K_init) / 2) ^ 2
    else L.rhoBranch2 (k₂ + (n - K_init) / 2) ^ 2
  let lamt : ℕ → ℂ := fun n ↦
    if hn : n < K_init then (enumLt ⟨n, hn⟩).1
    else if (n - K_init) % 2 = 0 then Ltilde.rhoBranch1 (k₁ + (n - K_init) / 2) ^ 2
    else Ltilde.rhoBranch2 (k₂ + (n - K_init) / 2) ^ 2
  let rho : ℕ → ℂ := fun n ↦
    if hn : n < K_init then sqrtUpperHalf (lam n)
    else if (n - K_init) % 2 = 0 then L.rhoBranch1 (k₁ + (n - K_init) / 2)
    else L.rhoBranch2 (k₂ + (n - K_init) / 2)
  let rhot : ℕ → ℂ := fun n ↦
    if hn : n < K_init then sqrtUpperHalf (lamt n)
    else if (n - K_init) % 2 = 0 then Ltilde.rhoBranch1 (k₁ + (n - K_init) / 2)
    else Ltilde.rhoBranch2 (k₂ + (n - K_init) / 2)
  let theta : ℕ → ℝ := fun n ↦
    if n < K_init then 1
    else if (n - K_init) % 2 = 0 then 1
    else Real.exp (-(((k₂ + (n - K_init) / 2 : ℕ) : ℝ) * Real.pi * r₁ * L.l₁ / (r₂ * L.l₂)) *
      Real.cos (alphaAngle φ₁ φ₂))
  have hrho_sq : ∀ n, rho n ^ 2 = lam n := by
    intro n; dsimp only [rho, lam]; split_ifs <;> [exact sq_sqrtUpperHalf _; rfl; rfl]
  have hrhot_sq : ∀ n, rhot n ^ 2 = lamt n := by
    intro n; dsimp only [rhot, lamt]; split_ifs <;> [exact sq_sqrtUpperHalf _; rfl; rfl]
  have hsph0 := (hjoint_N N₀ le_rfl).1
  have hr0_pos : 0 < (r N₀) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hr_ge N₀))
  have hk₁_rho : k_ρ1 ≤ k₁ :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((Nat.le_succ _).trans hk₁_spec.1)
  have hk₁t_rho : k_ρt1 ≤ k₁ :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((Nat.le_succ _).trans hk₁_spec.1)
  have hk₂_rho : k_ρ2 ≤ k₂ :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((Nat.le_succ _).trans hk₂_spec.1)
  have hk₂t_rho : k_ρt2 ≤ k₂ :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((Nat.le_succ _).trans hk₂_spec.1)
  have hlam_mem : ∀ n, L.charDelta (lam n) = 0 := by
    intro n; dsimp only [lam]; split_ifs with hn hev
    · exact ((mem_charDeltaZeroFinset L hr0_pos (fun z hz ↦ (hsph0 z hz).1) _).mp
        (enumL ⟨n, hn⟩).2).2
    · have h := (hrho1 (k₁ + (n - K_init) / 2) (hk₁_rho.trans (Nat.le_add_right _ _))).2.1
      rwa [L.lambdaBranch1_def] at h
    · have h := (hrho2 (k₂ + (n - K_init) / 2) (hk₂_rho.trans (Nat.le_add_right _ _))).2.1
      rwa [L.lambdaBranch2_def] at h
  have hlamt_mem : ∀ n, Ltilde.charDelta (lamt n) = 0 := by
    intro n; dsimp only [lamt]; split_ifs with hn hev
    · exact ((mem_charDeltaZeroFinset Ltilde hr0_pos (fun z hz ↦ (hsph0 z hz).2) _).mp
        (enumLt ⟨n, hn⟩).2).2
    · have h := (hrhott1 (k₁ + (n - K_init) / 2) (hk₁t_rho.trans (Nat.le_add_right _ _))).2.1
      rwa [Ltilde.lambdaBranch1_def] at h
    · have h := (hrhott2 (k₂ + (n - K_init) / 2) (hk₂t_rho.trans (Nat.le_add_right _ _))).2.1
      rwa [Ltilde.lambdaBranch2_def] at h
  have hlam_ball : ∀ n, lam n ∈ ball 0 ((r N₀) ^ 2) ↔ n < K_init := by
    intro n; constructor
    · intro hball; by_contra hge; push Not at hge
      dsimp only [lam] at hball; split_ifs at hball with hlt
      · exact absurd hlt (not_lt_of_ge hge)
      · rw [mem_ball, dist_zero_right, norm_pow] at hball
        have h1 : ¬ (‖L.rhoBranch1 (k₁ + (n - K_init) / 2)‖ < r N₀) :=
          mt (hk₁_spec.2 _).1.mp (by omega)
        nlinarith [norm_nonneg (L.rhoBranch1 (k₁ + (n - K_init) / 2)), hr_ge N₀]
      · rw [mem_ball, dist_zero_right, norm_pow] at hball
        have h1 : ¬ (‖L.rhoBranch2 (k₂ + (n - K_init) / 2)‖ < r N₀) :=
          mt (hk₂_spec.2 _).1.mp (by omega)
        nlinarith [norm_nonneg (L.rhoBranch2 (k₂ + (n - K_init) / 2)), hr_ge N₀]
    · intro hn; dsimp only [lam]; simp only [hn, ↓reduceDIte]
      exact ((mem_charDeltaZeroFinset L hr0_pos (fun z hz ↦ (hsph0 z hz).1) _).mp
        (enumL ⟨n, hn⟩).2).1
  have hlamt_ball : ∀ n, lamt n ∈ ball 0 ((r N₀) ^ 2) ↔ n < K_init := by
    intro n; constructor
    · intro hball; by_contra hge; push Not at hge
      dsimp only [lamt] at hball; split_ifs at hball with hlt
      · exact absurd hlt (not_lt_of_ge hge)
      · rw [mem_ball, dist_zero_right, norm_pow] at hball
        have h1 : ¬ (‖Ltilde.rhoBranch1 (k₁ + (n - K_init) / 2)‖ < r N₀) :=
          mt (hk₁_spec.2 _).2.mp (by omega)
        nlinarith [norm_nonneg (Ltilde.rhoBranch1 (k₁ + (n - K_init) / 2)), hr_ge N₀]
      · rw [mem_ball, dist_zero_right, norm_pow] at hball
        have h1 : ¬ (‖Ltilde.rhoBranch2 (k₂ + (n - K_init) / 2)‖ < r N₀) :=
          mt (hk₂_spec.2 _).2.mp (by omega)
        nlinarith [norm_nonneg (Ltilde.rhoBranch2 (k₂ + (n - K_init) / 2)), hr_ge N₀]
    · intro hn; dsimp only [lamt]; simp only [hn, ↓reduceDIte]
      exact ((mem_charDeltaZeroFinset Ltilde hr0_pos (fun z hz ↦ (hsph0 z hz).2) _).mp
        (enumLt ⟨n, hn⟩).2).1
  have hb1_b2_disj_L : ∀ a b, k₁ ≤ a → k₂ ≤ b → L.rhoBranch1 a ^ 2 ≠ L.rhoBranch2 b ^ 2 := by
    intro a b _ hb_ge heq; rw [sq_eq_sq_iff_eq_or_eq_neg] at heq
    have h1 := him_b1 a; have h2 := hK_im2 b (by omega : K_im2 ≤ b)
    rcases heq with hpos | hneg
    · rw [hpos] at h1; have := (le_abs_self _).trans h1; linarith [le_max_left M_im1 M_imt1]
    · have : (-L.rhoBranch2 b * L.a₁).im = -(L.rhoBranch2 b * L.a₁).im := by simp
      rw [hneg, this, abs_neg] at h1; have := (le_abs_self _).trans h1
      linarith [le_max_left M_im1 M_imt1]
  have hb1_b2_disj_Lt : ∀ a b, k₁ ≤ a → k₂ ≤ b →
      Ltilde.rhoBranch1 a ^ 2 ≠ Ltilde.rhoBranch2 b ^ 2 := by
    intro a b _ hb_ge heq; rw [sq_eq_sq_iff_eq_or_eq_neg] at heq
    have h1 := him_bt1 a; have h2 := hK_imt2 b (by omega : K_imt2 ≤ b)
    rcases heq with hpos | hneg
    · rw [hpos] at h1; have := (le_abs_self _).trans h1; linarith [le_max_right M_im1 M_imt1]
    · have : (-Ltilde.rhoBranch2 b * L.a₁).im = -(Ltilde.rhoBranch2 b * L.a₁).im := by simp
      rw [hneg, this, abs_neg] at h1; have := (le_abs_self _).trans h1
      linarith [le_max_right M_im1 M_imt1]
  have hlam_inj : Function.Injective lam :=
    branch_tail_injective (hr_ge N₀) enumL (by have := hk₁_spec.1; omega)
      (by have := hk₂_spec.1; omega) (fun k ↦ (hk₁_spec.2 k).1) (fun k ↦ (hk₂_spec.2 k).1)
      hm1_props.2.1 hm2_props.2.1 hb1_b2_disj_L hlam_ball
  have hlamt_inj : Function.Injective lamt :=
    branch_tail_injective (hr_ge N₀) enumLt (by have := hk₁_spec.1; omega)
      (by have := hk₂_spec.1; omega) (fun k ↦ (hk₁_spec.2 k).2) (fun k ↦ (hk₂_spec.2 k).2)
      hmt1_props.2.1 hmt2_props.2.1 hb1_b2_disj_Lt hlamt_ball
  have hlam_surj : ∀ z : ℂ, L.charDelta z = 0 → ∃ k : ℕ, lam k = z := by
    intro z hz
    obtain ⟨k, hk⟩ := branch_tail_surjective L (hr_ge N₀) (hr_ge_t1 N₀ le_rfl) rfl
      (fun z hz ↦ (hsph0 z hz).1) enumL htail1 (fun k ↦ (hk₁_spec.2 k).1)
      (fun k ↦ (hk₂_spec.2 k).1) z hz
    refine ⟨k, ?_⟩
    simpa only [lam, L.lambdaBranch1_def, L.lambdaBranch2_def] using hk
  have hlamt_surj : ∀ z : ℂ, Ltilde.charDelta z = 0 → ∃ k : ℕ, lamt k = z := by
    intro z hz
    obtain ⟨k, hk⟩ := branch_tail_surjective Ltilde (hr_ge N₀) (hr_ge_t2 N₀ le_rfl) rfl
      (fun z hz ↦ (hsph0 z hz).2) enumLt htail2 (fun k ↦ (hk₁_spec.2 k).2)
      (fun k ↦ (hk₂_spec.2 k).2) z hz
    refine ⟨k, ?_⟩
    simpa only [lamt, Ltilde.lambdaBranch1_def, Ltilde.lambdaBranch2_def] using hk
  let pairFinset : ℕ → Finset ℕ := fun N ↦
    if hN : N₀ ≤ N then
      let m₁ := Classical.choose (hthresh1 N hN)
      let m₂ := Classical.choose (hthresh2 N hN)
      Finset.range K_init ∪
        ((Finset.range (m₁ - k₁)).image (fun m ↦ K_init + 2 * m)) ∪
        ((Finset.range (m₂ - k₂)).image (fun m ↦ K_init + 2 * m + 1))
    else ∅
  have hmem_pair : ∀ N (hN : N₀ ≤ N) (n : ℕ),
      n ∈ pairFinset N ↔
        (n < K_init ∨
          (∃ m, n = K_init + 2 * m ∧ k₁ + m < Classical.choose (hthresh1 N hN)) ∨
          (∃ m, n = K_init + 2 * m + 1 ∧ k₂ + m < Classical.choose (hthresh2 N hN))) := by
    intro N hN n; dsimp only [pairFinset]; simp only [hN, ↓reduceDIte]
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ((h | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨m, rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨m, rfl, by omega⟩)
    · rintro (h | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨m, by omega, rfl⟩)
      · exact Or.inr ⟨m, by omega, rfl⟩
  have hpf_lam : ∀ N ≥ N₀, (pairFinset N).image lam = charDeltaZeroFinset L ((r N) ^ 2) := by
    intro N hN
    exact pairFinset_image_eq_charDeltaZeroFinset L (hr_ge N₀) (hr_mono.monotone hN)
      (fun z hz ↦ ((hjoint_N N hN).1 z hz).1) (pairFinset N) (hmem_pair N hN) lam hlam_mem
      hlam_surj hlam_ball
      (fun n hn hev ↦ by dsimp only [lam]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte])
      (fun n hn hodd ↦ by dsimp only [lam]; simp only [hn, hodd, ↓reduceDIte, ↓reduceIte])
      (fun k ↦ (Classical.choose_spec (hthresh1 N hN)).2 k |>.1)
      (fun k ↦ (Classical.choose_spec (hthresh2 N hN)).2 k |>.1)
  have hpf_lamt : ∀ N ≥ N₀,
      (pairFinset N).image lamt = charDeltaZeroFinset Ltilde ((r N) ^ 2) := by
    intro N hN
    exact pairFinset_image_eq_charDeltaZeroFinset Ltilde (hr_ge N₀) (hr_mono.monotone hN)
      (fun z hz ↦ ((hjoint_N N hN).1 z hz).2) (pairFinset N) (hmem_pair N hN) lamt hlamt_mem
      hlamt_surj hlamt_ball
      (fun n hn hev ↦ by dsimp only [lamt]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte])
      (fun n hn hodd ↦ by dsimp only [lamt]; simp only [hn, hodd, ↓reduceDIte, ↓reduceIte])
      (fun k ↦ (Classical.choose_spec (hthresh1 N hN)).2 k |>.2)
      (fun k ↦ (Classical.choose_spec (hthresh2 N hN)).2 k |>.2)
  have hev_pf : ∀ k : ℕ, ∀ᶠ N in atTop, k ∈ pairFinset N := by
    intro k
    obtain ⟨N_r, hN_r⟩ := tendsto_atTop_atTop.mp hr_tend (‖rho k‖ + 1)
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N_r] with N hN hNr
    have hrk : ‖rho k‖ + 1 ≤ r N := hN_r N hNr
    rw [hmem_pair N hN]
    by_cases hk : k < K_init
    · exact Or.inl hk
    · have hspec1 := Classical.choose_spec (hthresh1 N hN)
      have hspec2 := Classical.choose_spec (hthresh2 N hN)
      by_cases hev : (k - K_init) % 2 = 0
      · have hnorm : ‖L.rhoBranch1 (k₁ + (k - K_init) / 2)‖ < r N := by
          have : rho k = L.rhoBranch1 (k₁ + (k - K_init) / 2) := by
            dsimp only [rho]; simp only [hk, hev, ↓reduceDIte, ↓reduceIte]
          rw [← this]; linarith
        exact Or.inr (Or.inl ⟨(k - K_init) / 2, by omega, (hspec1.2 _).1.mp hnorm⟩)
      · have hnorm : ‖L.rhoBranch2 (k₂ + (k - K_init) / 2)‖ < r N := by
          have : rho k = L.rhoBranch2 (k₂ + (k - K_init) / 2) := by
            dsimp only [rho]; simp only [hk, hev, ↓reduceDIte, ↓reduceIte]
          rw [← this]; linarith
        exact Or.inr (Or.inr ⟨(k - K_init) / 2, by omega, (hspec2.2 _).1.mp hnorm⟩)
  refine ⟨⟨lam, lamt, rho, rhot, fun k ↦ weylRes L (lam k), fun k ↦ weylRes Ltilde (lamt k),
    theta, r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁_p, ha₂_p, hrho_sq, hrhot_sq,
    hlam_inj, hlam_mem, fun z hz ↦ ?_, hlamt_inj, hlamt_mem, fun z hz ↦ ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, fun k ↦ ?_, K_init, k₁, k₂, fun n hn ↦ ?_, fun m ↦ ?_,
    fun m ↦ ?_, δ, hδ, r, hr_mono, hr_tend, hr_ge, hr_off, N₀, pairFinset, hpf_lam, hpf_lamt,
    hev_pf⟩⟩
  · obtain ⟨k, hk⟩ := hlam_surj z hz
    exact ⟨k, hk, fun k' hk' ↦ hlam_inj (hk'.trans hk.symm)⟩
  · obtain ⟨k, hk⟩ := hlamt_surj z hz
    exact ⟨k, hk, fun k' hk' ↦ hlamt_inj (hk'.trans hk.symm)⟩
  · dsimp only [theta]; split_ifs <;> positivity
  · dsimp only [theta]; simp only [hn, ↓reduceIte]
  · have hn_ge : ¬ (K_init + 2 * m < K_init) := by omega
    have hev : (K_init + 2 * m - K_init) % 2 = 0 := by omega
    have hdiv : (K_init + 2 * m - K_init) / 2 = m := by omega
    dsimp only [rho, rhot, theta]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hn_ge, ↓reduceDIte, ↓reduceIte, hev, hdiv]
    · simp only [hn_ge, ↓reduceDIte, ↓reduceIte, hev, hdiv]
    · simp only [hn_ge, ↓reduceIte, hev]
  · have hn_ge : ¬ (K_init + 2 * m + 1 < K_init) := by omega
    have hodd : (K_init + 2 * m + 1 - K_init) % 2 ≠ 0 := by omega
    have hdiv : (K_init + 2 * m + 1 - K_init) / 2 = m := by omega
    dsimp only [rho, rhot, theta]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hn_ge, ↓reduceDIte, ↓reduceIte, hodd, hdiv]
    · simp only [hn_ge, ↓reduceDIte, ↓reduceIte, hodd, hdiv]
    · simp only [hn_ge, ↓reduceIte, hodd, hdiv, Nat.cast_add]

end Papers.arxiv_2402_05697
