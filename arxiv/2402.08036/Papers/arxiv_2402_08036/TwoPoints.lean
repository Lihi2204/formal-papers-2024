module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.Segment

/-!
# Conditional Quantization on $[0, 1]$ with Two Interior Points $\{1/4, 1/2\}$

Formalization of Section 3 of Biteng–Caguiat–Dominguez–Roychowdhury for the
uniform distribution $P = \mathrm{uniformIcc}\ 0\ 1$ on $[0, 1]$ with conditional set
$\beta = \{1/4, 1/2\}$.

## Main declarations

- `Papers.arxiv_2402_08036.twoPtsBeta`, `Papers.arxiv_2402_08036.twoPtsCodebook`,
  `Papers.arxiv_2402_08036.twoPtsDistortion`, `Papers.arxiv_2402_08036.twoPtsDistortion_eq`:
  conditional set $\beta = \{1/4, 1/2\}$, three-segment codebook, and closed-form distortion
  $V_{k,\ell,m}(P)$ (`\eqref{eqMe2}`).
- `Papers.arxiv_2402_08036.prop3_1_twoPts_n2` through
  `Papers.arxiv_2402_08036.prop3_5_twoPts_n6`:
  unique conditional optimal sets and exact rational errors for $n = 2, 3, 4, 5, 6$
  (Propositions 3.1–3.5).
- `Papers.arxiv_2402_08036.lemma1_twoPts_mod0`,
  `Papers.arxiv_2402_08036.cor3_7_twoPts_counts_ge`,
  `Papers.arxiv_2402_08036.theo1_twoPts_optimal_counts`: unique optimal segment counts
  $(k, \ell, m)$ for all $n \ge 6$ across the four residue classes modulo $4$ (Lemma 3.6,
  Corollary 3.7, and Theorem 3.8).
- `Papers.arxiv_2402_08036.example3_11_twoPts_n59`: explicit optimal set and error for $n = 59$
  (Example 3.11).
- `Papers.arxiv_2402_08036.theo3_twoPts_hasCondQuantDim`,
  `Papers.arxiv_2402_08036.theo3_twoPts_condQuantDim_eq`: conditional quantization dimension
  $D(P) = 1$ (Theorem 3.12).
- `Papers.arxiv_2402_08036.theo4_twoPts_hasCondQuantCoeff`,
  `Papers.arxiv_2402_08036.theo4_twoPts_condQuantCoeff_eq`: $1$-dimensional conditional
  quantization coefficient $1/12$ (Theorem 3.13).

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 404–531).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_08036

section TwoPointsSetup

/-- Conditional set $\beta = \{1/4, 1/2\}$ for Section 3. -/
noncomputable def twoPtsBeta : Finset ℝ := {1 / 4, 1 / 2}

/-- Definitional unfolding of `twoPtsBeta`. -/
theorem twoPtsBeta_def : twoPtsBeta = ({1 / 4, 1 / 2} : Finset ℝ) := rfl

/-- Three-segment codebook on $[0, 1]$ with $\beta = \{1/4, 1/2\}$ and counts `(k, l, m)`. -/
noncomputable def twoPtsCodebook (k l m : ℕ) : Finset ℝ :=
  threeSegCodebook 0 (1 / 4) (1 / 2) 1 k l m

/-- Definitional unfolding of `twoPtsCodebook`. -/
theorem twoPtsCodebook_def (k l m : ℕ) :
    twoPtsCodebook k l m = threeSegCodebook 0 (1 / 4) (1 / 2) 1 k l m := rfl

/-- Distortion $V_{k,\ell,m}(P)$ for $P = \mathrm{uniformIcc}\ 0\ 1$ and $\beta = \{1/4, 1/2\}$. -/
noncomputable def twoPtsDistortion (k l m : ℕ) : ℝ :=
  threeSegDistortion 0 (1 / 4) (1 / 2) 1 k l m

/-- Definitional unfolding of `twoPtsDistortion`. -/
theorem twoPtsDistortion_def (k l m : ℕ) :
    twoPtsDistortion k l m = threeSegDistortion 0 (1 / 4) (1 / 2) 1 k l m := rfl

/-- Closed-form distortion formula (`\eqref{eqMe2}` / Lemma 3.6):
$V_{k,\ell,m}(P) = \frac{1}{768}\left(\frac{4}{(2k-1)^2} + \frac{1}{(\ell-1)^2} +
\frac{32}{(2m-1)^2}\right)$. -/
theorem twoPtsDistortion_eq (k l m : ℕ) :
    twoPtsDistortion k l m =
      (1 / 768) * (4 / (2 * (k : ℝ) - 1) ^ 2 + 1 / ((l : ℝ) - 1) ^ 2 +
        32 / (2 * (m : ℝ) - 1) ^ 2) := by
  rw [twoPtsDistortion_def, threeSegDistortion_def]
  ring

private lemma twoPts_geom :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  norm_num

/-- Specialization of Proposition 2.2 to $P = \mathrm{uniformIcc}\ 0\ 1$ and
$\beta = \{1/4, 1/2\}$. -/
theorem twoPts_optimalSet_eq {n : ℕ} (hn : 2 ≤ n) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ) :
    let k := (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
    let l := (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
    let m := (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card
    1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
      γ = twoPtsCodebook k l m ∧
      distortion (uniformIcc 0 1) γ = twoPtsDistortion k l m := by
  obtain ⟨h1, h2, h3⟩ := twoPts_geom
  have h := prop0_optimalSet_eq h1 h2 h3 hn (by simpa only [twoPtsBeta_def] using hopt)
  dsimp only at h ⊢
  rcases h with ⟨hk, hl, hm, hsum, _, _, _, hγ, hdist⟩
  exact ⟨hk, hl, hm, hsum, hγ, hdist⟩

/-- Specialization of `condQuantError_twoPts_eq_sInf` to $P = \mathrm{uniformIcc}\ 0\ 1$ and
$\beta = \{1/4, 1/2\}$. -/
theorem twoPts_condQuantError_eq_sInf {n : ℕ} (hn : 2 ≤ n) :
    (∃ γ, IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ) ∧
    condQuantError (uniformIcc 0 1) twoPtsBeta n =
      sInf { v : ℝ | ∃ (k l m : ℕ), 1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
        v = twoPtsDistortion k l m } := by
  obtain ⟨h1, h2, h3⟩ := twoPts_geom
  simpa only [twoPtsBeta_def, twoPtsDistortion_def] using condQuantError_twoPts_eq_sInf h1 h2 h3 hn

/-- If `(k₀, l₀, m₀)` is the unique minimizer of `twoPtsDistortion` among feasible triples for `n`,
then `condQuantError = twoPtsDistortion k₀ l₀ m₀` and `twoPtsCodebook k₀ l₀ m₀` is the unique
conditional optimal set of `n`-points. -/
theorem twoPts_unique_optimalSet_of_unique_min {n k0 l0 m0 : ℕ} (hn : 2 ≤ n)
    (hk0 : 1 ≤ k0) (hl0 : 2 ≤ l0) (hm0 : 1 ≤ m0) (hsum0 : k0 + l0 + m0 = n + 2)
    (hmin : ∀ k l m : ℕ, 1 ≤ k → 2 ≤ l → 1 ≤ m → k + l + m = n + 2 →
      (k, l, m) ≠ (k0, l0, m0) → twoPtsDistortion k0 l0 m0 < twoPtsDistortion k l m) :
    condQuantError (uniformIcc 0 1) twoPtsBeta n = twoPtsDistortion k0 l0 m0 ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n (twoPtsCodebook k0 l0 m0) ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ ↔ γ = twoPtsCodebook k0 l0 m0 := by
  obtain ⟨⟨γ_ex, hγ_ex⟩, hsInf⟩ := twoPts_condQuantError_eq_sInf hn
  let S := { v : ℝ | ∃ (k l m : ℕ), 1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
    v = twoPtsDistortion k l m }
  have hv0 : twoPtsDistortion k0 l0 m0 ∈ S := ⟨k0, l0, m0, hk0, hl0, hm0, hsum0, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨twoPtsDistortion k0 l0 m0, ?_⟩
    rintro _ ⟨k, l, m, hk, hl, hm, hsum, rfl⟩
    by_cases heq : (k, l, m) = (k0, l0, m0)
    · cases heq; exact le_rfl
    · exact (hmin k l m hk hl hm hsum heq).le
  have herr_eq : condQuantError (uniformIcc 0 1) twoPtsBeta n = twoPtsDistortion k0 l0 m0 := by
    rw [hsInf]
    refine le_antisymm (csInf_le hbdd hv0) (le_csInf ⟨_, hv0⟩ ?_)
    rintro _ ⟨k, l, m, hk, hl, hm, hsum, rfl⟩
    by_cases heq : (k, l, m) = (k0, l0, m0)
    · cases heq; exact le_rfl
    · exact (hmin k l m hk hl hm hsum heq).le
  have huniq_only : ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ → γ = twoPtsCodebook k0 l0 m0 := by
    intro γ hopt
    obtain ⟨hk, hl, hm, hsum, hγ_eq, hdist_eq⟩ := twoPts_optimalSet_eq hn hopt
    have hdist_val :
        twoPtsDistortion (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
          (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
          (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card = twoPtsDistortion k0 l0 m0 := by
      rw [← hdist_eq, hopt.2.2.1, herr_eq]
    by_contra hγ_ne
    have htriple_ne :
        ((γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card,
         (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card,
         (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card) ≠ (k0, l0, m0) := by
      intro h_eq
      cases h_eq
      exact hγ_ne hγ_eq
    have hlt := hmin _ _ _ hk hl hm hsum htriple_ne
    linarith
  have hopt0 : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n (twoPtsCodebook k0 l0 m0) := by
    rw [← huniq_only γ_ex hγ_ex]
    exact hγ_ex
  refine ⟨herr_eq, hopt0, fun γ ↦ ⟨huniq_only γ, ?_⟩⟩
  rintro rfl
  exact hopt0

end TwoPointsSetup

section SmallCases

private lemma univ_fin1 : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i; fin_cases i; simp

private lemma univ_fin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i; fin_cases i <;> simp

private lemma univ_fin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
  ext i; fin_cases i <;> simp

private lemma gridRightSet_0_quarter_1 : gridRightSet 0 (1 / 4) 1 = {1 / 4} := by
  rw [gridRightSet_def, univ_fin1, Finset.image_singleton, gridRight_def]
  norm_num

private lemma gridRightSet_0_quarter_2 : gridRightSet 0 (1 / 4) 2 = {1 / 12, 1 / 4} := by
  rw [gridRightSet_def, univ_fin2, Finset.image_insert, Finset.image_singleton]
  simp only [Fin.val_zero, Fin.val_one, gridRight_def]
  norm_num

private lemma gridBothSet_quarter_half_2 : gridBothSet (1 / 4) (1 / 2) 2 = {1 / 4, 1 / 2} := by
  rw [gridBothSet_def, univ_fin2, Finset.image_insert, Finset.image_singleton]
  simp only [Fin.val_zero, Fin.val_one, gridBoth_def]
  norm_num

private lemma gridBothSet_quarter_half_3 :
    gridBothSet (1 / 4) (1 / 2) 3 = {1 / 4, 3 / 8, 1 / 2} := by
  rw [gridBothSet_def, univ_fin3, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, gridBoth_def]
  norm_num

private lemma gridLeftSet_half_1_1 : gridLeftSet (1 / 2) 1 1 = {1 / 2} := by
  rw [gridLeftSet_def, univ_fin1, Finset.image_singleton, gridLeft_def]
  norm_num

private lemma gridLeftSet_half_1_2 : gridLeftSet (1 / 2) 1 2 = {1 / 2, 5 / 6} := by
  rw [gridLeftSet_def, univ_fin2, Finset.image_insert, Finset.image_singleton]
  simp only [Fin.val_zero, Fin.val_one, gridLeft_def]
  norm_num

private lemma gridLeftSet_half_1_3 : gridLeftSet (1 / 2) 1 3 = {1 / 2, 7 / 10, 9 / 10} := by
  rw [gridLeftSet_def, univ_fin3, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, gridLeft_def]
  norm_num

private lemma twoPtsCodebook_1_2_1 : twoPtsCodebook 1 2 1 = {1 / 4, 1 / 2} := by
  rw [twoPtsCodebook_def, threeSegCodebook_def, gridRightSet_0_quarter_1,
    gridBothSet_quarter_half_2, gridLeftSet_half_1_1]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma twoPtsCodebook_1_2_2 : twoPtsCodebook 1 2 2 = {1 / 4, 1 / 2, 5 / 6} := by
  rw [twoPtsCodebook_def, threeSegCodebook_def, gridRightSet_0_quarter_1,
    gridBothSet_quarter_half_2, gridLeftSet_half_1_2]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma twoPtsCodebook_2_2_2 :
    twoPtsCodebook 2 2 2 = {1 / 12, 1 / 4, 1 / 2, 5 / 6} := by
  rw [twoPtsCodebook_def, threeSegCodebook_def, gridRightSet_0_quarter_2,
    gridBothSet_quarter_half_2, gridLeftSet_half_1_2]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma twoPtsCodebook_2_2_3 :
    twoPtsCodebook 2 2 3 = {1 / 12, 1 / 4, 1 / 2, 7 / 10, 9 / 10} := by
  rw [twoPtsCodebook_def, threeSegCodebook_def, gridRightSet_0_quarter_2,
    gridBothSet_quarter_half_2, gridLeftSet_half_1_3]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma twoPtsCodebook_2_3_3 :
    twoPtsCodebook 2 3 3 = {1 / 12, 1 / 4, 3 / 8, 1 / 2, 7 / 10, 9 / 10} := by
  rw [twoPtsCodebook_def, threeSegCodebook_def, gridRightSet_0_quarter_2,
    gridBothSet_quarter_half_3, gridLeftSet_half_1_3]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Proposition 3.1: the optimal set of two-points is $\beta = \{1/4, 1/2\}$ with
$V_2 = 37 / 768 \approx 0.0481771$. -/
theorem prop3_1_twoPts_n2 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 2 = 37 / 768 ∧
    |condQuantError (uniformIcc 0 1) twoPtsBeta 2 - 0.0481771| < 10 ^ (-5 : ℝ) ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 2 {1 / 4, 1 / 2} ∧
    ∀ γ : Finset ℝ, IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 2 γ ↔ γ = {1 / 4, 1 / 2} := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 2) (k0 := 1) (l0 := 2) (m0 := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro k l m hk hl hm hsum hne
      exfalso; apply hne
      have : k = 1 ∧ l = 2 ∧ m = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; rfl)
  rw [twoPtsCodebook_1_2_1] at h
  have hval : twoPtsDistortion 1 2 1 = 37 / 768 := by rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  rw [h.1]
  norm_num

/-- Proposition 3.2: the conditional optimal set of three-points is $\alpha_3 = \{1/4, 1/2, 5/6\}$
with $V_3 = 77 / 6912 \approx 0.01114$. -/
theorem prop3_2_twoPts_n3 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 3 = 77 / 6912 ∧
    |condQuantError (uniformIcc 0 1) twoPtsBeta 3 - 0.01114| < 10 ^ (-5 : ℝ) ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 3 {1 / 4, 1 / 2, 5 / 6} ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 3 γ ↔ γ = {1 / 4, 1 / 2, 5 / 6} := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 3) (k0 := 1) (l0 := 2) (m0 := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro k l m hk hl hm hsum hne
      have hk_le : k ≤ 2 := by omega
      have hl_le : l ≤ 3 := by omega
      have hm_le : m ≤ 2 := by omega
      interval_cases k <;> interval_cases l <;> interval_cases m <;>
        simp_all [twoPtsDistortion_eq] <;> norm_num)
  rw [twoPtsCodebook_1_2_2] at h
  have hval : twoPtsDistortion 1 2 2 = 77 / 6912 := by rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  rw [h.1]
  norm_num

/-- Proposition 3.3: the conditional optimal set of four-points is
$\alpha_4 = \{1/12, 1/4, 1/2, 5/6\}$ with $V_4 = 5 / 768 \approx 0.00651042$. -/
theorem prop3_3_twoPts_n4 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 4 = 5 / 768 ∧
    |condQuantError (uniformIcc 0 1) twoPtsBeta 4 - 0.00651042| < 10 ^ (-5 : ℝ) ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 4 {1 / 12, 1 / 4, 1 / 2, 5 / 6} ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 4 γ ↔ γ = {1 / 12, 1 / 4, 1 / 2, 5 / 6} := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 4) (k0 := 2) (l0 := 2) (m0 := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro k l m hk hl hm hsum hne
      have hk_le : k ≤ 3 := by omega
      have hl_le : l ≤ 4 := by omega
      have hm_le : m ≤ 3 := by omega
      interval_cases k <;> interval_cases l <;> interval_cases m <;>
        simp_all [twoPtsDistortion_eq] <;> norm_num)
  rw [twoPtsCodebook_2_2_2] at h
  have hval : twoPtsDistortion 2 2 2 = 5 / 768 := by rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  rw [h.1]
  norm_num

/-- Proposition 3.4: the conditional optimal set of five-points is
$\alpha_5 = \{1/12, 1/4, 1/2, 7/10, 9/10\}$ with $V_5 = 613 / 172800 \approx 0.00354745$. -/
theorem prop3_4_twoPts_n5 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 5 = 613 / 172800 ∧
    |condQuantError (uniformIcc 0 1) twoPtsBeta 5 - 0.00354745| < 10 ^ (-5 : ℝ) ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 5 {1 / 12, 1 / 4, 1 / 2, 7 / 10, 9 / 10} ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 5 γ ↔
        γ = {1 / 12, 1 / 4, 1 / 2, 7 / 10, 9 / 10} := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 5) (k0 := 2) (l0 := 2) (m0 := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro k l m hk hl hm hsum hne
      have hk_le : k ≤ 4 := by omega
      have hl_le : l ≤ 5 := by omega
      have hm_le : m ≤ 4 := by omega
      interval_cases k <;> interval_cases l <;> interval_cases m <;>
        simp_all [twoPtsDistortion_eq] <;> norm_num)
  rw [twoPtsCodebook_2_2_3] at h
  have hval : twoPtsDistortion 2 2 3 = 613 / 172800 := by rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  rw [h.1]
  norm_num

/-- Proposition 3.5: the conditional optimal set of six-points is
$\alpha_6 = \{1/12, 1/4, 3/8, 1/2, 7/10, 9/10\}$ with $V_6 = 1777 / 691200 \approx 0.00257089$. -/
theorem prop3_5_twoPts_n6 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 6 = 1777 / 691200 ∧
    |condQuantError (uniformIcc 0 1) twoPtsBeta 6 - 0.00257089| < 10 ^ (-5 : ℝ) ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 6
      {1 / 12, 1 / 4, 3 / 8, 1 / 2, 7 / 10, 9 / 10} ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 6 γ ↔
        γ = {1 / 12, 1 / 4, 3 / 8, 1 / 2, 7 / 10, 9 / 10} := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 6) (k0 := 2) (l0 := 3) (m0 := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro k l m hk hl hm hsum hne
      have hk_le : k ≤ 5 := by omega
      have hl_le : l ≤ 6 := by omega
      have hm_le : m ≤ 5 := by omega
      interval_cases k <;> interval_cases l <;> interval_cases m <;>
        simp_all [twoPtsDistortion_eq] <;> norm_num)
  rw [twoPtsCodebook_2_3_3] at h
  have hval : twoPtsDistortion 2 3 3 = 1777 / 691200 := by rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  rw [h.1]
  norm_num

end SmallCases

section GeneralCounts

private noncomputable def invSqStepPlus (u : ℝ) : ℝ :=
  4 * (u + 1) / (u ^ 2 * (u + 2) ^ 2)

private noncomputable def invSqStepMinus (u : ℝ) : ℝ :=
  4 * (u - 1) / (u ^ 2 * (u - 2) ^ 2)

private lemma invSqStepPlus_lt_invSqStepMinus {u : ℝ} (hu : 3 ≤ u) :
    invSqStepPlus u < invSqStepMinus u := by
  rw [invSqStepPlus, invSqStepMinus, div_lt_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [sq_nonneg u, sq_nonneg (u - 3)]

private lemma invSq_sub_ge_step {u0 : ℝ} (hu0 : 3 ≤ u0) {d : ℤ} {lam : ℝ}
    (hplus : invSqStepPlus u0 < lam) (hminus : lam < invSqStepMinus u0)
    (hu_pos : 0 < u0 + 2 * (d : ℝ)) :
    -(lam * (d : ℝ)) ≤ 1 / (u0 + 2 * (d : ℝ)) ^ 2 - 1 / u0 ^ 2 ∧
      (d ≠ 0 → -(lam * (d : ℝ)) < 1 / (u0 + 2 * (d : ℝ)) ^ 2 - 1 / u0 ^ 2) := by
  rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = -(k : ℤ) := ⟨(-d).toNat, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hstep : -(invSqStepMinus u0 * ((-(k : ℕ) : ℤ) : ℝ)) ≤
        1 / (u0 + 2 * ((-(k : ℕ) : ℤ) : ℝ)) ^ 2 - 1 / u0 ^ 2 := by
      induction k, hk1 using Nat.le_induction with
      | base =>
        push_cast
        have heq : -(invSqStepMinus u0 * (-1)) =
            1 / (u0 + 2 * (-1)) ^ 2 - 1 / u0 ^ 2 := by
          rw [invSqStepMinus]
          have h1 : u0 ≠ 0 := by linarith
          have h2 : u0 - 2 ≠ 0 := by linarith
          calc -(4 * (u0 - 1) / (u0 ^ 2 * (u0 - 2) ^ 2) * (-1))
              = 4 * (u0 - 1) / (u0 ^ 2 * (u0 - 2) ^ 2) := by ring
            _ = 1 / (u0 - 2) ^ 2 - 1 / u0 ^ 2 := by field_simp [h1, h2]; ring
            _ = 1 / (u0 + 2 * (-1)) ^ 2 - 1 / u0 ^ 2 := by ring
        exact heq.le
      | succ m hm ih =>
        have hstep_m :
            invSqStepMinus u0 ≤
              1 / (u0 + 2 * ((-((m + 1 : ℕ) : ℤ) : ℝ))) ^ 2 -
                1 / (u0 + 2 * ((-((m : ℕ) : ℤ) : ℝ))) ^ 2 := by
          rw [invSqStepMinus]
          push_cast at hu_pos ⊢
          set v : ℝ := u0 - 2 * (m : ℝ) - 1
          set w : ℝ := u0 - 1
          have hv : 1 ≤ v := by dsimp [v]; linarith
          have hw : v ≤ w := by dsimp [v, w]; linarith
          have hv1 : v + 1 ≠ 0 := by linarith
          have hv2 : v - 1 ≠ 0 := by linarith
          have hw1 : w + 1 ≠ 0 := by linarith
          have hw2 : w - 1 ≠ 0 := by linarith
          have h1 :
              1 / (u0 + 2 * -((m : ℝ) + 1)) ^ 2 - 1 / (u0 + 2 * -(m : ℝ)) ^ 2 =
                4 * v / ((v + 1) ^ 2 * (v - 1) ^ 2) := by
            have hu_m1 : u0 + 2 * -((m : ℝ) + 1) = v - 1 := by dsimp [v]; ring
            have hu_m0 : u0 + 2 * -(m : ℝ) = v + 1 := by dsimp [v]; ring
            rw [hu_m1, hu_m0]
            field_simp [hv1, hv2]
            ring
          have h2 :
              4 * w / ((w + 1) ^ 2 * (w - 1) ^ 2) =
                4 * (u0 - 1) / (u0 ^ 2 * (u0 - 2) ^ 2) := by
            have hw_p : w + 1 = u0 := by dsimp [w]; ring
            have hw_m : w - 1 = u0 - 2 := by dsimp [w]; ring
            rw [hw_p, hw_m]
          rw [h1, ← h2, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpoly : w * ((v + 1) ^ 2 * (v - 1) ^ 2) ≤ v * ((w + 1) ^ 2 * (w - 1) ^ 2) := by
            have hdiff : v * ((w + 1) ^ 2 * (w - 1) ^ 2) - w * ((v + 1) ^ 2 * (v - 1) ^ 2) =
                (w - v) * (v * w * (w ^ 2 + v * w + v ^ 2 - 2) - 1) := by ring
            have hpos1 : 0 ≤ w - v := sub_nonneg.mpr hw
            have hw2' : 2 ≤ w := by dsimp [w]; linarith
            have hvw : 2 ≤ v * w := by nlinarith
            have hquad : 5 ≤ w ^ 2 + v * w + v ^ 2 - 2 := by
              nlinarith [sq_nonneg (v - 1), sq_nonneg (w - 2)]
            have hpos2 : 0 ≤ v * w * (w ^ 2 + v * w + v ^ 2 - 2) - 1 := by nlinarith
            nlinarith
          linarith
        have ih' := ih (by push_cast at hu_pos ⊢; linarith) (by omega)
        push_cast at ih' hstep_m ⊢
        linear_combination ih' + hstep_m
    have hstrict : -(lam * ((-(k : ℕ) : ℤ) : ℝ)) < -(invSqStepMinus u0 * ((-(k : ℕ) : ℤ) : ℝ)) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast
      nlinarith
    push_cast at hstep hstrict ⊢
    exact ⟨hstrict.le.trans hstep, fun _ ↦ hstrict.trans_le hstep⟩
  · simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd_pos.le
    have hk1 : 1 ≤ k := by omega
    have hstep : -(invSqStepPlus u0 * (k : ℕ)) ≤ 1 / (u0 + 2 * ((k : ℕ) : ℝ)) ^ 2 - 1 / u0 ^ 2 := by
      induction k, hk1 using Nat.le_induction with
      | base =>
        rw [invSqStepPlus]
        simp only [Nat.cast_one, mul_one]
        field_simp [show u0 ≠ 0 by linarith, show u0 + 2 ≠ 0 by linarith]
        linarith
      | succ m hm ih =>
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hstep_m :
            -(invSqStepPlus u0) ≤
              1 / (u0 + 2 * (((m + 1 : ℕ) : ℝ))) ^ 2 - 1 / (u0 + 2 * (m : ℝ)) ^ 2 := by
          rw [invSqStepPlus]
          push_cast
          have h1 :
              1 / (u0 + 2 * (m : ℝ)) ^ 2 - 1 / (u0 + 2 * ((m : ℝ) + 1)) ^ 2 =
                4 * (u0 + 2 * (m : ℝ) + 1) /
                  ((u0 + 2 * (m : ℝ)) ^ 2 * (u0 + 2 * ((m : ℝ) + 1)) ^ 2) := by
            field_simp [show u0 + 2 * (m : ℝ) ≠ 0 by linarith,
              show u0 + 2 * ((m : ℝ) + 1) ≠ 0 by linarith]
            ring
          have h2 :
              4 * (u0 + 2 * (m : ℝ) + 1) /
                ((u0 + 2 * (m : ℝ)) ^ 2 * (u0 + 2 * ((m : ℝ) + 1)) ^ 2) ≤
                4 * (u0 + 1) / (u0 ^ 2 * (u0 + 2) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hp1 : u0 * (u0 + 2) ≤ (u0 + 2 * (m : ℝ)) * (u0 + 2 * ((m : ℝ) + 1)) := by
              nlinarith
            have hp2 :
                (u0 + 2 * (m : ℝ) + 1) * (u0 * (u0 + 2)) ≤
                  (u0 + 1) * ((u0 + 2 * (m : ℝ)) * (u0 + 2 * ((m : ℝ) + 1))) := by
              nlinarith [sq_nonneg u0, sq_nonneg (m : ℝ)]
            have hp3 := mul_le_mul hp2 hp1 (by positivity) (by positivity)
            linarith
          linarith
        have ih' := ih (by push_cast; linarith) (by positivity)
        push_cast at ih' hstep_m ⊢
        linear_combination ih' + hstep_m
    have hd_cast : (((k : ℕ) : ℝ)) = ((k : ℤ) : ℝ) := by simp
    rw [hd_cast] at hstep
    have hstrict : -(lam * ((k : ℤ) : ℝ)) < -(invSqStepPlus u0 * ((k : ℤ) : ℝ)) := by
      have : (1 : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast hk1
      nlinarith
    exact ⟨hstrict.le.trans hstep, fun _ ↦ hstrict.trans_le hstep⟩

private lemma discrete_opt_criterion {k0 l0 m0 : ℕ}
    (hk0 : 2 ≤ k0) (hl0 : 3 ≤ l0) (hm0 : 2 ≤ m0)
    (h1 : invSqStepPlus (2 * (k0 : ℝ) - 1) < invSqStepMinus (2 * (l0 : ℝ) - 2))
    (h2 : invSqStepPlus (2 * (k0 : ℝ) - 1) < 8 * invSqStepMinus (2 * (m0 : ℝ) - 1))
    (h3 : invSqStepPlus (2 * (l0 : ℝ) - 2) < invSqStepMinus (2 * (k0 : ℝ) - 1))
    (h4 : invSqStepPlus (2 * (l0 : ℝ) - 2) < 8 * invSqStepMinus (2 * (m0 : ℝ) - 1))
    (h5 : 8 * invSqStepPlus (2 * (m0 : ℝ) - 1) < invSqStepMinus (2 * (k0 : ℝ) - 1))
    (h6 : 8 * invSqStepPlus (2 * (m0 : ℝ) - 1) < invSqStepMinus (2 * (l0 : ℝ) - 2))
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hsum : k + l + m = k0 + l0 + m0) (hne : (k, l, m) ≠ (k0, l0, m0)) :
    twoPtsDistortion k0 l0 m0 < twoPtsDistortion k l m := by
  set a0 : ℝ := 2 * (k0 : ℝ) - 1
  set b0 : ℝ := 2 * (l0 : ℝ) - 2
  set c0 : ℝ := 2 * (m0 : ℝ) - 1
  have ha0 : 3 ≤ a0 := by
    have : (2 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0
    dsimp [a0]; linarith
  have hb0 : 3 ≤ b0 := by
    have : (3 : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hl0
    dsimp [b0]; linarith
  have hc0 : 3 ≤ c0 := by
    have : (2 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0
    dsimp [c0]; linarith
  have ha_diag := invSqStepPlus_lt_invSqStepMinus ha0
  have hb_diag := invSqStepPlus_lt_invSqStepMinus hb0
  have hc_diag := invSqStepPlus_lt_invSqStepMinus hc0
  set pmax := max (max (invSqStepPlus a0) (invSqStepPlus b0)) (8 * invSqStepPlus c0)
  set mmin := min (min (invSqStepMinus a0) (invSqStepMinus b0)) (8 * invSqStepMinus c0)
  have hpm : pmax < mmin := by
    simp only [pmax, mmin, max_lt_iff, lt_min_iff]
    refine ⟨⟨⟨⟨ha_diag, h3⟩, h5⟩, ⟨⟨h1, hb_diag⟩, h6⟩⟩, ⟨⟨h2, h4⟩, ?_⟩⟩
    linarith
  set lam := (pmax + mmin) / 2
  have hlam_gt : pmax < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < mmin := by dsimp [lam]; linarith
  have hp1 : invSqStepPlus a0 < lam :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlam_gt
  have hp2 : invSqStepPlus b0 < lam :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlam_gt
  have hp3 : 8 * invSqStepPlus c0 < lam :=
    lt_of_le_of_lt (le_max_right _ _) hlam_gt
  have hm1 : lam < invSqStepMinus a0 :=
    lt_of_lt_of_le hlam_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : lam < invSqStepMinus b0 :=
    lt_of_lt_of_le hlam_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : lam < 8 * invSqStepMinus c0 :=
    lt_of_lt_of_le hlam_lt (min_le_right _ _)
  let d1 : ℤ := (k : ℤ) - (k0 : ℤ)
  let d2 : ℤ := (l : ℤ) - (l0 : ℤ)
  let d3 : ℤ := (m : ℤ) - (m0 : ℤ)
  have hd_sum : (d1 : ℝ) + (d2 : ℝ) + (d3 : ℝ) = 0 := by
    have : d1 + d2 + d3 = 0 := by dsimp [d1, d2, d3]; omega
    exact_mod_cast this
  have ha_eq : a0 + 2 * (d1 : ℝ) = 2 * (k : ℝ) - 1 := by
    dsimp [a0, d1]; push_cast; ring
  have hb_eq : b0 + 2 * (d2 : ℝ) = 2 * (l : ℝ) - 2 := by
    dsimp [b0, d2]; push_cast; ring
  have hc_eq : c0 + 2 * (d3 : ℝ) = 2 * (m : ℝ) - 1 := by
    dsimp [c0, d3]; push_cast; ring
  have ha_pos : 0 < a0 + 2 * (d1 : ℝ) := by
    rw [ha_eq]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hb_pos : 0 < b0 + 2 * (d2 : ℝ) := by
    rw [hb_eq]
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hc_pos : 0 < c0 + 2 * (d3 : ℝ) := by
    rw [hc_eq]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨hs1_le, hs1_lt⟩ := invSq_sub_ge_step ha0 hp1 hm1 ha_pos
  obtain ⟨hs2_le, hs2_lt⟩ := invSq_sub_ge_step hb0 hp2 hm2 hb_pos
  obtain ⟨hs3_le, hs3_lt⟩ :=
    invSq_sub_ge_step hc0 (lam := lam / 8) (by linarith) (by linarith) hc_pos
  have hd_ne : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have : k = k0 ∧ l = l0 ∧ m = m0 := by dsimp [d1, d2, d3] at hall; omega
    rcases this with ⟨rfl, rfl, rfl⟩; rfl
  have hsum_pos :
      0 < (1 / (a0 + 2 * (d1 : ℝ)) ^ 2 - 1 / a0 ^ 2) +
          (1 / (b0 + 2 * (d2 : ℝ)) ^ 2 - 1 / b0 ^ 2) +
          8 * (1 / (c0 + 2 * (d3 : ℝ)) ^ 2 - 1 / c0 ^ 2) := by
    have hlin : -(lam * (d1 : ℝ)) + -(lam * (d2 : ℝ)) + 8 * -((lam / 8) * (d3 : ℝ)) = 0 := by
      calc -(lam * (d1 : ℝ)) + -(lam * (d2 : ℝ)) + 8 * -((lam / 8) * (d3 : ℝ))
          = -lam * ((d1 : ℝ) + (d2 : ℝ) + (d3 : ℝ)) := by ring
        _ = 0 := by rw [hd_sum, mul_zero]
    rcases hd_ne with hd1 | hd2 | hd3
    · have := hs1_lt hd1; linarith
    · have := hs2_lt hd2; linarith
    · have := hs3_lt hd3; linarith
  rw [twoPtsDistortion_eq, twoPtsDistortion_eq]
  have hrew0 :
      4 / (2 * (k0 : ℝ) - 1) ^ 2 + 1 / ((l0 : ℝ) - 1) ^ 2 + 32 / (2 * (m0 : ℝ) - 1) ^ 2 =
        4 * (1 / a0 ^ 2 + 1 / b0 ^ 2 + 8 * (1 / c0 ^ 2)) := by
    dsimp [a0, b0, c0]
    field_simp; ring
  have hrew :
      4 / (2 * (k : ℝ) - 1) ^ 2 + 1 / ((l : ℝ) - 1) ^ 2 + 32 / (2 * (m : ℝ) - 1) ^ 2 =
        4 * (1 / (a0 + 2 * (d1 : ℝ)) ^ 2 + 1 / (b0 + 2 * (d2 : ℝ)) ^ 2 +
          8 * (1 / (c0 + 2 * (d3 : ℝ)) ^ 2)) := by
    rw [ha_eq, hc_eq]
    have hb2 : ((l : ℝ) - 1) ^ 2 = (b0 + 2 * (d2 : ℝ)) ^ 2 / 4 := by rw [hb_eq]; ring
    rw [hb2]
    field_simp; ring
  rw [hrew0, hrew]
  linarith

private lemma twoPtsDistortion_min_mod0 {x : ℕ} (hx : 1 ≤ x)
    (k l m : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hsum : k + l + m = (4 * x + 2) + 2) (hne : (k, l, m) ≠ (x + 1, x + 2, 2 * x + 1)) :
    twoPtsDistortion (x + 1) (x + 2) (2 * x + 1) < twoPtsDistortion k l m := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  refine discrete_opt_criterion (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    hk hl hm (by omega) hne
  all_goals
    simp only [invSqStepPlus, invSqStepMinus, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [sq_nonneg (x : ℝ), sq_nonneg ((x : ℝ) ^ 2)]

private lemma twoPtsDistortion_min_mod1 {x : ℕ} (hx : 1 ≤ x)
    (k l m : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hsum : k + l + m = (4 * x + 3) + 2) (hne : (k, l, m) ≠ (x + 1, x + 2, 2 * x + 2)) :
    twoPtsDistortion (x + 1) (x + 2) (2 * x + 2) < twoPtsDistortion k l m := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  refine discrete_opt_criterion (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    hk hl hm (by omega) hne
  all_goals
    simp only [invSqStepPlus, invSqStepMinus, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [sq_nonneg (x : ℝ), sq_nonneg ((x : ℝ) ^ 2)]

private lemma twoPtsDistortion_min_mod2 {x : ℕ} (hx : 1 ≤ x)
    (k l m : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hsum : k + l + m = (4 * x + 4) + 2) (hne : (k, l, m) ≠ (x + 2, x + 2, 2 * x + 2)) :
    twoPtsDistortion (x + 2) (x + 2) (2 * x + 2) < twoPtsDistortion k l m := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  refine discrete_opt_criterion (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    hk hl hm (by omega) hne
  all_goals
    simp only [invSqStepPlus, invSqStepMinus, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [sq_nonneg (x : ℝ), sq_nonneg ((x : ℝ) ^ 2)]

private lemma twoPtsDistortion_min_mod3 {x : ℕ} (hx : 1 ≤ x)
    (k l m : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (hsum : k + l + m = (4 * x + 5) + 2) (hne : (k, l, m) ≠ (x + 2, x + 2, 2 * x + 3)) :
    twoPtsDistortion (x + 2) (x + 2) (2 * x + 3) < twoPtsDistortion k l m := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  refine discrete_opt_criterion (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    hk hl hm (by omega) hne
  all_goals
    simp only [invSqStepPlus, invSqStepMinus, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [sq_nonneg (x : ℝ), sq_nonneg ((x : ℝ) ^ 2)]

private lemma twoPts_optimal_triple_eq {n k0 l0 m0 : ℕ} (hn : 2 ≤ n)
    (hk0 : 1 ≤ k0) (hl0 : 2 ≤ l0) (hm0 : 1 ≤ m0) (hsum0 : k0 + l0 + m0 = n + 2)
    (hmin : ∀ k l m : ℕ, 1 ≤ k → 2 ≤ l → 1 ≤ m → k + l + m = n + 2 →
      (k, l, m) ≠ (k0, l0, m0) → twoPtsDistortion k0 l0 m0 < twoPtsDistortion k l m)
    {γ : Finset ℝ} (hopt : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ) :
    (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card = k0 ∧
    (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card = l0 ∧
    (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card = m0 ∧
    γ = twoPtsCodebook k0 l0 m0 ∧
    condQuantError (uniformIcc 0 1) twoPtsBeta n = twoPtsDistortion k0 l0 m0 := by
  obtain ⟨herr_eq, _, _⟩ :=
    twoPts_unique_optimalSet_of_unique_min hn hk0 hl0 hm0 hsum0 hmin
  obtain ⟨hk, hl, hm, hsum, hγ_eq, hdist_eq⟩ := twoPts_optimalSet_eq (n := n) hn hopt
  have hdist_val : distortion (uniformIcc 0 1) γ = twoPtsDistortion k0 l0 m0 := by
    rw [hopt.2.2.1, herr_eq]
  rw [hdist_eq] at hdist_val
  have htriple :
      ((γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card,
       (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card,
       (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card) = (k0, l0, m0) := by
    by_contra hne
    have hlt := hmin _ _ _ hk hl hm hsum hne
    linarith
  cases htriple
  exact ⟨rfl, rfl, rfl, hγ_eq, herr_eq⟩

/-- Lemma 3.6: for $n = 4x + 2$ ($x \ge 1$), any conditional optimal set $\gamma$
of $n$-points has segment counts $(k, \ell, m) = (x + 1, x + 2, 2x + 1)$, so
$(k - 1) : (\ell - 2) : (m - 1) = 1 : 1 : 2$. -/
theorem lemma1_twoPts_mod0 {x : ℕ} (hx : 1 ≤ x) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta (4 * x + 2) γ) :
    let k := (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
    let l := (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
    let m := (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card
    k = x + 1 ∧ l = x + 2 ∧ m = 2 * x + 1 ∧
      l - 2 = k - 1 ∧ m - 1 = 2 * (k - 1) := by
  obtain ⟨hk, hl, hm, _, _⟩ := twoPts_optimal_triple_eq
    (n := 4 * x + 2) (k0 := x + 1) (l0 := x + 2) (m0 := 2 * x + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (twoPtsDistortion_min_mod0 hx) hopt
  dsimp only
  omega

/-- Corollary 3.7: for all $n \ge 6$ and any conditional optimal set $\gamma$ of $n$-points,
the segment counts satisfy $k \ge 1$, $\ell \ge 2$, and $m \ge 1$ (indeed $k \ge 2$, $\ell \ge 3$,
$m \ge 3$). -/
theorem cor3_7_twoPts_counts_ge {n : ℕ} (hn : 6 ≤ n) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ) :
    let k := (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
    let l := (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
    let m := (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card
    1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m := by
  obtain ⟨hk, hl, hm, _, _, _⟩ := twoPts_optimalSet_eq (by omega) hopt
  exact ⟨hk, hl, hm⟩

/-- Theorem 3.8: for all $n \ge 6$ and any conditional optimal set $\gamma$ of
$n$-points for $P = \mathrm{uniformIcc}\ 0\ 1$ with respect to $\beta = \{1/4, 1/2\}$, the segment
counts $(k, \ell, m)$ are uniquely determined by $n \bmod 4$. -/
theorem theo1_twoPts_optimal_counts {n : ℕ} (_hn : 6 ≤ n) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta n γ) :
    let k := (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
    let l := (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
    let m := (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card
    (∀ x : ℕ, 1 ≤ x → n = 4 * x + 2 → k = x + 1 ∧ l = x + 2 ∧ m = 2 * x + 1) ∧
    (∀ x : ℕ, 1 ≤ x → n = 4 * x + 3 → k = x + 1 ∧ l = x + 2 ∧ m = 2 * x + 2) ∧
    (∀ x : ℕ, 1 ≤ x → n = 4 * x + 4 → k = x + 2 ∧ l = x + 2 ∧ m = 2 * x + 2) ∧
    (∀ x : ℕ, 1 ≤ x → n = 4 * x + 5 → k = x + 2 ∧ l = x + 2 ∧ m = 2 * x + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x hx rfl
    obtain ⟨hk, hl, hm, _, _⟩ := twoPts_optimal_triple_eq
      (n := 4 * x + 2) (k0 := x + 1) (l0 := x + 2) (m0 := 2 * x + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (twoPtsDistortion_min_mod0 hx) hopt
    exact ⟨hk, hl, hm⟩
  · rintro x hx rfl
    obtain ⟨hk, hl, hm, _, _⟩ := twoPts_optimal_triple_eq
      (n := 4 * x + 3) (k0 := x + 1) (l0 := x + 2) (m0 := 2 * x + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (twoPtsDistortion_min_mod1 hx) hopt
    exact ⟨hk, hl, hm⟩
  · rintro x hx rfl
    obtain ⟨hk, hl, hm, _, _⟩ := twoPts_optimal_triple_eq
      (n := 4 * x + 4) (k0 := x + 2) (l0 := x + 2) (m0 := 2 * x + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (twoPtsDistortion_min_mod2 hx) hopt
    exact ⟨hk, hl, hm⟩
  · rintro x hx rfl
    obtain ⟨hk, hl, hm, _, _⟩ := twoPts_optimal_triple_eq
      (n := 4 * x + 5) (k0 := x + 2) (l0 := x + 2) (m0 := 2 * x + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (twoPtsDistortion_min_mod3 hx) hopt
    exact ⟨hk, hl, hm⟩

/-- Example 3.11: for $n = 59 = 4 \cdot 14 + 3$, the unique conditional optimal set has
$(k, \ell, m) = (15, 16, 30)$ and $V_{59} = 12115621 / 505875628800$. -/
theorem example3_11_twoPts_n59 :
    condQuantError (uniformIcc 0 1) twoPtsBeta 59 = 12115621 / 505875628800 ∧
    IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 59 (twoPtsCodebook 15 16 30) ∧
    ∀ γ : Finset ℝ,
      IsCondOptimalSet (uniformIcc 0 1) twoPtsBeta 59 γ ↔ γ = twoPtsCodebook 15 16 30 := by
  have h := twoPts_unique_optimalSet_of_unique_min (n := 59) (k0 := 15) (l0 := 16) (m0 := 30)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (twoPtsDistortion_min_mod1 (x := 14) (by omega))
  have hval : twoPtsDistortion 15 16 30 = 12115621 / 505875628800 := by
    rw [twoPtsDistortion_eq]; norm_num
  rw [hval] at h
  exact h

end GeneralCounts

section DimensionAndCoefficient

private lemma twoPtsDistortion_anti_mono {k1 k2 l1 l2 m1 m2 : ℕ}
    (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (hl1 : 2 ≤ l1) (hl : l1 ≤ l2) (hm1 : 1 ≤ m1) (hm : m1 ≤ m2) :
    twoPtsDistortion k2 l2 m2 ≤ twoPtsDistortion k1 l1 m1 := by
  rw [twoPtsDistortion_eq, twoPtsDistortion_eq]
  have hk1' : (1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk1
  have hk' : (k1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk
  have hl1' : (2 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1
  have hl' : (l1 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl
  have hm1' : (1 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1
  have hm' : (m1 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm
  have h1 : 4 / (2 * (k2 : ℝ) - 1) ^ 2 ≤ 4 / (2 * (k1 : ℝ) - 1) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have h2 : 1 / ((l2 : ℝ) - 1) ^ 2 ≤ 1 / ((l1 : ℝ) - 1) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have h3 : 32 / (2 * (m2 : ℝ) - 1) ^ 2 ≤ 32 / (2 * (m1 : ℝ) - 1) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  linarith

/-- Squeeze bounds for $V_n(P, \beta)$ ($n \ge 6$) with $x = (n - 2)/4$:
$V_{x+2, x+3, 2x+3} \le V_n \le V_{x+1, x+2, 2x+1}$ and
$\frac{1}{12(4x+8)^2} < V_n < \frac{1}{12(4x)^2}$. -/
theorem twoPts_condQuantError_bounds {n : ℕ} (hn : 6 ≤ n) :
    let x := (n - 2) / 4
    twoPtsDistortion (x + 2) (x + 3) (2 * x + 3) ≤
      condQuantError (uniformIcc 0 1) twoPtsBeta n ∧
    condQuantError (uniformIcc 0 1) twoPtsBeta n ≤
      twoPtsDistortion (x + 1) (x + 2) (2 * x + 1) ∧
    1 / (12 * (4 * (x : ℝ) + 8) ^ 2) < condQuantError (uniformIcc 0 1) twoPtsBeta n ∧
    condQuantError (uniformIcc 0 1) twoPtsBeta n < 1 / (12 * (4 * (x : ℝ)) ^ 2) := by
  let x := (n - 2) / 4
  have hx : 1 ≤ (n - 2) / 4 := by omega
  obtain ⟨⟨γ, hopt⟩, _⟩ := twoPts_condQuantError_eq_sInf (n := n) (by omega)
  obtain ⟨hk, hl, hm, _, _, hdist⟩ := twoPts_optimalSet_eq (by omega) hopt
  obtain ⟨hc0, hc1, hc2, hc3⟩ := theo1_twoPts_optimal_counts hn hopt
  set k := (γ.filter (· ∈ Set.Icc (0 : ℝ) (1 / 4))).card
  set l := (γ.filter (· ∈ Set.Icc (1 / 4 : ℝ) (1 / 2))).card
  set m := (γ.filter (· ∈ Set.Icc (1 / 2 : ℝ) 1)).card
  have hbounds :
      x + 1 ≤ k ∧ k ≤ x + 2 ∧ x + 2 ≤ l ∧ l ≤ x + 3 ∧ 2 * x + 1 ≤ m ∧ m ≤ 2 * x + 3 := by
    have hrem : (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3 := by omega
    have hx_eq : 4 * x + (n - 2) % 4 = n - 2 := Nat.div_add_mod (n - 2) 4
    rcases hrem with hr | hr | hr | hr
    · obtain ⟨hk_eq, hl_eq, hm_eq⟩ := hc0 x hx (by omega)
      omega
    · obtain ⟨hk_eq, hl_eq, hm_eq⟩ := hc1 x hx (by omega)
      omega
    · obtain ⟨hk_eq, hl_eq, hm_eq⟩ := hc2 x hx (by omega)
      omega
    · obtain ⟨hk_eq, hl_eq, hm_eq⟩ := hc3 x hx (by omega)
      omega
  have herr_eq : condQuantError (uniformIcc 0 1) twoPtsBeta n = twoPtsDistortion k l m := by
    rw [← hopt.2.2.1, hdist]
  have hlo := twoPtsDistortion_anti_mono (by omega) hbounds.2.1 (by omega) hbounds.2.2.2.1
    (by omega) hbounds.2.2.2.2.2
  have hhi := twoPtsDistortion_anti_mono (by omega) hbounds.1 (by omega) hbounds.2.2.1
    (by omega) hbounds.2.2.2.2.1
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlo_rat :
      1 / (12 * (4 * (x : ℝ) + 8) ^ 2) < twoPtsDistortion (x + 2) (x + 3) (2 * x + 3) := by
    rw [twoPtsDistortion_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 4 / (2 * ((x : ℝ) + 2)) ^ 2 < 4 / (2 * ((x : ℝ) + 2) - 1) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
    have h2 : 32 / (4 * ((x : ℝ) + 2)) ^ 2 < 32 / (2 * (2 * (x : ℝ) + 3) - 1) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
    have hsub : (x : ℝ) + 3 - 1 = (x : ℝ) + 2 := by ring
    rw [hsub]
    have hid :
        1 / (12 * (4 * (x : ℝ) + 8) ^ 2) =
          (1 / 768) * (4 / (2 * ((x : ℝ) + 2)) ^ 2 + 1 / ((x : ℝ) + 2) ^ 2 +
            32 / (4 * ((x : ℝ) + 2)) ^ 2) := by
      field_simp; ring
    linarith
  have hhi_rat :
      twoPtsDistortion (x + 1) (x + 2) (2 * x + 1) < 1 / (12 * (4 * (x : ℝ)) ^ 2) := by
    rw [twoPtsDistortion_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h1 : 4 / (2 * ((x : ℝ) + 1) - 1) ^ 2 < 4 / (2 * (x : ℝ)) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
    have h2 : 1 / ((x : ℝ) + 2 - 1) ^ 2 < 1 / (x : ℝ) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
    have h3 : 32 / (2 * (2 * (x : ℝ) + 1) - 1) ^ 2 < 32 / (4 * (x : ℝ)) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by nlinarith) (by nlinarith)
    have hid :
        1 / (12 * (4 * (x : ℝ)) ^ 2) =
          (1 / 768) * (4 / (2 * (x : ℝ)) ^ 2 + 1 / (x : ℝ) ^ 2 + 32 / (4 * (x : ℝ)) ^ 2) := by
      field_simp; ring
    linarith
  rw [herr_eq]
  exact ⟨hlo, hhi, hlo_rat.trans_le hlo, hhi.trans_lt hhi_rat⟩

private noncomputable def twoPtsGridScale (n : ℕ) : ℝ :=
  4 * (((n - 2) / 4 : ℕ) : ℝ)

private lemma twoPtsGridScale_bounds {n : ℕ} (hn : 6 ≤ n) :
    (4 : ℝ) ≤ twoPtsGridScale n ∧
    twoPtsGridScale n ≤ (n : ℝ) ∧
    (n : ℝ) ≤ twoPtsGridScale n + 8 := by
  dsimp [twoPtsGridScale]
  have h1 : 1 ≤ (n - 2) / 4 := by omega
  have h1R : (1 : ℝ) ≤ (((n - 2) / 4 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 : 4 * ((n - 2) / 4) ≤ n := by omega
  have h2R : (4 * ((n - 2) / 4) : ℕ) ≤ (n : ℝ) := by exact_mod_cast h2
  have h3 : n ≤ 4 * ((n - 2) / 4) + 8 := by omega
  have h3R : (n : ℝ) ≤ (4 * ((n - 2) / 4) + 8 : ℕ) := by exact_mod_cast h3
  push_cast at h2R h3R
  exact ⟨by linarith, h2R, h3R⟩

private lemma tendsto_twoPtsGridScale : Tendsto twoPtsGridScale atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (b + 12)
  refine Filter.eventually_atTop.mpr ⟨N + 6, fun n hn ↦ ?_⟩
  have hle : (n : ℝ) - 6 ≤ twoPtsGridScale n := by
    have hnat : n - 6 ≤ 4 * ((n - 2) / 4) := by omega
    have hcast : ((n - 6 : ℕ) : ℝ) ≤ (4 * ((n - 2) / 4) : ℕ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at hcast
    push_cast at hcast
    dsimp [twoPtsGridScale]; linarith
  have hnR : (N : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- $V_n(P, \beta) \to 0$ as $n \to \infty$, so $V_\infty(P, \beta) = 0$. -/
theorem twoPts_tendsto_condQuantError :
    Tendsto (condQuantError (uniformIcc 0 1) twoPtsBeta) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ (twoPts_condQuantError_bounds hn).2.2.1.le.trans'
      (by positivity)⟩)
    (Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ (twoPts_condQuantError_bounds hn).2.2.2.le⟩)
  have hsq : Tendsto (fun n : ℕ ↦ 12 * (twoPtsGridScale n) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_twoPtsGridScale).const_mul_atTop
      (by norm_num)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (12 * (twoPtsGridScale n) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
  exact hinv

/-- $V_\infty(P, \beta) = 0$ for $P = \mathrm{uniformIcc}\ 0\ 1$ and $\beta = \{1/4, 1/2\}$. -/
theorem twoPts_condQuantLim_eq : condQuantLim (uniformIcc 0 1) twoPtsBeta = 0 :=
  condQuantLim_eq_of_tendsto twoPts_tendsto_condQuantError

private lemma tendsto_one_add_div_atTop (c : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 + c / y) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun y : ℝ ↦ c / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv

private lemma tendsto_log_ratio_shift (c : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.log (y + c) / Real.log y) atTop (𝓝 1) := by
  have hlog1 : Tendsto (fun y : ℝ ↦ Real.log (1 + c / y)) atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_one_add_div_atTop c)
    simpa [Function.comp_def, Real.log_one] using hcomp
  have hdiv : Tendsto (fun y : ℝ ↦ Real.log (1 + c / y) / Real.log y) atTop (𝓝 0) :=
    hlog1.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun y : ℝ ↦ 1 + Real.log (1 + c / y) / Real.log y) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 2 (|c| + 1))] with y hy
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hy.le)
  have hy_gt1 : 1 < y := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hy.le)
  have hcy_pos : 0 < 1 + c / y := by
    have habs : |c| < y := by linarith [(le_max_right 2 (|c| + 1)).trans hy.le, abs_nonneg c]
    have h1' : -y < c := (abs_lt.mp habs).1
    have : -1 < c / y := by rw [lt_div_iff₀ hy_pos]; linarith
    linarith
  have hmul : y + c = y * (1 + c / y) := by field_simp [hy_pos.ne']
  have hlog_ne : Real.log y ≠ 0 := (Real.log_pos hy_gt1).ne'
  rw [hmul, Real.log_mul hy_pos.ne' hcy_pos.ne', add_div, div_self hlog_ne]

private lemma tendsto_two_log_div_log_twelve_sq (c : ℝ) :
    Tendsto (fun y : ℝ ↦ 2 * Real.log (y + c) / Real.log (12 * y ^ 2)) atTop (𝓝 1) := by
  have hnum := tendsto_log_ratio_shift c
  have hden : Tendsto (fun y : ℝ ↦ Real.log 12 / (2 * Real.log y) + 1) atTop (𝓝 1) := by
    have hd : Tendsto (fun y : ℝ ↦ Real.log 12 / (2 * Real.log y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa using hd.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot :
      Tendsto (fun y : ℝ ↦ (Real.log (y + c) / Real.log y) /
        (Real.log 12 / (2 * Real.log y) + 1)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with y hy
  have hy_pos : 0 < y := by linarith
  have hlog_ne : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hy_pos.ne'), Real.log_pow]
  push_cast
  field_simp [hlog_ne]

private lemma tendsto_two_log_div_log_twelve_shift_sq :
    Tendsto (fun y : ℝ ↦ 2 * Real.log y / Real.log (12 * (y + 8) ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ ↦ 2 * Real.log (y + 8 + 0) / Real.log (12 * (y + 8) ^ 2))
      atTop (𝓝 1) :=
    (tendsto_two_log_div_log_twelve_sq 0).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun y : ℝ ↦ (Real.log (y + 8) / Real.log y)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_log_ratio_shift 8).inv₀ one_ne_zero
  have hprod :
      Tendsto (fun y : ℝ ↦
        (2 * Real.log (y + 8 + 0) / Real.log (12 * (y + 8) ^ 2)) *
          (Real.log (y + 8) / Real.log y)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with y hy
  have hlog_ne : Real.log (y + 8) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [add_zero]
  field_simp [hlog_ne]

/-- Theorem 3.12: the conditional quantization dimension of
$P = \mathrm{uniformIcc}\ 0\ 1$ with respect to $\beta = \{1/4, 1/2\}$ exists and equals $1$. -/
theorem theo3_twoPts_hasCondQuantDim :
    HasCondQuantDim (uniformIcc 0 1) twoPtsBeta 1 := by
  rw [hasCondQuantDim_def]
  have hlo_lim :
      Tendsto (fun n : ℕ ↦ 2 * Real.log (twoPtsGridScale n) /
        Real.log (12 * (twoPtsGridScale n + 8) ^ 2)) atTop (𝓝 1) :=
    tendsto_two_log_div_log_twelve_shift_sq.comp tendsto_twoPtsGridScale
  have hhi_lim :
      Tendsto (fun n : ℕ ↦ 2 * Real.log (twoPtsGridScale n + 8) /
        Real.log (12 * (twoPtsGridScale n) ^ 2)) atTop (𝓝 1) :=
    (tendsto_two_log_div_log_twelve_sq 8).comp tendsto_twoPtsGridScale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ hn⟩] with n hn
    obtain ⟨_, _, hlo, hhi⟩ := twoPts_condQuantError_bounds hn
    obtain ⟨hy_ge, hn_ge, _⟩ := twoPtsGridScale_bounds hn
    change 1 / (12 * (twoPtsGridScale n + 8) ^ 2) <
      condQuantError (uniformIcc 0 1) twoPtsBeta n at hlo
    change condQuantError (uniformIcc 0 1) twoPtsBeta n <
      1 / (12 * (twoPtsGridScale n) ^ 2) at hhi
    have hVn_pos : 0 < condQuantError (uniformIcc 0 1) twoPtsBeta n :=
      lt_trans (by positivity) hlo
    have hVn_lt1 : condQuantError (uniformIcc 0 1) twoPtsBeta n < 1 := by
      refine hhi.trans ?_
      rw [div_lt_one (by positivity)]
      nlinarith
    have hlog_Vn_pos : 0 < -Real.log (condQuantError (uniformIcc 0 1) twoPtsBeta n) :=
      neg_pos.mpr (Real.log_neg hVn_pos hVn_lt1)
    have hlog_Vn_le : -Real.log (condQuantError (uniformIcc 0 1) twoPtsBeta n) ≤
        Real.log (12 * (twoPtsGridScale n + 8) ^ 2) := by
      have h1 : Real.log (1 / (12 * (twoPtsGridScale n + 8) ^ 2)) <
          Real.log (condQuantError (uniformIcc 0 1) twoPtsBeta n) :=
        Real.log_lt_log (by positivity) hlo
      rw [one_div, Real.log_inv] at h1
      linarith
    have hlog_y_le : Real.log (twoPtsGridScale n) ≤ Real.log n :=
      Real.log_le_log (by linarith) hn_ge
    rw [condQuantDimSeq_def, twoPts_condQuantLim_eq, sub_zero]
    exact div_le_div₀
      (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ twoPtsGridScale n)])
      (mul_le_mul_of_nonneg_left hlog_y_le (by norm_num)) hlog_Vn_pos hlog_Vn_le
  · filter_upwards [Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ hn⟩] with n hn
    obtain ⟨_, _, hlo, hhi⟩ := twoPts_condQuantError_bounds hn
    obtain ⟨hy_ge, _, hn_le⟩ := twoPtsGridScale_bounds hn
    change condQuantError (uniformIcc 0 1) twoPtsBeta n <
      1 / (12 * (twoPtsGridScale n) ^ 2) at hhi
    have hVn_pos : 0 < condQuantError (uniformIcc 0 1) twoPtsBeta n :=
      lt_trans (by positivity) hlo
    have hlog_y_pos : 0 < Real.log (12 * (twoPtsGridScale n) ^ 2) := Real.log_pos (by nlinarith)
    have hlog_Vn_ge : Real.log (12 * (twoPtsGridScale n) ^ 2) ≤
        -Real.log (condQuantError (uniformIcc 0 1) twoPtsBeta n) := by
      have h1 : Real.log (condQuantError (uniformIcc 0 1) twoPtsBeta n) <
          Real.log (1 / (12 * (twoPtsGridScale n) ^ 2)) :=
        Real.log_lt_log hVn_pos hhi
      rw [one_div, Real.log_inv] at h1
      linarith
    have hlog_n_le : Real.log n ≤ Real.log (twoPtsGridScale n + 8) :=
      Real.log_le_log (by positivity) hn_le
    rw [condQuantDimSeq_def, twoPts_condQuantLim_eq, sub_zero]
    exact div_le_div₀
      (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ twoPtsGridScale n + 8)])
      (mul_le_mul_of_nonneg_left hlog_n_le (by norm_num)) hlog_y_pos hlog_Vn_ge

/-- Corollary of Theorem 3.12: `condQuantDim (uniformIcc 0 1) twoPtsBeta = 1`. -/
theorem theo3_twoPts_condQuantDim_eq :
    condQuantDim (uniformIcc 0 1) twoPtsBeta = 1 :=
  theo3_twoPts_hasCondQuantDim.condQuantDim_eq

/-- Theorem 3.13: the $1$-dimensional conditional quantization coefficient of
$P = \mathrm{uniformIcc}\ 0\ 1$ with respect to $\beta = \{1/4, 1/2\}$ exists and equals
$1 / 12$. -/
theorem theo4_twoPts_hasCondQuantCoeff :
    HasCondQuantCoeff (uniformIcc 0 1) twoPtsBeta 1 (1 / 12) := by
  rw [hasCondQuantCoeff_def]
  have hlo_lim :
      Tendsto (fun n : ℕ ↦ (1 / 12 : ℝ) * (twoPtsGridScale n / (twoPtsGridScale n + 8)) ^ 2)
        atTop (𝓝 (1 / 12)) := by
    have hq : Tendsto (fun z : ℝ ↦ z / (z + 8)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun z : ℝ ↦ (1 + 8 / z)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_one_add_div_atTop 8).inv₀ one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
      have hz_ne : z ≠ 0 := by linarith
      field_simp [hz_ne]
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 / 12 : ℝ))).mul ((hq.comp tendsto_twoPtsGridScale).pow 2)
  have hhi_lim :
      Tendsto (fun n : ℕ ↦ (1 / 12 : ℝ) * ((twoPtsGridScale n + 8) / twoPtsGridScale n) ^ 2)
        atTop (𝓝 (1 / 12)) := by
    have hq : Tendsto (fun z : ℝ ↦ (z + 8) / z) atTop (𝓝 1) := by
      refine (tendsto_one_add_div_atTop 8).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
      have hz_ne : z ≠ 0 := by linarith
      field_simp [hz_ne]
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 / 12 : ℝ))).mul ((hq.comp tendsto_twoPtsGridScale).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ hn⟩] with n hn
    obtain ⟨_, _, hlo, _⟩ := twoPts_condQuantError_bounds hn
    obtain ⟨hy_ge, hn_ge, _⟩ := twoPtsGridScale_bounds hn
    change 1 / (12 * (twoPtsGridScale n + 8) ^ 2) <
      condQuantError (uniformIcc 0 1) twoPtsBeta n at hlo
    have hsq : (twoPtsGridScale n) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 :
        (1 / 12 : ℝ) * (twoPtsGridScale n / (twoPtsGridScale n + 8)) ^ 2 =
          (twoPtsGridScale n) ^ 2 * (1 / (12 * (twoPtsGridScale n + 8) ^ 2)) := by
      field_simp
    rw [condQuantCoeffSeq_def, twoPts_condQuantLim_eq, sub_zero, div_one,
      Real.rpow_two, h1]
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
      (mul_le_mul_of_nonneg_left hlo.le (by positivity))
  · filter_upwards [Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ hn⟩] with n hn
    obtain ⟨_, _, _, hhi⟩ := twoPts_condQuantError_bounds hn
    obtain ⟨hy_ge, _, hn_le⟩ := twoPtsGridScale_bounds hn
    change condQuantError (uniformIcc 0 1) twoPtsBeta n <
      1 / (12 * (twoPtsGridScale n) ^ 2) at hhi
    have hsq : (n : ℝ) ^ 2 ≤ (twoPtsGridScale n + 8) ^ 2 := by nlinarith
    have h1 :
        (1 / 12 : ℝ) * ((twoPtsGridScale n + 8) / twoPtsGridScale n) ^ 2 =
          (twoPtsGridScale n + 8) ^ 2 * (1 / (12 * (twoPtsGridScale n) ^ 2)) := by
      field_simp
    rw [condQuantCoeffSeq_def, twoPts_condQuantLim_eq, sub_zero, div_one,
      Real.rpow_two, h1]
    exact (mul_le_mul_of_nonneg_left hhi.le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq (by positivity))

/-- Corollary of Theorem 3.13: `condQuantCoeff (uniformIcc 0 1) twoPtsBeta 1 = 1 / 12`. -/
theorem theo4_twoPts_condQuantCoeff_eq :
    condQuantCoeff (uniformIcc 0 1) twoPtsBeta 1 = 1 / 12 :=
  theo4_twoPts_hasCondQuantCoeff.condQuantCoeff_eq

end DimensionAndCoefficient

end Papers.arxiv_2402_08036
