module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.PairTable
public import Papers.arxiv_2404_02021.PairRamseyLower
public import Papers.arxiv_2404_02021.CycleAvoidability
public import Papers.arxiv_2404_02021.Supersaturation
public import Papers.arxiv_2404_02021.SteppingUp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Pair-Density Ramsey Theorems, Tightness Corollaries, and Non-Vacuity Witnesses

This module assembles Theorems 2.3 and 1.1 (`main.tex:117-121, 218-220`) of Conlon, Fox, Gunby,
He, Mubayi, Suk, and Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers* (`arXiv:2404.02021`),
derives the matching `2 ^ (Θ(n log n))` corollaries for links of odd cycles and tight cycles of
length not divisible by `3` (`main.tex:115, 133`), and records unconditional non-degenerate
joint-hypothesis witness theorems on concrete $3$-uniform hypergraphs (`linkCycle 3` and
`tightCycle 3 5`). All results use only standard Lean axioms.
-/

namespace Papers.arxiv_2404_02021

open TauCeti.UniformHypergraph Finset

public section

private lemma embeds_Knnn_Kn3 {m n : ℕ} (h : 3 * m ≤ n) :
    (Knnn m).Embeds (Kn3 n) := by
  let φ : (Σ i : Fin 3, Fin (![m, m, m] i)) → Fin n := fun p ↦
    ⟨p.1.1 * m + p.2.1, by
      rcases p with ⟨i, j⟩
      have hi : i.1 < 3 := i.2
      have hj : j.1 < m := by fin_cases i <;> exact j.2
      nlinarith⟩
  have hφ : Function.Injective φ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hv : i₁.1 * m + j₁.1 = i₂.1 * m + j₂.1 := congrArg Fin.val heq
    have hj₁ : j₁.1 < m := by fin_cases i₁ <;> exact j₁.2
    have hj₂ : j₂.1 < m := by fin_cases i₂ <;> exact j₂.2
    have hi : i₁ = i₂ := Fin.ext (by nlinarith)
    subst hi
    have hj : j₁ = j₂ := Fin.ext (by omega)
    simp [hj]
  exact embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφ, isHom_complete_right_of_injective hφ⟩⟩

private lemma ramsey3_mono_right {W₀ W₁ W₂ : Type*} [Finite W₀] [Finite W₁] [Finite W₂]
    [DecidableEq W₂]
    (H₀ : TauCeti.UniformHypergraph 3 W₀) {H₁ : TauCeti.UniformHypergraph 3 W₁}
    {H₂ : TauCeti.UniformHypergraph 3 W₂} (hemb : H₁.Embeds H₂) :
    ramsey3 H₀ H₁ ≤ ramsey3 H₀ H₂ := by
  classical
  change H₀.edgeRamseyNumber₂ H₁ ≤ H₀.edgeRamseyNumber₂ H₂
  rw [edgeRamseyNumber₂_le_iff]
  have hR := isEdgeRamsey₂_complete_edgeRamseyNumber₂ H₀ H₂
  have hrefl : H₀.Embeds H₀ :=
    embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_id H₀⟩⟩
  exact hR.of_embeds hrefl hemb

/-- Theorem 2.3 (`\label{thm:main}`, `main.tex:218-220`): every avoidable $3$-graph `H` satisfies
`r(H, K_{n,n,n}^{(3)}) ≥ 2 ^ (Ω_H(n log n))`. -/
theorem ramsey3_Knnn_ge_of_isAvoidable {V : Type*} [Finite V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (hH : IsAvoidable H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤ (ramsey3 H (Knnn n) : ℝ) := by
  obtain ⟨ε₀, hε₀_pos, hTable⟩ := exists_isGoodPairTable (#H.shadow)
  let ε : ℝ := min ε₀ (1 / 8)
  have hε0 : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε14 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨t₁, ht₁⟩ := hTable ε hε0 hε_le
  obtain ⟨t₂, n₂, ht₂_ge, hNoBlue⟩ := exists_pairColoring_no_blue_Knnn_of_table hε0 hε14
  let t₀ : ℕ := max (max t₁ t₂) 4
  let c : ℝ := ε ^ 2 / (4000 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by positivity
  let n₀ : ℕ := max (max n₂ 16)
    (max (Nat.ceil (((t₀ + 1 : ℕ) : ℝ) ^ (1 / ε)) + 1)
      (max (Nat.ceil ((2 : ℝ) ^ (2 / ε)) + 1)
        (max (Nat.ceil (2000 / ε) + 1) (Nat.ceil (4000 / ε ^ 2) + 1))))
  refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
  have hn_n₂ : n₂ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_16 : 16 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_t : ((t₀ + 1 : ℕ) : ℝ) ^ (1 / ε) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (((t₀ + 1 : ℕ) : ℝ) ^ (1 / ε)) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_ge_two : (2 : ℝ) ^ (2 / ε) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((2 : ℝ) ^ (2 / ε)) ≤ n :=
      le_trans (Nat.le_succ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_ge_eps : 2000 / ε ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2000 / ε) ≤ n :=
      le_trans (Nat.le_succ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_ge_eps2 : 4000 / ε ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4000 / ε ^ 2) ≤ n :=
      le_trans (Nat.le_succ _)
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hpow_ge : ((t₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_t hε0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h1
  let t : ℕ := Nat.floor ((n : ℝ) ^ ε)
  have ht_ge_t₀ : t₀ ≤ t := by
    have h1 : t₀ + 1 ≤ t := Nat.le_floor hpow_ge
    omega
  have ht_ge_t₁ : t₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht_ge_t₀)
  have ht_ge_t₂ : t₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht_ge_t₀)
  have ht_ge_4 : 4 ≤ t := (le_max_right _ _).trans ht_ge_t₀
  have ht_le_pow : (t : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge_half : (n : ℝ) ^ ε / 2 ≤ (t : ℝ) := by
    have hlt : (n : ℝ) ^ ε < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_4
    linarith
  have h2_le_half : (2 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_two (by positivity : (0 : ℝ) ≤ ε / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h1
  have hlog_t : (ε / 2) * Real.log (n : ℝ) ≤ Real.log (t : ℝ) := by
    have hlog_half : Real.log 2 ≤ (ε / 2) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) h2_le_half
      rwa [Real.log_rpow hn_pos] at h1
    have h1 := Real.log_le_log (by positivity) ht_ge_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn_pos] at h1
    linarith
  obtain ⟨g, hg⟩ := ht₁ t ht_ge_t₁
  have hg3 : HasNoBlueTripartite ε g := hasNoBlueTripartite_iff.mpr (isGoodPairTable_iff.mp hg).2.2
  let M : ℝ := (t : ℝ) ^ (ε * (n : ℝ) / 1000)
  have hM_ge_two : (2 : ℝ) ≤ M := by
    have hexp : (2 : ℝ) ≤ ε * (n : ℝ) / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      have := (div_le_iff₀ hε0).mp hn_ge_eps
      linarith
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) ht2 (by norm_num)
      _ ≤ (t : ℝ) ^ (ε * (n : ℝ) / 1000) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let N : ℕ := Nat.floor M
  have hN_le : (N : ℝ) ≤ M := Nat.floor_le (by positivity)
  obtain ⟨f, hNoBlueF⟩ := hNoBlue n t hn_n₂ ht_ge_t₂ ht_le_pow g hg3 N hN_le
  have hNoRedF : ¬ H.Embeds ((Kn3 N).colorClass (pairColoring N t f g) false) :=
    no_red_copy_of_isGoodPairTable hH hg f
  have hNotRamsey : ¬ (Kn3 N).IsEdgeRamsey₂ H (Knnn n) := by
    intro hR
    rcases (isEdgeRamsey₂_iff.mp hR) (pairColoring N t f g) with hRed | hBlue
    · exact hNoRedF hRed
    · exact hNoBlueF hBlue
  have hN_lt : N < ramsey3 H (Knnn n) := by
    by_contra hle
    exact hNotRamsey (edgeRamseyNumber₂_le_iff.mp (not_lt.mp hle))
  have hlog_n_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have h2pow_le_M_half : (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤ M / 2 := by
    have hM_eq : M = Real.exp ((ε * (n : ℝ) / 1000) * Real.log (t : ℝ)) := by
      dsimp [M]; rw [Real.rpow_def_of_pos ht_pos]; ring_nf
    have hL_eq : (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) =
        Real.exp (c * (n : ℝ) * Real.log (n : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    have hhalf : M / 2 = Real.exp ((ε * (n : ℝ) / 1000) * Real.log (t : ℝ) - Real.log 2) := by
      rw [hM_eq, Real.exp_sub, Real.exp_log (by norm_num)]
    rw [hL_eq, hhalf, Real.exp_le_exp]
    have hprod1 : (ε ^ 2 / 2000) * (n : ℝ) * Real.log (n : ℝ) ≤
        (ε * (n : ℝ) / 1000) * Real.log (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_t (by positivity : 0 ≤ ε * (n : ℝ) / 1000)
      linarith
    have hc_mul : c * (n : ℝ) * Real.log (n : ℝ) * Real.log 2 =
        (ε ^ 2 / 4000) * (n : ℝ) * Real.log (n : ℝ) := by
      dsimp [c]; field_simp [hlog2.ne']
    have hlog_n_gt : Real.log 2 ≤ (ε ^ 2 / 4000) * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : 1 ≤ (ε ^ 2 / 4000) * (n : ℝ) := by
        rw [show (ε ^ 2 / 4000) * (n : ℝ) = (n : ℝ) / (4000 / ε ^ 2) by field_simp [hε0.ne']]
        exact (one_le_div (by positivity)).mpr hn_ge_eps2
      calc Real.log 2 ≤ Real.log (n : ℝ) := hlog_n_ge
        _ = 1 * Real.log (n : ℝ) := (one_mul _).symm
        _ ≤ ((ε ^ 2 / 4000) * (n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hM_half_le_N : M / 2 ≤ (N : ℝ) := by
    have hlt : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
    linarith
  calc (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ))
      ≤ M / 2 := h2pow_le_M_half
    _ ≤ (N : ℝ) := hM_half_le_N
    _ ≤ (ramsey3 H (Knnn n) : ℝ) := by exact_mod_cast hN_lt.le

/-- Theorem 1.1 (`\label{thm:mainmpair}`, `main.tex:117-119`): if `mpair H ≥ 1 / 2`, then
`r(H, K_{n,n,n}^{(3)}) ≥ 2 ^ (Ω_H(n log n))`. -/
theorem ramsey3_Knnn_ge_of_one_half_le_mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (hH : (1 / 2 : ℚ) ≤ mpair H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤ (ramsey3 H (Knnn n) : ℝ) :=
  ramsey3_Knnn_ge_of_isAvoidable H ((isAvoidable_iff_one_half_le_mpair H).mpr hH)

/-- Clique variant of Theorem 1.1 (`main.tex:121`): since `K_{n,n,n}^{(3)} ⊆ K_{3n}^{(3)}`,
if `mpair H ≥ 1 / 2` then `r(H, K_n^{(3)}) ≥ 2 ^ (Ω_H(n log n))`. -/
theorem ramsey3_Kn3_ge_of_one_half_le_mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (hH : (1 / 2 : ℚ) ≤ mpair H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤ (ramsey3 H (Kn3 n) : ℝ) := by
  obtain ⟨c, hc, n₀, hbound⟩ := ramsey3_Knnn_ge_of_one_half_le_mpair H hH
  refine ⟨c / 8, by positivity, max (3 * n₀) 27, fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n / 3 := by omega
  have hn27 : 27 ≤ n := (le_max_right _ _).trans hn
  have hmono : ramsey3 H (Knnn (n / 3)) ≤ ramsey3 H (Kn3 n) :=
    ramsey3_mono_right H (embeds_Knnn_Kn3 (by omega))
  have h1 := hbound (n / 3) hn₀
  have hdiv : (n : ℝ) / 4 ≤ ((n / 3 : ℕ) : ℝ) := by
    have : n ≤ 4 * (n / 3) := by omega
    have : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlog_div : Real.log (n : ℝ) / 2 ≤ Real.log ((n / 3 : ℕ) : ℝ) := by
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) by
          rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) hn16 (by norm_num)
      have hmul : 4 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
        rwa [← Real.rpow_add (by positivity : (0 : ℝ) < n),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h
      linarith
    have hlog := Real.log_le_log (by positivity) hsq
    rwa [Real.log_rpow (by positivity), show (1 / 2 : ℝ) * Real.log (n : ℝ) =
      Real.log (n : ℝ) / 2 by ring] at hlog
  have hexp : (c / 8) * (n : ℝ) * Real.log (n : ℝ) ≤
      c * ((n / 3 : ℕ) : ℝ) * Real.log ((n / 3 : ℕ) : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hprod : ((n : ℝ) / 4) * (Real.log (n : ℝ) / 2) ≤
        ((n / 3 : ℕ) : ℝ) * Real.log ((n / 3 : ℕ) : ℝ) :=
      mul_le_mul hdiv hlog_div (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left hprod hc.le
    linarith
  calc (2 : ℝ) ^ ((c / 8) * (n : ℝ) * Real.log (n : ℝ))
      ≤ (2 : ℝ) ^ (c * ((n / 3 : ℕ) : ℝ) * Real.log ((n / 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ (ramsey3 H (Knnn (n / 3)) : ℝ) := h1
    _ ≤ (ramsey3 H (Kn3 n) : ℝ) := by exact_mod_cast hmono

/-- Tightness for links of odd cycles (`main.tex:115, 133`): for every odd `k ≥ 3`,
`r(L_k^{(3)}, K_{n,n,n}^{(3)}) = 2 ^ (Θ_k(n log n))`. -/
theorem ramsey3_linkCycle_Knnn_theta {k : ℕ} (hk : 3 ≤ k) (hodd : ¬ 2 ∣ k) :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤ (ramsey3 (linkCycle k) (Knnn n) : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 (linkCycle k) (Knnn n) : ℝ) ≤ (2 : ℝ) ^ (C * (n : ℝ) * Real.log (n : ℝ))) :=
  ⟨ramsey3_Knnn_ge_of_one_half_le_mpair (linkCycle k)
      (by rw [mpair_linkCycle_eq_one_half_of_odd hk hodd]),
   ramsey3_Knnn_le_exp_n_log_n_of_isShadowIncreasing (isShadowIncreasing_linkCycle k hk)⟩

/-- Lower bound for all tight cycles `C_k^{(3)}` (`k ≥ 3`, `3 ∤ k`, including `k = 4`):
`r(C_k^{(3)}, K_{n,n,n}^{(3)}) ≥ 2 ^ (Ω_k(n log n))`. -/
theorem ramsey3_tightCycle_Knnn_ge {k : ℕ} (hk : 3 ≤ k) (hndvd : ¬ 3 ∣ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤
        (ramsey3 (TauCeti.UniformHypergraph.tightCycle 3 k hk) (Knnn n) : ℝ) :=
  ramsey3_Knnn_ge_of_one_half_le_mpair _ (one_half_le_mpair_tightCycle_of_not_dvd hk hndvd)

/-- Tightness for tight cycles `C_k^{(3)}` (`k ≥ 5`, `3 ∤ k`, `main.tex:115, 133`):
`r(C_k^{(3)}, K_{n,n,n}^{(3)}) = 2 ^ (Θ_k(n log n))`. -/
theorem ramsey3_tightCycle_Knnn_theta {k : ℕ} (hk : 5 ≤ k) (hndvd : ¬ 3 ∣ k) :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * (n : ℝ) * Real.log (n : ℝ)) ≤
        (ramsey3 (TauCeti.UniformHypergraph.tightCycle 3 k (by omega)) (Knnn n) : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (ramsey3 (TauCeti.UniformHypergraph.tightCycle 3 k (by omega)) (Knnn n) : ℝ) ≤
        (2 : ℝ) ^ (C * (n : ℝ) * Real.log (n : ℝ))) :=
  ⟨ramsey3_tightCycle_Knnn_ge (by omega) hndvd,
   ramsey3_Knnn_le_exp_n_log_n_of_isShadowIncreasing (isShadowIncreasing_tightCycle k (Or.inr hk))⟩

/-! ## Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness on the link of the triangle `L_3^{(3)}` (`4` vertices,
`3` edges): it simultaneously satisfies `mpair = 1 / 2`, `1 / 3 < mpair`, `IsAvoidable`, and
`IsShadowIncreasing`. -/
theorem linkCycle_three_joint_witness :
    mpair (linkCycle 3) = 1 / 2 ∧
    (1 / 3 : ℚ) < mpair (linkCycle 3) ∧
    IsAvoidable (linkCycle 3) ∧
    IsShadowIncreasing (linkCycle 3) := by
  have hm : mpair (linkCycle 3) = 1 / 2 :=
    mpair_linkCycle_eq_one_half_of_odd (by decide) (by decide)
  exact ⟨hm, by norm_num [hm],
    (isAvoidable_iff_one_half_le_mpair (linkCycle 3)).mpr (by rw [hm]),
    isShadowIncreasing_linkCycle 3 (by decide)⟩

/-- Unconditional non-degenerate witness on the tight $5$-cycle `C_5^{(3)}` (`5` vertices,
`5` edges): it simultaneously satisfies `mpair = 1 / 2`, `IsAvoidable`, and
`IsShadowIncreasing`. -/
theorem tightCycle_five_joint_witness :
    mpair (TauCeti.UniformHypergraph.tightCycle 3 5 (by decide)) = 1 / 2 ∧
    IsAvoidable (TauCeti.UniformHypergraph.tightCycle 3 5 (by decide)) ∧
    IsShadowIncreasing (TauCeti.UniformHypergraph.tightCycle 3 5 (by decide)) := by
  have hm : mpair (TauCeti.UniformHypergraph.tightCycle 3 5 (by decide)) = 1 / 2 :=
    mpair_tightCycle_eq_one_half_of_not_dvd (by decide) (by decide)
  exact ⟨hm, (isAvoidable_iff_one_half_le_mpair _).mpr (by rw [hm]),
    isShadowIncreasing_tightCycle 5 (Or.inr (by decide))⟩

/-- Unconditional non-degenerate witness inhabiting both `IsGoodPairTable` and
`HasNoBlueTripartite` simultaneously for `M = 6`. -/
theorem exists_goodPairTable_and_noBlueTripartite_witness :
    ∃ (t : ℕ) (ε : ℝ) (g : Fin t → Fin t → Fin t → Bool),
      0 < ε ∧ 2 ≤ t ∧ IsGoodPairTable 6 ε g ∧ HasNoBlueTripartite ε g := by
  obtain ⟨ε₀, hε₀, hT⟩ := exists_isGoodPairTable 6
  obtain ⟨t₀, ht₀⟩ := hT ε₀ hε₀ le_rfl
  obtain ⟨g, hg⟩ := ht₀ (max t₀ 2) (le_max_left _ _)
  exact ⟨max t₀ 2, ε₀, g, hε₀, le_max_right _ _, hg,
    hasNoBlueTripartite_iff.mpr (isGoodPairTable_iff.mp hg).2.2⟩

/-- Unconditional non-degenerate witness inhabiting `IsPseudorandomLinearTripleSystem`
(from Lemma 3.1). -/
theorem exists_pseudorandomLinearTripleSystem_witness :
    ∃ (k : ℕ) (F : TauCeti.UniformHypergraph 3 (Fin k)),
      3 ≤ k ∧ IsPseudorandomLinearTripleSystem k F := by
  obtain ⟨k₀, hk₀⟩ := exists_pseudorandom_linear_triple_system
  obtain ⟨F, hF⟩ := hk₀ (max k₀ 3) (le_max_left _ _)
  exact ⟨max k₀ 3, F, le_max_right _ _, hF⟩

end

end Papers.arxiv_2404_02021
