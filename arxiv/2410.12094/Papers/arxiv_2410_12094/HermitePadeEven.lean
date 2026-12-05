module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.Normality
public import Papers.arxiv_2410_12094.OneMeasure
public import Papers.arxiv_2410_12094.CaratheodoryKernel
public import Papers.arxiv_2410_12094.LaurentAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Two-Point Hermite–Padé Problem for Even Multi-Indices

Under standard Lean axioms, this module formalizes Section 6.1 of
`arXiv:2410.12094` for multi-indices `n : Fin r → ℕ` with all components `n j` even:
* Branch-cut independence of `IsMonicPhi`, `IsPhiNormal`, and `heinePhi` for even `n`.
* Algebraic (`IsLaurentTypeIIHermitePadeEven`) and function-level (`IsTypeIIHermitePadeEven`)
  two-point Hermite–Padé problems at `0` and `∞`, `secondKindEvenPoly`, the equivalence with
  Laurent multiple orthogonality, vanishing of
  `∫ φ dμ_j` for `n_j > 0`, and a probability-measure example at `n_j = 0` with `∫ φ dμ_0 = 1`.
* Equivalence between unique monic solvability (`φ.coeff (|n|/2) = 1`) and `IsPhiNormal`,
  equality with `heinePhi`, a counterexample to the literal
  `z^{|n|}`-coefficient wording (`cor_HPvsMLOPUC_literal_coeff_counterexample`), `r = 1` reduction
  to `z^{-n/2} Φ_n(z)`, and the reversed problem via `laurentSharp`/`sharp`.
-/

@[expose] public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset LaurentPolynomial MeasureTheory Metric Set
open scoped ComplexConjugate Matrix Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Parity Helpers and Branch-Cut Independence for Even Multi-Indices -/

/-- For an even multi-index `n : Fin r → ℕ`, componentwise halving halves `multiIndexNorm`. -/
theorem multiIndexNorm_div_two_of_even {r : ℕ} {n : Fin r → ℕ} (hn : ∀ j, Even (n j)) :
    multiIndexNorm (fun j ↦ n j / 2) = multiIndexNorm n / 2 ∧
      2 * (multiIndexNorm n / 2) = multiIndexNorm n := by
  have h2 : ∀ j, n j = 2 * (n j / 2) := fun j ↦ by obtain ⟨k, hk⟩ := hn j; omega
  have : multiIndexNorm n = 2 * multiIndexNorm (fun j ↦ n j / 2) := by
    simp_rw [multiIndexNorm_def, Finset.mul_sum, ← h2]
  omega
/-- If every component `n j` is even, then `multiIndexNorm n` is even. -/
theorem even_multiIndexNorm_of_even {r : ℕ} {n : Fin r → ℕ} (hn : ∀ j, Even (n j)) :
    Even (multiIndexNorm n) :=
  ⟨multiIndexNorm n / 2, by have := (multiIndexNorm_div_two_of_even hn).2; omega⟩
private lemma monicPhiAnsatz_congr_branch_of_even {N : ℕ} (hN : Even N) (c : Fin N → ℂ)
    (t₁ t₂ : ℝ) : monicPhiAnsatz t₁ N c = monicPhiAnsatz t₂ N c := by
  obtain ⟨L, rfl⟩ := hN; funext z
  rw [monicPhiAnsatz_def, monicPhiAnsatz_def, halfSpanEval_def, halfSpanEval_def,
    show ((L + L : ℕ) : ℤ) = 2 * (L : ℤ) by push_cast; ring, halfPow_two_mul, halfPow_two_mul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ by
    rw [show -(2 * (L : ℤ)) + 2 * (s : ℤ) = 2 * (-(L : ℤ) + (s : ℤ)) by ring,
      halfPow_two_mul, halfPow_two_mul]
private lemma halfPow_even_sub_two_mul {m : ℕ} (hm : Even m) (s : ℤ) (t₀ : ℝ) (z : ℂ) :
    halfPow t₀ z ((m : ℤ) - 2 * s) = z ^ (((m / 2 : ℕ) : ℤ) - s) := by
  obtain ⟨k, rfl⟩ := hm; rw [show (k + k) / 2 = k by omega,
    show ((k + k : ℕ) : ℤ) - 2 * s = 2 * ((k : ℤ) - s) by push_cast; ring, halfPow_two_mul]
/-- When all `n j` are even, `IsMonicPhi t₀ μ n φ` is independent of the branch cut `t₀`. -/
theorem isMonicPhi_congr_branch_of_even {r : ℕ} {μ : Fin r → Measure Circle} {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (t₁ t₂ : ℝ) (φ : ℂ → ℂ) : IsMonicPhi t₁ μ n φ ↔ IsMonicPhi t₂ μ n φ := by
  rw [isMonicPhi_def, isMonicPhi_def]; exact and_congr (exists_congr fun c ↦ by
    rw [monicPhiAnsatz_congr_branch_of_even (even_multiIndexNorm_of_even hn) c t₁ t₂])
    (forall_congr' fun j ↦ forall_congr' fun _ ↦ by simp_rw [halfPow_even_sub_two_mul (hn j)])
/-- When all `n j` are even, `IsPhiNormal t₀ μ n` is independent of the branch cut `t₀`. -/
theorem isPhiNormal_congr_branch_of_even {r : ℕ} {μ : Fin r → Measure Circle} {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (t₁ t₂ : ℝ) : IsPhiNormal t₁ μ n ↔ IsPhiNormal t₂ μ n := by
  rw [isPhiNormal_def, isPhiNormal_def]
  exact existsUnique_congr fun φ ↦ isMonicPhi_congr_branch_of_even hn t₁ t₂ φ
/-- When all `n j` are even, `heinePhi t₀ μ n` is independent of the branch cut `t₀`. -/
theorem heinePhi_congr_branch_of_even {r : ℕ} {μ : Fin r → Measure Circle} {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (t₁ t₂ : ℝ) : heinePhi t₁ μ n = heinePhi t₂ μ n := by
  obtain ⟨L, hL⟩ := even_multiIndexNorm_of_even hn
  have hext : ∀ j s l, extMomentBlock t₁ μ n j s l = extMomentBlock t₂ μ n j s l := fun j s l ↦ by
    rw [extMomentBlock_apply, extMomentBlock_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [show -(multiIndexNorm n : ℤ) + 2 * (l : ℤ) = 2 * (-(L : ℤ) + (l : ℤ)) by omega,
      halfPow_two_mul, halfPow_two_mul, halfPow_even_sub_two_mul (hn j),
      halfPow_even_sub_two_mul (hn j)]
  have hM : momentMatrix t₁ μ n = momentMatrix t₂ μ n := by
    ext r' c'; rw [momentMatrix_apply, momentMatrix_apply, ← extMomentBlock_castSucc,
      ← extMomentBlock_castSucc, hext]
  funext z; rw [heinePhi_def, heinePhi_def, hM]; congr 2; ext row col
  refine Fin.lastCases ?_
    (fun _ ↦ by rw [heineMatrixPhi_castSucc, heineMatrixPhi_castSucc, hext]) row
  rw [heineMatrixPhi_last, heineMatrixPhi_last,
    show -(multiIndexNorm n : ℤ) + 2 * (col : ℤ) = 2 * (-(L : ℤ) + (col : ℤ)) by omega,
    halfPow_two_mul, halfPow_two_mul]
private lemma monicPhiAnsatz_cast (t₀ : ℝ) {N₁ N₂ : ℕ} (hN : N₁ = N₂) (c : Fin N₂ → ℂ) :
    monicPhiAnsatz t₀ N₂ c = monicPhiAnsatz t₀ N₁ (fun s ↦ c (Fin.cast hN s)) := by subst hN; rfl
private lemma halfSpanEval_cast (t₀ : ℝ) {s₁ s₂ : ℤ} (hs : s₁ = s₂) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (c : Fin d₂ → ℂ) : halfSpanEval t₀ s₂ c = halfSpanEval t₀ s₁ (fun s ↦ c (Fin.cast hd s)) := by
  subst hs; subst hd; rfl
/-- Characterization of `IsMonicPhi t₀ μ n (evalLaurent φ)` for an even multi-index `n`. -/
theorem isMonicPhi_evalLaurent_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (φ : LaurentPolynomial ℂ) : IsMonicPhi t₀ μ n (evalLaurent φ) ↔
      MemLaurentSpan (-((multiIndexNorm n / 2 : ℕ) : ℤ)) ((multiIndexNorm n / 2 : ℕ) : ℤ) φ ∧
        φ.coeff ((multiIndexNorm n / 2 : ℕ) : ℤ) = 1 ∧
        ∀ (j : Fin r) (k : ℤ), -((n j / 2 : ℕ) : ℤ) ≤ k → k ≤ ((n j / 2 : ℕ) : ℤ) - 1 →
          ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0 := by
  have hN := (multiIndexNorm_div_two_of_even hn).2
  have hj : ∀ j, 2 * (n j / 2) = n j := fun j ↦ by obtain ⟨m, hm⟩ := hn j; omega
  have hcast : (∃ c : Fin (multiIndexNorm n) → ℂ, evalLaurent φ = monicPhiAnsatz t₀ _ c) ↔
      ∃ c : Fin (2 * (multiIndexNorm n / 2)) → ℂ, evalLaurent φ = monicPhiAnsatz t₀ _ c := by
    rw [hN]
  rw [isMonicPhi_def, hcast,
    ← exists_evalLaurent_memLaurentSpan_coeff_eq_one_iff t₀ (multiIndexNorm n / 2) (evalLaurent φ)]
  refine ⟨fun ⟨⟨p, hp, hlead, hpφ⟩, horth⟩ ↦ ?_, fun ⟨hp, hlead, horth⟩ ↦ ⟨⟨φ, hp, hlead, rfl⟩, ?_⟩⟩
  · obtain rfl : p = φ := evalLaurent_injective hpφ; refine ⟨hp, hlead, fun j k hk1 hk2 ↦ ?_⟩
    let s : Fin (n j) := ⟨(k + ((n j / 2 : ℕ) : ℤ)).toNat, by have := hj j; omega⟩
    have hs : ((n j / 2 : ℕ) : ℤ) - (s : ℤ) = -k := by
      change ((n j / 2 : ℕ) : ℤ) - (((k + ((n j / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = -k; omega
    have hjs := horth j s; simp_rw [halfPow_even_sub_two_mul (hn j), hs] at hjs; exact hjs
  · intro j s; have hs_lt : (s : ℕ) < 2 * (n j / 2) := by have := hj j; omega
    simp_rw [halfPow_even_sub_two_mul (hn j),
      show ((n j / 2 : ℕ) : ℤ) - (s : ℤ) = -((s : ℤ) - ((n j / 2 : ℕ) : ℤ)) by omega]
    exact horth j ((s : ℤ) - ((n j / 2 : ℕ) : ℤ)) (by omega) (by omega)

/-! ### Section 2: Two-Point Asymptotic Vanishing and Even-Index Hermite–Padé Problem -/

private lemma eventually_off_circle_nhdsNE_zero : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ ‖z‖ ≠ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with z hz0 hz1
  exact ⟨hz0, (by simpa using hz1 : ‖z‖ < 1).ne⟩
private lemma eventually_off_circle_cobounded :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 ∧ ‖z‖ ≠ 1 :=
  (eventually_cobounded_le_norm (E := ℂ) 2).mono fun _ hz2 ↦
    ⟨norm_pos_iff.mp (by linarith), by linarith⟩

/-- If `evalLaurent p =O[𝓝[≠] 0] (z ↦ z ^ M)`, then `p.coeff k = 0` for every `k < M`. -/
theorem coeff_eq_zero_of_evalLaurent_isBigO_zero {p : LaurentPolynomial ℂ} {M : ℤ}
    (hO : evalLaurent p =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ M) {k : ℤ} (hk : k < M) : p.coeff k = 0 := by
  set N : ℕ := max k.natAbs (p.coeff.support.sup Int.natAbs)
  have hkN : k.natAbs ≤ N := le_max_left _ _
  have hmem : MemLaurentSpan (-(N : ℤ)) (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1) p := fun m hm ↦ by
    have : m.natAbs ≤ N := (Finset.le_sup hm).trans (le_max_right _ _); omega
  have heval := evalLaurent_ofHalfSpanCoeff 0 (-(N : ℤ))
    (fun s : Fin (2 * N + 1) ↦ p.coeff (-(N : ℤ) + (s : ℤ)))
  rw [ofHalfSpanCoeff_coeff_eq hmem] at heval
  have hO' : halfSpanEval 0 (2 * -(N : ℤ)) (fun s : Fin (2 * N + 1) ↦ p.coeff (-(N : ℤ) + (s : ℤ)))
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow 0 z (2 * M) := by
    simpa only [← heval, halfPow_two_mul] using hO
  let s : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
  have hs : -(N : ℤ) + (s : ℤ) = k := by
    change -(N : ℤ) + (((k + (N : ℤ)).toNat : ℕ) : ℤ) = k; omega
  simpa only [hs] using coeff_eq_zero_of_halfSpanEval_isBigO_zero hO' s (by omega)

/-- If `evalLaurent p =O[cobounded ℂ] (z ↦ z ^ M)`, then `p.coeff k = 0` for every `M < k`. -/
theorem coeff_eq_zero_of_evalLaurent_isBigO_cobounded {p : LaurentPolynomial ℂ} {M : ℤ}
    (hO : evalLaurent p =O[Bornology.cobounded ℂ] fun z ↦ z ^ M) {k : ℤ} (hk : M < k) :
    p.coeff k = 0 := by
  have hsharp : evalLaurent (laurentSharp p) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (-M) := by
    rw [← sharp_evalLaurent]; simpa only [halfPow_two_mul 0] using
      (isBigO_sharp_nhdsNE_zero_iff 0 (evalLaurent p) (2 * (-M))).mpr
        (by simpa only [show -(2 * -M) = 2 * M by ring, halfPow_two_mul 0] using hO)
  have h0 := coeff_eq_zero_of_evalLaurent_isBigO_zero hsharp (k := -k) (by omega)
  rwa [coeff_laurentSharp, neg_neg, map_eq_zero] at h0

/-- Two-point Liouville vanishing for Laurent polynomials. -/
theorem eq_zero_of_evalLaurent_isBigO_zero_and_cobounded {p : LaurentPolynomial ℂ} {M₀ M_inf : ℤ}
    (h0 : evalLaurent p =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ M₀)
    (hinf : evalLaurent p =O[Bornology.cobounded ℂ] fun z ↦ z ^ M_inf) (hM : M_inf < M₀) :
    p = 0 := by
  ext k; by_cases hk : k < M₀
  · exact coeff_eq_zero_of_evalLaurent_isBigO_zero h0 hk
  · exact coeff_eq_zero_of_evalLaurent_isBigO_cobounded hinf (by omega)

/-- Two complex Laurent polynomials agreeing at all `z ≠ 0` with `‖z‖ ≠ 1` are equal. -/
theorem evalLaurent_eq_of_eq_off_circle {p q : LaurentPolynomial ℂ}
    (h : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 → evalLaurent p z = evalLaurent q z) : p = q :=
  sub_eq_zero.mp (eq_zero_of_evalLaurent_isBigO_zero_and_cobounded (M₀ := 1) (M_inf := 0)
    ((Asymptotics.isBigO_congr (eventually_off_circle_nhdsNE_zero.mono fun _ hz ↦ by
      rw [evalLaurent_sub, h hz.1 hz.2, sub_self]) EventuallyEq.rfl).mpr (isBigO_zero _ _))
    ((Asymptotics.isBigO_congr (eventually_off_circle_cobounded.mono fun _ hz ↦ by
      rw [evalLaurent_sub, h hz.1 hz.2, sub_self]) EventuallyEq.rfl).mpr (isBigO_zero _ _))
    (by omega))

/-- Even-index two-point Type II Hermite–Padé problem on `LaurentPolynomial ℂ` (`n = 2 • ℓ`). -/
def IsLaurentTypeIIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (φ : LaurentPolynomial ℂ) (ψ : Fin r → LaurentPolynomial ℂ) : Prop :=
  MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φ ∧
    (∀ j, MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) (ψ j)) ∧
    (∀ j, (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ z ^ (ℓ j : ℤ))) ∧
    ∀ j, (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z)
      =O[Bornology.cobounded ℂ] (fun z ↦ z ^ (-((ℓ j : ℤ) + 1)))
theorem isLaurentTypeIIHermitePadeEven_def {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (φ : LaurentPolynomial ℂ) (ψ : Fin r → LaurentPolynomial ℂ) :
    IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ ↔
      MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φ ∧
        (∀ j, MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) (ψ j)) ∧
        (∀ j, (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ z ^ (ℓ j : ℤ))) ∧
        ∀ j, (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z)
          =O[Bornology.cobounded ℂ] (fun z ↦ z ^ (-((ℓ j : ℤ) + 1))) := Iff.rfl

/-- Function-level formulation of the even-index Type II Hermite–Padé problem on `ℂ → ℂ`. -/
def IsTypeIIHermitePadeEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, ∃ c : Fin (multiIndexNorm n + 1) → ℂ,
      ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
    ∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((n j : ℤ) + 2)))
theorem isTypeIIHermitePadeEven_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φ : ℂ → ℂ) (ψ : Fin r → ℂ → ℂ) :
    IsTypeIIHermitePadeEven t₀ μ n φ ψ ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φ = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, ∃ c : Fin (multiIndexNorm n + 1) → ℂ,
          ψ j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z (n j : ℤ))) ∧
        ∀ j, (fun z ↦ φ z * (μ j).herglotzTransform z + ψ j z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-((n j : ℤ) + 2))) := Iff.rfl

private lemma exists_halfSpanEval_even_iff (t₀ : ℝ) {N L : ℕ} (hNL : 2 * L = N)
    (p : LaurentPolynomial ℂ) :
    (∃ c : Fin (N + 1) → ℂ, evalLaurent p = halfSpanEval t₀ (-(N : ℤ)) c) ↔
      MemLaurentSpan (-(L : ℤ)) (L : ℤ) p := by
  subst hNL; rw [show -((2 * L : ℕ) : ℤ) = 2 * -(L : ℤ) by push_cast; ring,
    ← exists_evalLaurent_memLaurentSpan_iff t₀ (-(L : ℤ)) (2 * L + 1) (evalLaurent p),
    show -(L : ℤ) + ((2 * L + 1 : ℕ) : ℤ) - 1 = (L : ℤ) by omega]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ evalLaurent_injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

@[simp] theorem isLaurentTypeIIHermitePadeEven_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (ℓ : Fin r → ℕ) (φ : LaurentPolynomial ℂ) (ψ : Fin r → LaurentPolynomial ℂ) :
    IsTypeIIHermitePadeEven t₀ μ (2 * ℓ) (evalLaurent φ) (fun j ↦ evalLaurent (ψ j)) ↔
      IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ := by
  rw [show (2 * ℓ : Fin r → ℕ) = 2 • ℓ by simp]
  have hN : 2 * multiIndexNorm ℓ = multiIndexNorm (2 • ℓ) := (multiIndexNorm_smul 2 ℓ).symm
  rw [IsTypeIIHermitePadeEven, isLaurentTypeIIHermitePadeEven_def,
    exists_halfSpanEval_even_iff t₀ hN φ]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ exists_halfSpanEval_even_iff t₀ hN _)
    (and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)))
  · simp_rw [show ((2 • ℓ) j : ℤ) = 2 * (ℓ j : ℤ) by simp [Pi.smul_apply], halfPow_two_mul]
  · simp_rw [show -(((2 • ℓ) j : ℤ) + 2) = 2 * -((ℓ j : ℤ) + 1) by simp [Pi.smul_apply]; ring,
      halfPow_two_mul]

/-- Every function-level solution of `IsTypeIIHermitePadeEven` for even `n` comes via
`evalLaurent` from Laurent polynomials solving `IsLaurentTypeIIHermitePadeEven`. -/
theorem exists_laurent_of_isTypeIIHermitePadeEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    {n : Fin r → ℕ} (hn : ∀ j, Even (n j)) {φf : ℂ → ℂ} {ψf : Fin r → ℂ → ℂ}
    (h : IsTypeIIHermitePadeEven t₀ μ n φf ψf) :
    ∃ (φ : LaurentPolynomial ℂ) (ψ : Fin r → LaurentPolynomial ℂ), evalLaurent φ = φf ∧
      (∀ j, evalLaurent (ψ j) = ψf j) ∧ IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2) φ ψ := by
  let ℓ : Fin r → ℕ := fun j ↦ n j / 2
  have hn_eq : n = 2 • ℓ := funext fun j ↦ by
    obtain ⟨k, hk⟩ := hn j; simp only [ℓ, Pi.smul_apply, smul_eq_mul]; omega
  rw [hn_eq] at h; have hN : 2 * multiIndexNorm ℓ + 1 = multiIndexNorm (2 • ℓ) + 1 := by
    rw [multiIndexNorm_smul]
  have hneg : 2 * -(multiIndexNorm ℓ : ℤ) = -(multiIndexNorm (2 • ℓ) : ℤ) := by
    rw [multiIndexNorm_smul]; push_cast; ring
  let φ := ofHalfSpanCoeff (-(multiIndexNorm ℓ : ℤ)) (fun s ↦ h.1.choose (Fin.cast hN s))
  let ψ := fun j ↦ ofHalfSpanCoeff (-(multiIndexNorm ℓ : ℤ))
    (fun s ↦ (h.2.1 j).choose (Fin.cast hN s))
  have hφ : evalLaurent φ = φf := by
    rw [evalLaurent_ofHalfSpanCoeff t₀, ← halfSpanEval_cast t₀ hneg hN, ← h.1.choose_spec]
  have hψ : ∀ j, evalLaurent (ψ j) = ψf j := fun j ↦ by
    rw [evalLaurent_ofHalfSpanCoeff t₀, ← halfSpanEval_cast t₀ hneg hN, ← (h.2.1 j).choose_spec]
  exact ⟨φ, ψ, hφ, hψ, (isLaurentTypeIIHermitePadeEven_iff t₀ μ ℓ φ ψ).mp
    (by rwa [show (2 * ℓ : Fin r → ℕ) = 2 • ℓ by simp, hφ, funext hψ])⟩

/-! ### Section 3: Second-Kind Laurent Polynomials, Orthogonality Equivalence, and Constant Term -/

/-- Algebraic second-kind Laurent polynomial representing
`∫ ((w + z) / (w - z)) (φ(w) - φ(z)) dμ(w) + ∫ φ(w) dμ(w)`. -/
def secondKindEvenPoly (μ : Measure Circle) (φ : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  caratheodoryDivDiffPoly μ (fun _ ↦ 1) φ + C (∫ w : Circle, evalLaurent φ (w : ℂ) ∂μ)
theorem secondKindEvenPoly_def (μ : Measure Circle) (φ : LaurentPolynomial ℂ) :
    secondKindEvenPoly μ φ =
      caratheodoryDivDiffPoly μ (fun _ ↦ 1) φ + C (∫ w : Circle, evalLaurent φ (w : ℂ) ∂μ) := rfl
@[simp, grind =] theorem secondKindEvenPoly_zero (μ : Measure Circle) :
    secondKindEvenPoly μ 0 = 0 := by simp [secondKindEvenPoly]

/-- Span preservation of `secondKindEvenPoly` on `[-L, L]`. -/
theorem memLaurentSpan_secondKindEvenPoly (μ : Measure Circle) {L : ℕ} {φ : LaurentPolynomial ℂ}
    (hφ : MemLaurentSpan (-(L : ℤ)) (L : ℤ) φ) :
    MemLaurentSpan (-(L : ℤ)) (L : ℤ) (secondKindEvenPoly μ φ) :=
  memLaurentSpan_add (memLaurentSpan_caratheodoryDivDiffPoly μ (fun _ ↦ 1) (by omega) (by omega) hφ)
    (memLaurentSpan_C (by omega) (by omega) _)

/-- Off-circle Carathéodory integral formula for `evalLaurent (secondKindEvenPoly μ φ) z`. -/
theorem evalLaurent_secondKindEvenPoly (μ : Measure Circle) [IsFiniteMeasure μ]
    (φ : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent (secondKindEvenPoly μ φ) z =
      (∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * (evalLaurent φ (w : ℂ) - evalLaurent φ z) ∂μ) +
        ∫ w : Circle, evalLaurent φ (w : ℂ) ∂μ := by
  rw [secondKindEvenPoly_def, evalLaurent_add, evalLaurent_C,
    evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) φ hz0 hzw]; simp only [mul_one]

/-- Off-circle identity `φ(z) F(z) + secondKindEvenPoly μ φ (z) = weightedHerglotz μ φ z + ∫ φ`. -/
theorem evalLaurent_mul_herglotzTransform_add_secondKindEvenPoly (μ : Measure Circle)
    [IsFiniteMeasure μ] (φ : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent φ z * μ.herglotzTransform z + evalLaurent (secondKindEvenPoly μ φ) z =
      weightedHerglotz μ (fun w ↦ evalLaurent φ (w : ℂ)) z +
        ∫ w : Circle, evalLaurent φ (w : ℂ) ∂μ := by
  rw [secondKindEvenPoly_def, evalLaurent_add, evalLaurent_C,
    evalLaurent_caratheodoryDivDiffPoly_eq_sub (integrable_const (1 : ℂ)) φ hz0 hzw,
    weightedHerglotz_one]; simp only [mul_one]; ring

private def herglotzTruncZero (μ : Measure Circle) (g : Circle → ℂ) (N : ℕ) : LaurentPolynomial ℂ :=
  C (∫ w, g w ∂μ) +
    ∑ m ∈ range N, C (2 * ∫ w, g w * (w : ℂ) ^ (-((m : ℤ) + 1)) ∂μ) * T ((m : ℤ) + 1)
private def herglotzTruncInf (μ : Measure Circle) (g : Circle → ℂ) (N : ℕ) : LaurentPolynomial ℂ :=
  C (-(∫ w, g w ∂μ)) -
    ∑ m ∈ range N, C (2 * ∫ w, g w * (w : ℂ) ^ ((m : ℤ) + 1) ∂μ) * T (-((m : ℤ) + 1))
private lemma weightedHerglotz_sub_truncZero_isBigO {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHerglotz μ g z - evalLaurent (herglotzTruncZero μ g N) z)
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ ((N + 1 : ℕ) : ℤ) := by
  refine (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ ?_)
    (Filter.Eventually.of_forall fun z ↦ zpow_natCast z (N + 1))).mp
    (weightedHerglotz_sub_sum_isBigO_nhdsNE_zero hg N)
  simp only [herglotzTruncZero, evalLaurent_add, evalLaurent_C, evalLaurent_finsetSum,
    evalLaurent_C_mul_T, mul_sum]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]; ring
private lemma weightedHerglotz_sub_truncInf_isBigO {μ : Measure Circle} {g : Circle → ℂ}
    (hg : Integrable g μ) (N : ℕ) :
    (fun z ↦ weightedHerglotz μ g z - evalLaurent (herglotzTruncInf μ g N) z)
      =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-((N : ℤ) + 1)) := by
  refine (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl).mp
    (weightedHerglotz_sub_sum_isBigO_cobounded hg N)
  simp only [herglotzTruncInf, evalLaurent_sub, evalLaurent_C, evalLaurent_finsetSum,
    evalLaurent_C_mul_T, mul_sum]; congr 1; rw [sub_eq_add_neg, sub_eq_add_neg]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Converse direction of the even-index Hermite–Padé orthogonality characterization. -/
theorem isLaurentTypeIIHermitePadeEven_of_orthog {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) {φ : LaurentPolynomial ℂ}
    (hφ : MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φ)
    (horth : ∀ (j : Fin r) (k : ℤ), -(ℓ j : ℤ) ≤ k → k ≤ (ℓ j : ℤ) - 1 →
      ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0) :
    IsLaurentTypeIIHermitePadeEven μ ℓ φ (fun j ↦ secondKindEvenPoly (μ j) φ) := by
  refine ⟨hφ, fun j ↦ memLaurentSpan_secondKindEvenPoly (μ j) hφ, fun j ↦ ?_, fun j ↦ ?_⟩
  · set g : Circle → ℂ := fun w ↦ evalLaurent φ (w : ℂ)
    have hg : Integrable g (μ j) := integrable_evalLaurent_circle φ (μ j)
    rw [Asymptotics.isBigO_congr (eventually_off_circle_nhdsNE_zero.mono fun _ hz ↦
      evalLaurent_mul_herglotzTransform_add_secondKindEvenPoly (μ j) φ hz.1 hz.2) EventuallyEq.rfl]
    rcases Nat.eq_zero_or_pos (ℓ j) with h0 | hpos
    · rw [h0, Int.ofNat_zero]
      have hrem := (weightedHerglotz_sub_truncZero_isBigO hg 0).trans
        (isBigO_zpow_nhdsNE_zero (k₁ := 0) (k₂ := 1) (by omega))
      have hconst : (fun _ : ℂ ↦ 2 * ∫ w, g w ∂(μ j)) =O[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ z ^ (0 : ℤ) :=
        by simpa only [zpow_zero] using
            Asymptotics.isBigO_const_const (2 * ∫ w, g w ∂(μ j)) one_ne_zero (𝓝[≠] (0 : ℂ))
      exact (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by
        simp [herglotzTruncZero, g]; ring) EventuallyEq.rfl).mp (hrem.add hconst)
    · have h0_int : ∫ w, g w ∂(μ j) = 0 := by simpa [g] using horth j 0 (by omega) (by omega)
      have htrunc : herglotzTruncZero (μ j) g (ℓ j - 1) = 0 := by
        simp only [herglotzTruncZero, h0_int, map_zero, zero_add]
        exact Finset.sum_eq_zero fun m hm ↦ by have := mem_range.mp hm; rw [horth j ((m : ℤ) + 1)
          (by omega) (by omega), mul_zero, map_zero, zero_mul]
      have hrem := weightedHerglotz_sub_truncZero_isBigO hg (ℓ j - 1)
      rw [htrunc, show ((ℓ j - 1 + 1 : ℕ) : ℤ) = (ℓ j : ℤ) by omega] at hrem
      exact (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by
        simp [g, h0_int, evalLaurent_zero]) EventuallyEq.rfl).mp hrem
  · set g : Circle → ℂ := fun w ↦ evalLaurent φ (w : ℂ)
    have hg : Integrable g (μ j) := integrable_evalLaurent_circle φ (μ j)
    rw [Asymptotics.isBigO_congr (eventually_off_circle_cobounded.mono fun _ hz ↦
      evalLaurent_mul_herglotzTransform_add_secondKindEvenPoly (μ j) φ hz.1 hz.2) EventuallyEq.rfl]
    have htrunc : herglotzTruncInf (μ j) g (ℓ j) = C (-(∫ w, g w ∂(μ j))) := by
      simp only [herglotzTruncInf, sub_eq_self]; exact Finset.sum_eq_zero fun m hm ↦ by
        have := mem_range.mp hm; rw [show (m : ℤ) + 1 = -(-((m : ℤ) + 1)) by ring,
          horth j (-((m : ℤ) + 1)) (by omega) (by omega), mul_zero, map_zero, zero_mul]
    have hrem := weightedHerglotz_sub_truncInf_isBigO hg (ℓ j); rw [htrunc] at hrem
    exact (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by
      rw [evalLaurent_C]; ring) EventuallyEq.rfl).mp hrem
private lemma coeff_sum_C_mul_T {L : ℕ} (a : ℕ → ℂ) (e : ℕ → ℤ) (k : ℤ) :
    (∑ m ∈ range L, C (a m) * T (e m)).coeff k = ∑ m ∈ range L, if e m = k then a m else 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
/-- Forward direction of the even-index Hermite–Padé orthogonality characterization. -/
theorem orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} {φ : LaurentPolynomial ℂ}
    {ψ : Fin r → LaurentPolynomial ℂ} (hHP : IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ) :
    (∀ (j : Fin r) (k : ℤ), -(ℓ j : ℤ) ≤ k → k ≤ (ℓ j : ℤ) - 1 →
      ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0) ∧
      ∀ j : Fin r, ψ j = secondKindEvenPoly (μ j) φ := by
  obtain ⟨hφ, _, hO0, hOinf⟩ := hHP
  have horth : ∀ (j : Fin r) (k : ℤ), -(ℓ j : ℤ) ≤ k → k ≤ (ℓ j : ℤ) - 1 →
      ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0 := by
    intro j k hk_lo hk_hi; set L : ℕ := multiIndexNorm ℓ
    have hℓL : ℓ j ≤ L := le_multiIndexNorm ℓ j
    set g : Circle → ℂ := fun w ↦ evalLaurent φ (w : ℂ)
    have hg : Integrable g (μ j) := integrable_evalLaurent_circle φ (μ j)
    set q : LaurentPolynomial ℂ := ψ j - caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) φ
    have hq_id : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≠ 1 →
        evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z =
          weightedHerglotz (μ j) g z + evalLaurent q z := fun hz0 hzw ↦ by
      rw [evalLaurent_sub,
        evalLaurent_caratheodoryDivDiffPoly_eq_sub (integrable_const (1 : ℂ)) φ hz0 hzw,
        weightedHerglotz_one]; simp only [g, mul_one]; ring
    set P₀ := herglotzTruncZero (μ j) g L; set P_inf := herglotzTruncInf (μ j) g L
    have hP₀_O : evalLaurent (P₀ + q) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (ℓ j : ℤ) :=
      (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by
        rw [evalLaurent_add]; ring) EventuallyEq.rfl).mp
        (((Asymptotics.isBigO_congr (eventually_off_circle_nhdsNE_zero.mono fun _ hz ↦
          hq_id hz.1 hz.2) EventuallyEq.rfl).mp (hO0 j)).sub
          ((weightedHerglotz_sub_truncZero_isBigO hg L).trans (isBigO_zpow_nhdsNE_zero (by omega))))
    have hPinf_O : evalLaurent (P_inf + q) =O[Bornology.cobounded ℂ]
        fun z ↦ z ^ (-((ℓ j : ℤ) + 1)) :=
      (Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by
        rw [evalLaurent_add]; ring) EventuallyEq.rfl).mp
        (((Asymptotics.isBigO_congr (eventually_off_circle_cobounded.mono fun _ hz ↦
          hq_id hz.1 hz.2) EventuallyEq.rfl).mp (hOinf j)).sub
          ((weightedHerglotz_sub_truncInf_isBigO hg L).trans (isBigO_zpow_cobounded (by omega))))
    have hc0 := coeff_eq_zero_of_evalLaurent_isBigO_zero hP₀_O (k := k) (by omega)
    have hcinf := coeff_eq_zero_of_evalLaurent_isBigO_cobounded hPinf_O (k := k) (by omega)
    have hP_eq : P₀.coeff k = P_inf.coeff k := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hc0 hcinf
      linear_combination hc0 - hcinf
    simp only [P₀, P_inf, herglotzTruncZero, herglotzTruncInf, sub_eq_add_neg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, C_apply, coeff_sum_C_mul_T] at hP_eq
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega,
        Finset.sum_eq_single (-k - 1).toNat (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
          (hne (by omega)).elim) (fun hm ↦ (hm (mem_range.mpr (by omega))).elim),
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at hP_eq
      simp only [zero_add, eq_comm (a := (0 : ℂ)), neg_eq_zero, mul_eq_zero, two_ne_zero,
        false_or, g] at hP_eq
      rwa [show ((((-k - 1).toNat : ℕ) : ℤ) + 1) = -k by omega] at hP_eq
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega,
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega] at hP_eq
      have h2 : (2 : ℂ) * ∫ w, g w ∂(μ j) = 0 := by linear_combination hP_eq
      simpa [g] using (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
        Finset.sum_eq_single (k - 1).toNat (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
          (hne (by omega)).elim) (fun hm ↦ (hm (mem_range.mpr (by omega))).elim),
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega] at hP_eq
      simp only [zero_add, neg_zero, add_zero, mul_eq_zero, two_ne_zero, false_or, g] at hP_eq
      rwa [show -((((k - 1).toNat : ℕ) : ℤ) + 1) = -k by omega] at hP_eq
  have hHP2 := isLaurentTypeIIHermitePadeEven_of_orthog μ ℓ hφ horth
  exact ⟨horth, fun j ↦ sub_eq_zero.mp (eq_zero_of_evalLaurent_isBigO_zero_and_cobounded
    ((Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by rw [evalLaurent_sub]; ring)
      EventuallyEq.rfl).mp ((hO0 j).sub (hHP2.2.2.1 j)))
    ((Asymptotics.isBigO_congr (Filter.Eventually.of_forall fun z ↦ by rw [evalLaurent_sub]; ring)
      EventuallyEq.rfl).mp ((hOinf j).sub (hHP2.2.2.2 j))) (by omega))⟩

/-- Equivalence between `IsLaurentTypeIIHermitePadeEven` and Laurent multiple orthogonality. -/
theorem laurentTypeIIHermitePadeEven_iff {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (φ : LaurentPolynomial ℂ)
    (ψ : Fin r → LaurentPolynomial ℂ) : IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ ↔
      MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φ ∧
        (∀ (j : Fin r) (k : ℤ), -(ℓ j : ℤ) ≤ k → k ≤ (ℓ j : ℤ) - 1 →
          ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = secondKindEvenPoly (μ j) φ :=
  ⟨fun hHP ↦ ⟨hHP.1, orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven μ hHP⟩,
   fun ⟨hφ, horth, hψ⟩ ↦ funext hψ ▸ isLaurentTypeIIHermitePadeEven_of_orthog μ ℓ hφ horth⟩

/-- Off-circle integral formula for any second-kind component `ψ j` of a solution. -/
theorem psi_eval_eq_of_isLaurentTypeIIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} {φ : LaurentPolynomial ℂ}
    {ψ : Fin r → LaurentPolynomial ℂ} (hHP : IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ)
    (j : Fin r) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) : evalLaurent (ψ j) z =
      (∫ w : Circle, ((w : ℂ) + z) / ((w : ℂ) - z) * (evalLaurent φ (w : ℂ) - evalLaurent φ z)
        ∂(μ j)) + ∫ w : Circle, evalLaurent φ (w : ℂ) ∂(μ j) :=
  (orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven μ hHP).2 j ▸
    evalLaurent_secondKindEvenPoly (μ j) φ hz0 hzw

/-- Even multi-index `n : Fin r → ℕ` version of the Hermite–Padé orthogonality characterization. -/
theorem laurentTypeIIHermitePadeEven_even_iff {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn : ∀ j, Even (n j))
    (φ : LaurentPolynomial ℂ) (ψ : Fin r → LaurentPolynomial ℂ) :
    IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2) φ ψ ↔
      MemLaurentSpan (-((multiIndexNorm n / 2 : ℕ) : ℤ)) ((multiIndexNorm n / 2 : ℕ) : ℤ) φ ∧
        (∀ (j : Fin r) (k : ℤ), -((n j / 2 : ℕ) : ℤ) ≤ k → k ≤ ((n j / 2 : ℕ) : ℤ) - 1 →
          ∫ z : Circle, evalLaurent φ (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψ j = secondKindEvenPoly (μ j) φ := by
  rw [laurentTypeIIHermitePadeEven_iff, (multiIndexNorm_div_two_of_even hn).1]

/-- When `0 < ℓ j`, `∫ φ(w) dμ_j(w) = 0` and `secondKindEvenPoly` reduces to
`caratheodoryDivDiffPoly`. -/
theorem integral_eq_zero_of_isLaurentTypeIIHermitePadeEven_pos {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} {φ : LaurentPolynomial ℂ}
    {ψ : Fin r → LaurentPolynomial ℂ} (hHP : IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ) {j : Fin r}
    (hpos : 0 < ℓ j) : (∫ w : Circle, evalLaurent φ (w : ℂ) ∂(μ j) = 0) ∧
      secondKindEvenPoly (μ j) φ = caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) φ ∧
      ψ j = caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) φ := by
  obtain ⟨horth, hψ⟩ := orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven μ hHP
  have hint : ∫ w : Circle, evalLaurent φ (w : ℂ) ∂(μ j) = 0 := by
    simpa using horth j 0 (by omega) (by omega)
  have hsec : secondKindEvenPoly (μ j) φ = caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) φ := by
    rw [secondKindEvenPoly_def, hint, map_zero, add_zero]
  exact ⟨hint, hsec, (hψ j).trans hsec⟩

/-- Probability-measure example at `ℓ = 0` solving `IsLaurentTypeIIHermitePadeEven` with
`∫ φ dμ_0 = 1 ≠ 0`. -/
theorem remark_secondKindEven_const_term_nonzero_at_zero :
    let μ := singleMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1))
    (∀ j, IsProbabilityMeasure (μ j)) ∧ (∀ j, (μ j).support.Infinite) ∧
      IsLaurentTypeIIHermitePadeEven μ 0 1 (fun j ↦ secondKindEvenPoly (μ j) 1) ∧
      (∫ w : Circle, evalLaurent (1 : LaurentPolynomial ℂ) (w : ℂ) ∂(μ 0)) = 1 ∧
      (∫ w : Circle, evalLaurent (1 : LaurentPolynomial ℂ) (w : ℂ) ∂(μ 0)) ≠ 0 := by
  let μ := singleMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1))
  obtain ⟨hprob, _, hinf, _⟩ := prop_typeI_zero_counterexample 0
  have hprob0 : IsProbabilityMeasure (μ 0) := hprob 0
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j ↦ by have := hprob j; infer_instance
  have hspan : MemLaurentSpan (-(multiIndexNorm (0 : Fin 1 → ℕ) : ℤ))
      (multiIndexNorm (0 : Fin 1 → ℕ) : ℤ) 1 := by
    simpa [multiIndexNorm_zero] using memLaurentSpan_C (a := 0) (b := 0) (le_refl 0) (le_refl 0) 1
  have hHP := isLaurentTypeIIHermitePadeEven_of_orthog μ 0 hspan fun _ _ hk1 hk2 ↦ by
    simp only [Pi.zero_apply] at hk1 hk2; omega
  have hint : (∫ w : Circle, evalLaurent (1 : LaurentPolynomial ℂ) (w : ℂ) ∂(μ 0)) = 1 := by simp
  exact ⟨hprob, hinf, hHP, hint, hint ▸ one_ne_zero⟩

/-! ### Section 4: Normality Characterization, Literal-Degree Erratum, and `r = 1` Reduction -/

/-- For an even multi-index `n`, `IsMonicPhi t₀ μ n (evalLaurent φ)` holds iff `φ` has unit
`z^{|n|/2}`-coefficient and solves `IsLaurentTypeIIHermitePadeEven` for `fun j ↦ n j / 2`. -/
theorem isMonicPhi_evalLaurent_iff_laurentTypeIIHermitePadeEven (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (φ : LaurentPolynomial ℂ) : IsMonicPhi t₀ μ n (evalLaurent φ) ↔
      φ.coeff ((multiIndexNorm n / 2 : ℕ) : ℤ) = 1 ∧
        ∃ ψ, IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2) φ ψ := by
  rw [isMonicPhi_evalLaurent_iff t₀ μ hn φ]
  refine ⟨fun ⟨hspan, hlead, horth⟩ ↦ ?_, fun ⟨hlead, ⟨ψ, hHP⟩⟩ ↦ ?_⟩
  · rw [← (multiIndexNorm_div_two_of_even hn).1] at hspan
    exact ⟨hlead, ⟨_, isLaurentTypeIIHermitePadeEven_of_orthog μ _ hspan horth⟩⟩
  · obtain ⟨hspan, horth, _⟩ := (laurentTypeIIHermitePadeEven_even_iff μ hn φ ψ).mp hHP
    exact ⟨hspan, hlead, horth⟩

/-- For an even multi-index `n`, unique monic solvability (`φ.coeff (|n|/2) = 1`) of
`IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2)` is equivalent to `IsPhiNormal t₀ μ n`. -/
theorem existsUnique_monic_laurentTypeIIHermitePadeEven_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) :
    (∃! φ : LaurentPolynomial ℂ, φ.coeff ((multiIndexNorm n / 2 : ℕ) : ℤ) = 1 ∧
      ∃ ψ, IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2) φ ψ) ↔ IsPhiNormal t₀ μ n := by
  simp_rw [← isMonicPhi_evalLaurent_iff_laurentTypeIIHermitePadeEven t₀ μ hn, isPhiNormal_def]
  have hN := (multiIndexNorm_div_two_of_even hn).2
  have hex_p : ∀ φf : ℂ → ℂ, IsMonicPhi t₀ μ n φf → ∃ p : LaurentPolynomial ℂ, evalLaurent p = φf :=
    fun φf ⟨⟨c, hc⟩, _⟩ ↦ by
      obtain ⟨p, _, _, hp⟩ := (exists_evalLaurent_memLaurentSpan_coeff_eq_one_iff t₀
        (multiIndexNorm n / 2) φf).mpr ⟨fun s ↦ c (Fin.cast hN s),
          hc.trans (monicPhiAnsatz_cast t₀ hN c)⟩
      exact ⟨p, hp⟩
  refine ⟨fun ⟨φ, hφ, huniq⟩ ↦ ⟨evalLaurent φ, hφ, fun φf hφf ↦ ?_⟩, fun ⟨φf, hφf, huniq⟩ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hex_p φf hφf; rw [huniq p hφf]
  · obtain ⟨φ, rfl⟩ := hex_p φf hφf
    exact ⟨φ, hφf, fun p hp ↦ evalLaurent_injective ((huniq _ hp).trans (huniq _ hφf).symm)⟩
/-- Half-index `n = 2 • ℓ` formulation of the even-index Hermite–Padé normality equivalence. -/
theorem existsUnique_monic_laurentTypeIIHermitePadeEven_smul_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) :
    (∃! φ : LaurentPolynomial ℂ, φ.coeff (multiIndexNorm ℓ : ℤ) = 1 ∧
      ∃ ψ, IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ) ↔ IsPhiNormal t₀ μ (2 • ℓ) := by
  have hn : ∀ j, Even ((2 • ℓ) j) := fun j ↦ ⟨ℓ j, by simp [Pi.smul_apply]; ring⟩
  simpa only [show (fun j ↦ (2 • ℓ) j / 2) = ℓ from funext fun j ↦ by simp [Pi.smul_apply],
    show multiIndexNorm (2 • ℓ) / 2 = multiIndexNorm ℓ by rw [multiIndexNorm_smul]; omega] using
    existsUnique_monic_laurentTypeIIHermitePadeEven_iff_isPhiNormal t₀ μ hn
/-- When `n` is even and `φ`-normal, any monic solution `φ` satisfies
`IsMonicPhi t₀ μ n (evalLaurent φ)` and `evalLaurent φ = heinePhi t₀ μ n`. -/
theorem evalLaurent_eq_heinePhi_of_isLaurentTypeIIHermitePadeEven (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (hN : IsPhiNormal t₀ μ n) {φ : LaurentPolynomial ℂ}
    {ψ : Fin r → LaurentPolynomial ℂ} (hlead : φ.coeff ((multiIndexNorm n / 2 : ℕ) : ℤ) = 1)
    (hHP : IsLaurentTypeIIHermitePadeEven μ (fun j ↦ n j / 2) φ ψ) :
    IsMonicPhi t₀ μ n (evalLaurent φ) ∧ evalLaurent φ = heinePhi t₀ μ n := by
  have hM := (isMonicPhi_evalLaurent_iff_laurentTypeIIHermitePadeEven t₀ μ hn φ).mpr ⟨hlead, ψ, hHP⟩
  exact ⟨hM, eq_heinePhi_of_isMonicPhi t₀ μ (det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hN) hM⟩
/-- Infinite-support probability-measure counterexample to the literal `z^{|n|}`-coefficient
normalization at `n = singleIndex 2` (`ℓ = singleIndex 1`). -/
theorem cor_HPvsMLOPUC_literal_coeff_counterexample :
    let μ := singleMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1))
    let n := singleIndex 2; let ℓ := singleIndex 1
    (∀ j, IsProbabilityMeasure (μ j)) ∧ (∀ j, (μ j).support.Infinite) ∧ (∀ j, Even (n j)) ∧
      IsPhiNormal 0 μ n ∧ ¬ ∃ (φ : LaurentPolynomial ℂ) (ψ : Fin 1 → LaurentPolynomial ℂ),
        φ.coeff (multiIndexNorm n : ℤ) = 1 ∧ IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ := by
  obtain ⟨hprob, _, hinf, _⟩ := prop_typeI_zero_counterexample 0
  have hprob0 : IsProbabilityMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1)) := hprob 0
  refine ⟨hprob, hinf, fun _ ↦ ⟨1, rfl⟩, isPhiNormal_singleMeasure (hinf 0) 0 2, ?_⟩
  rintro ⟨φ, _, hc, hHP⟩
  have hspan : MemLaurentSpan (-1) 1 φ := by simpa [multiIndexNorm_singleIndex] using hHP.1
  rw [multiIndexNorm_singleIndex, Nat.cast_ofNat,
    (memLaurentSpan_iff_coeff_eq_zero (-1) 1 φ).mp hspan 2 (Or.inr (by omega))] at hc
  exact zero_ne_one hc
/-- Explicit single-measure monic first-kind Laurent polynomial `z^{-ℓ} Φ_{2ℓ}(z)`. -/
def oneMeasureEvenLaurentPhi (μ : Measure Circle) (ℓ : ℕ) : LaurentPolynomial ℂ :=
  T (ℓ : ℤ) + ofHalfSpanCoeff (-(ℓ : ℤ))
    (fun s : Fin (2 * ℓ) ↦ (Polynomial.opucPhi μ (2 * ℓ)).coeff (s : ℕ))
theorem oneMeasureEvenLaurentPhi_def (μ : Measure Circle) (ℓ : ℕ) :
    oneMeasureEvenLaurentPhi μ ℓ = T (ℓ : ℤ) + ofHalfSpanCoeff (-(ℓ : ℤ))
      (fun s : Fin (2 * ℓ) ↦ (Polynomial.opucPhi μ (2 * ℓ)).coeff (s : ℕ)) := rfl
/-- Pointwise evaluation of `oneMeasureEvenLaurentPhi` equals `oneMeasurePhi t₀ μ (2 * ℓ)`. -/
theorem evalLaurent_oneMeasureEvenLaurentPhi (t₀ : ℝ) (μ : Measure Circle) (ℓ : ℕ) :
    evalLaurent (oneMeasureEvenLaurentPhi μ ℓ) = oneMeasurePhi t₀ μ (2 * ℓ) := by
  funext z; rw [oneMeasureEvenLaurentPhi_def, evalLaurent_add, evalLaurent_T,
    evalLaurent_ofHalfSpanCoeff t₀, oneMeasurePhi_def, monicPhiAnsatz_def,
    show ((2 * ℓ : ℕ) : ℤ) = 2 * (ℓ : ℤ) by push_cast; ring, halfPow_two_mul, mul_neg]
/-- Single-measure reduction (`r = 1`) of the even-index Type II Hermite–Padé problem to classical
orthogonal polynomials on the unit circle `z^{-ℓ} Φ_{2ℓ}(z)`. -/
theorem singleMeasure_laurentTypeIIHermitePadeEven {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (ℓ : ℕ) :
    (∃! φ : LaurentPolynomial ℂ, φ.coeff (ℓ : ℤ) = 1 ∧
      ∃ ψ, IsLaurentTypeIIHermitePadeEven (singleMeasure μ) (singleIndex ℓ) φ ψ) ∧
      (oneMeasureEvenLaurentPhi μ ℓ).coeff (ℓ : ℤ) = 1 ∧
      IsLaurentTypeIIHermitePadeEven (singleMeasure μ) (singleIndex ℓ)
        (oneMeasureEvenLaurentPhi μ ℓ)
        (fun _ ↦ secondKindEvenPoly μ (oneMeasureEvenLaurentPhi μ ℓ)) ∧
      ∀ {φ : LaurentPolynomial ℂ} {ψ : Fin 1 → LaurentPolynomial ℂ}, φ.coeff (ℓ : ℤ) = 1 →
        IsLaurentTypeIIHermitePadeEven (singleMeasure μ) (singleIndex ℓ) φ ψ →
        φ = oneMeasureEvenLaurentPhi μ ℓ ∧ evalLaurent φ = oneMeasurePhi t₀ μ (2 * ℓ) ∧
          (∀ {z : ℂ}, z ≠ 0 →
            evalLaurent φ z = z ^ (-(ℓ : ℤ)) * (Polynomial.opucPhi μ (2 * ℓ)).eval z) ∧
          ∀ j : Fin 1, ψ j = secondKindEvenPoly μ (oneMeasureEvenLaurentPhi μ ℓ) := by
  have h2ℓ : (2 • singleIndex ℓ : Fin 1 → ℕ) = singleIndex (2 * ℓ) :=
    funext fun _ ↦ by simp [Pi.smul_apply]
  have hex : ∃! φ : LaurentPolynomial ℂ, φ.coeff (ℓ : ℤ) = 1 ∧
      ∃ ψ, IsLaurentTypeIIHermitePadeEven (singleMeasure μ) (singleIndex ℓ) φ ψ := by
    simpa only [multiIndexNorm_singleIndex] using
      (existsUnique_monic_laurentTypeIIHermitePadeEven_smul_iff_isPhiNormal t₀
        (singleMeasure μ) (singleIndex ℓ)).mpr (h2ℓ ▸ isPhiNormal_singleMeasure hsupp t₀ (2 * ℓ))
  have hn_even : ∀ j : Fin 1, Even (singleIndex (2 * ℓ) j) := fun _ ↦ ⟨ℓ, by simp; ring⟩
  obtain ⟨hlead_one, ⟨ψ₀, hHP₀⟩⟩ := (isMonicPhi_evalLaurent_iff_laurentTypeIIHermitePadeEven t₀
    (singleMeasure μ) hn_even (oneMeasureEvenLaurentPhi μ ℓ)).mp
      (evalLaurent_oneMeasureEvenLaurentPhi t₀ μ ℓ ▸
        isMonicPhi_singleMeasure_oneMeasurePhi hsupp t₀ (2 * ℓ))
  rw [multiIndexNorm_singleIndex, show 2 * ℓ / 2 = ℓ by omega] at hlead_one
  rw [show (fun j : Fin 1 ↦ singleIndex (2 * ℓ) j / 2) = singleIndex ℓ from
    funext fun _ ↦ by simp] at hHP₀
  have hHP_one : IsLaurentTypeIIHermitePadeEven (singleMeasure μ) (singleIndex ℓ)
      (oneMeasureEvenLaurentPhi μ ℓ)
      (fun _ ↦ secondKindEvenPoly μ (oneMeasureEvenLaurentPhi μ ℓ)) := by
    convert hHP₀ using 1; funext j
    exact ((orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven (singleMeasure μ) hHP₀).2 j).symm
  refine ⟨hex, hlead_one, hHP_one, fun {φ ψ} hlead hHP ↦ ?_⟩; obtain ⟨_, _, huniq⟩ := hex
  obtain rfl : φ = oneMeasureEvenLaurentPhi μ ℓ := (huniq φ ⟨hlead, ψ, hHP⟩).trans
    (huniq (oneMeasureEvenLaurentPhi μ ℓ) ⟨hlead_one, _, hHP_one⟩).symm
  refine ⟨rfl, evalLaurent_oneMeasureEvenLaurentPhi t₀ μ ℓ, fun {z} hz ↦ ?_, fun j ↦
    (orthog_and_psi_eq_of_isLaurentTypeIIHermitePadeEven (singleMeasure μ) hHP).2 j⟩
  rw [evalLaurent_oneMeasureEvenLaurentPhi t₀ μ ℓ, oneMeasurePhi_apply_of_ne_zero t₀ μ (2 * ℓ) hz,
    show -((2 * ℓ : ℕ) : ℤ) = 2 * -(ℓ : ℤ) by push_cast; ring, halfPow_two_mul]

/-! ### Section 5: Reversed Even-Index Hermite–Padé Problem -/

/-- Reversed even-index two-point Type II Hermite–Padé problem on `LaurentPolynomial ℂ`. -/
def IsLaurentReversedTypeIIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (φs : LaurentPolynomial ℂ) (ψs : Fin r → LaurentPolynomial ℂ) : Prop :=
  MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φs ∧
    (∀ j, MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) (ψs j)) ∧
    (∀ j, (fun z ↦ evalLaurent φs z * (μ j).herglotzTransform z - evalLaurent (ψs j) z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ z ^ ((ℓ j : ℤ) + 1))) ∧
    ∀ j, (fun z ↦ evalLaurent φs z * (μ j).herglotzTransform z - evalLaurent (ψs j) z)
      =O[Bornology.cobounded ℂ] (fun z ↦ z ^ (-(ℓ j : ℤ)))
theorem isLaurentReversedTypeIIHermitePadeEven_def {r : ℕ} (μ : Fin r → Measure Circle)
    (ℓ : Fin r → ℕ) (φs : LaurentPolynomial ℂ) (ψs : Fin r → LaurentPolynomial ℂ) :
    IsLaurentReversedTypeIIHermitePadeEven μ ℓ φs ψs ↔
      MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φs ∧
        (∀ j, MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) (ψs j)) ∧
        (∀ j, (fun z ↦ evalLaurent φs z * (μ j).herglotzTransform z - evalLaurent (ψs j) z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ z ^ ((ℓ j : ℤ) + 1))) ∧
        ∀ j, (fun z ↦ evalLaurent φs z * (μ j).herglotzTransform z - evalLaurent (ψs j) z)
          =O[Bornology.cobounded ℂ] (fun z ↦ z ^ (-(ℓ j : ℤ))) := Iff.rfl
/-- Function-level formulation of the reversed even-index Type II Hermite–Padé problem. -/
def IsReversedTypeIIHermitePadeEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (φs : ℂ → ℂ) (ψs : Fin r → ℂ → ℂ) : Prop :=
  (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φs = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, ∃ c : Fin (multiIndexNorm n + 1) → ℂ,
      ψs j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
    (∀ j, (fun z ↦ φs z * (μ j).herglotzTransform z - ψs j z)
      =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((n j : ℤ) + 2))) ∧
    ∀ j, (fun z ↦ φs z * (μ j).herglotzTransform z - ψs j z)
      =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ)))
theorem isReversedTypeIIHermitePadeEven_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (φs : ℂ → ℂ) (ψs : Fin r → ℂ → ℂ) :
    IsReversedTypeIIHermitePadeEven t₀ μ n φs ψs ↔
      (∃ c : Fin (multiIndexNorm n + 1) → ℂ, φs = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, ∃ c : Fin (multiIndexNorm n + 1) → ℂ,
          ψs j = halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c) ∧
        (∀ j, (fun z ↦ φs z * (μ j).herglotzTransform z - ψs j z)
          =O[𝓝[≠] (0 : ℂ)] (fun z ↦ halfPow t₀ z ((n j : ℤ) + 2))) ∧
        ∀ j, (fun z ↦ φs z * (μ j).herglotzTransform z - ψs j z)
          =O[Bornology.cobounded ℂ] (fun z ↦ halfPow t₀ z (-(n j : ℤ))) := Iff.rfl
@[simp] theorem isLaurentReversedTypeIIHermitePadeEven_iff (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ) (φs : LaurentPolynomial ℂ)
    (ψs : Fin r → LaurentPolynomial ℂ) :
    IsReversedTypeIIHermitePadeEven t₀ μ (2 * ℓ) (evalLaurent φs) (fun j ↦ evalLaurent (ψs j)) ↔
      IsLaurentReversedTypeIIHermitePadeEven μ ℓ φs ψs := by
  rw [show (2 * ℓ : Fin r → ℕ) = 2 • ℓ by simp]
  have hN : 2 * multiIndexNorm ℓ = multiIndexNorm (2 • ℓ) := (multiIndexNorm_smul 2 ℓ).symm
  rw [IsReversedTypeIIHermitePadeEven, isLaurentReversedTypeIIHermitePadeEven_def,
    exists_halfSpanEval_even_iff t₀ hN φs]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ exists_halfSpanEval_even_iff t₀ hN _)
    (and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)))
  · simp_rw [show ((2 • ℓ) j : ℤ) + 2 = 2 * ((ℓ j : ℤ) + 1) by simp [Pi.smul_apply]; ring,
      halfPow_two_mul]
  · simp_rw [show -((2 • ℓ) j : ℤ) = 2 * -(ℓ j : ℤ) by simp [Pi.smul_apply], halfPow_two_mul]
private lemma sharp_herglotz_combo (μ : Measure Circle) (φ q : LaurentPolynomial ℂ) {z : ℂ}
    (hz0 : z ≠ 0) : evalLaurent (laurentSharp φ) z * μ.herglotzTransform z -
      evalLaurent (laurentSharp q) z =
      -sharp (fun w ↦ evalLaurent φ w * μ.herglotzTransform w + evalLaurent q w) z := by
  have hs : sharp (fun w ↦ evalLaurent φ w * μ.herglotzTransform w + evalLaurent q w) z =
      sharp (evalLaurent φ) z * sharp μ.herglotzTransform z + sharp (evalLaurent q) z := by
    simp [sharp_apply]
  rw [hs, sharp_evalLaurent, sharp_evalLaurent, sharp_herglotzTransform μ hz0]; ring
/-- Conjugate-reciprocal duality under `laurentSharp` for the even-index Hermite–Padé problem. -/
theorem isLaurentReversedTypeIIHermitePadeEven_laurentSharp_iff {r : ℕ}
    (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ) (φ : LaurentPolynomial ℂ)
    (ψ : Fin r → LaurentPolynomial ℂ) :
    IsLaurentReversedTypeIIHermitePadeEven μ ℓ (laurentSharp φ) (fun j ↦ laurentSharp (ψ j)) ↔
      IsLaurentTypeIIHermitePadeEven μ ℓ φ ψ := by
  have hsp : ∀ p : LaurentPolynomial ℂ,
      MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) (laurentSharp p) ↔
        MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) p := fun p ↦
    ⟨fun h ↦ by simpa using memLaurentSpan_laurentSharp h,
     fun h ↦ by simpa using memLaurentSpan_laurentSharp h⟩
  rw [isLaurentReversedTypeIIHermitePadeEven_def, isLaurentTypeIIHermitePadeEven_def, hsp φ]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j ↦ hsp (ψ j))
    ((and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)).trans And.comm))
  · rw [Asymptotics.isBigO_congr (eventually_off_circle_nhdsNE_zero.mono fun _ hz ↦
        sharp_herglotz_combo (μ j) φ (ψ j) hz.1) EventuallyEq.rfl, Asymptotics.isBigO_neg_left]
    simpa only [halfPow_two_mul 0, ← mul_neg] using isBigO_sharp_nhdsNE_zero_iff 0
      (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z)
      (2 * ((ℓ j : ℤ) + 1))
  · rw [Asymptotics.isBigO_congr (eventually_off_circle_cobounded.mono fun _ hz ↦
        sharp_herglotz_combo (μ j) φ (ψ j) hz.1) EventuallyEq.rfl, Asymptotics.isBigO_neg_left]
    simpa only [show -(2 * -(ℓ j : ℤ)) = 2 * (ℓ j : ℤ) by ring, halfPow_two_mul 0] using
      isBigO_sharp_cobounded_iff 0
        (fun z ↦ evalLaurent φ z * (μ j).herglotzTransform z + evalLaurent (ψ j) z) (2 * -(ℓ j : ℤ))
/-- Reversed second-kind Laurent polynomial representing
`∫ ((w + z) / (w - z)) (φs(z) - φs(w)) dμ(w) + ∫ φs(w) dμ(w)`. -/
def reversedSecondKindEvenPoly (μ : Measure Circle) (φs : LaurentPolynomial ℂ) :
    LaurentPolynomial ℂ :=
  -caratheodoryDivDiffPoly μ (fun _ ↦ 1) φs + C (∫ w : Circle, evalLaurent φs (w : ℂ) ∂μ)
theorem reversedSecondKindEvenPoly_def (μ : Measure Circle) (φs : LaurentPolynomial ℂ) :
    reversedSecondKindEvenPoly μ φs =
      -caratheodoryDivDiffPoly μ (fun _ ↦ 1) φs + C (∫ w : Circle, evalLaurent φs (w : ℂ) ∂μ) := rfl
@[simp, grind =] theorem reversedSecondKindEvenPoly_zero (μ : Measure Circle) :
    reversedSecondKindEvenPoly μ 0 = 0 := by simp [reversedSecondKindEvenPoly]
/-- Span preservation of `reversedSecondKindEvenPoly`. -/
theorem memLaurentSpan_reversedSecondKindEvenPoly (μ : Measure Circle) {L : ℕ}
    {φs : LaurentPolynomial ℂ} (hφs : MemLaurentSpan (-(L : ℤ)) (L : ℤ) φs) :
    MemLaurentSpan (-(L : ℤ)) (L : ℤ) (reversedSecondKindEvenPoly μ φs) :=
  memLaurentSpan_add (memLaurentSpan_neg (memLaurentSpan_caratheodoryDivDiffPoly μ (fun _ ↦ 1)
    (by omega) (by omega) hφs)) (memLaurentSpan_C (by omega) (by omega) _)
/-- Off-circle Carathéodory integral representation of `reversedSecondKindEvenPoly`. -/
theorem evalLaurent_reversedSecondKindEvenPoly (μ : Measure Circle) [IsFiniteMeasure μ]
    (φs : LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzw : ‖z‖ ≠ 1) :
    evalLaurent (reversedSecondKindEvenPoly μ φs) z = (∫ w : Circle,
      ((w : ℂ) + z) / ((w : ℂ) - z) * (evalLaurent φs z - evalLaurent φs (w : ℂ)) ∂μ) +
        ∫ w : Circle, evalLaurent φs (w : ℂ) ∂μ := by
  rw [reversedSecondKindEvenPoly_def, evalLaurent_add, evalLaurent_neg, evalLaurent_C,
    evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) φs hz0 hzw, ← integral_neg]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_); dsimp only; ring
private lemma conj_circle_coe_local (w : Circle) : starRingEnd ℂ (w : ℂ) = (w : ℂ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num
/-- Reversing `secondKindEvenPoly μ φ` under `laurentSharp` yields
`reversedSecondKindEvenPoly μ (laurentSharp φ)`. -/
theorem laurentSharp_secondKindEvenPoly (μ : Measure Circle) [IsFiniteMeasure μ]
    (φ : LaurentPolynomial ℂ) :
    laurentSharp (secondKindEvenPoly μ φ) = reversedSecondKindEvenPoly μ (laurentSharp φ) := by
  refine evalLaurent_eq_of_eq_off_circle fun {z} hz0 hzw ↦ ?_
  set z' : ℂ := (starRingEnd ℂ z)⁻¹
  have hz'0 : z' ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz0)
  have hz'w : ‖z'‖ ≠ 1 := by rw [norm_inv, Complex.norm_conj, inv_ne_one]; exact hzw
  rw [← sharp_evalLaurent, sharp_apply, evalLaurent_secondKindEvenPoly μ φ hz'0 hz'w,
    evalLaurent_reversedSecondKindEvenPoly μ (laurentSharp φ) hz0 hzw, map_add, ← integral_conj,
    ← integral_conj]; congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
    have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
    have hnum : ((w : ℂ)⁻¹ + z⁻¹) * ((w : ℂ) * z) = (w : ℂ) + z := by
      rw [add_mul, inv_mul_cancel_left₀ hw0, mul_comm (w : ℂ) z, inv_mul_cancel_left₀ hz0, add_comm]
    have hden : ((w : ℂ)⁻¹ - z⁻¹) * ((w : ℂ) * z) = -((w : ℂ) - z) := by
      rw [sub_mul, inv_mul_cancel_left₀ hw0, mul_comm (w : ℂ) z, inv_mul_cancel_left₀ hz0, neg_sub]
    have hkern : starRingEnd ℂ (((w : ℂ) + z') / ((w : ℂ) - z')) =
        -(((w : ℂ) + z) / ((w : ℂ) - z)) := by
      rw [map_div₀, map_add, map_sub, map_inv₀, Complex.conj_conj, conj_circle_coe_local w,
        ← mul_div_mul_right ((w : ℂ)⁻¹ + z⁻¹) ((w : ℂ)⁻¹ - z⁻¹) (mul_ne_zero hw0 hz0), hnum, hden,
        div_neg]
    simp_rw [← sharp_evalLaurent]; rw [map_mul, hkern, map_sub, sharp_circle, sharp_apply]; ring
  · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [← sharp_evalLaurent, sharp_circle])
private lemma integral_laurentSharp_orthog_eq_zero {μ : Measure Circle} {p : LaurentPolynomial ℂ}
    {k : ℤ} (h : ∫ z : Circle, evalLaurent p (z : ℂ) * (z : ℂ) ^ k ∂μ = 0) :
    ∫ z : Circle, evalLaurent (laurentSharp p) (z : ℂ) * (z : ℂ) ^ (-k) ∂μ = 0 := by
  have h0 := congrArg (starRingEnd ℂ) h; rw [map_zero, ← integral_conj] at h0
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)) h0; dsimp only
  rw [← sharp_evalLaurent, sharp_circle, map_mul, map_zpow₀, conj_circle_coe_local z, inv_zpow,
    ← zpow_neg]
/-- Orthogonality and second-kind characterization of `IsLaurentReversedTypeIIHermitePadeEven`. -/
theorem laurentReversedTypeIIHermitePadeEven_iff {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (φs : LaurentPolynomial ℂ)
    (ψs : Fin r → LaurentPolynomial ℂ) : IsLaurentReversedTypeIIHermitePadeEven μ ℓ φs ψs ↔
      MemLaurentSpan (-(multiIndexNorm ℓ : ℤ)) (multiIndexNorm ℓ : ℤ) φs ∧
        (∀ (j : Fin r) (k : ℤ), -(ℓ j : ℤ) + 1 ≤ k → k ≤ (ℓ j : ℤ) →
          ∫ z : Circle, evalLaurent φs (z : ℂ) * (z : ℂ) ^ (-k) ∂(μ j) = 0) ∧
        ∀ j : Fin r, ψs j = reversedSecondKindEvenPoly (μ j) φs := by
  conv_lhs => rw [← laurentSharp_laurentSharp φs, show ψs = fun j ↦ laurentSharp (laurentSharp
    (ψs j)) from funext fun _ ↦ (laurentSharp_laurentSharp _).symm]
  rw [isLaurentReversedTypeIIHermitePadeEven_laurentSharp_iff, laurentTypeIIHermitePadeEven_iff]
  refine and_congr ⟨fun h ↦ by simpa using memLaurentSpan_laurentSharp h,
      fun h ↦ by simpa using memLaurentSpan_laurentSharp h⟩
    (and_congr ⟨fun horth j k hk1 hk2 ↦ ?_, fun horth j k hk1 hk2 ↦ ?_⟩ (forall_congr' fun j ↦ ?_))
  · simpa using integral_laurentSharp_orthog_eq_zero (horth j (-k) (by omega) (by omega))
  · exact integral_laurentSharp_orthog_eq_zero (by simpa using horth j (-k) (by omega) (by omega))
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg laurentSharp h; rwa [laurentSharp_laurentSharp,
        laurentSharp_secondKindEvenPoly, laurentSharp_laurentSharp] at h'
    · have h' := laurentSharp_secondKindEvenPoly (μ j) (laurentSharp φs)
      rw [laurentSharp_laurentSharp] at h'; rw [h, ← h', laurentSharp_laurentSharp]

end Papers.arxiv_2410_12094
