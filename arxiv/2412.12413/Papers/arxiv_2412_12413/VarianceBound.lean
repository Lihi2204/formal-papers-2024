module

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2412_12413.VarianceExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Moment Estimates and Probabilistic Existence of Low-Variance Frame Equipartitions

Formalization in Lean with standard axioms of the quantitative $k$-th moment remainder bound,
Parseval-frame multinomial moment estimate, uniform moment upper bound, and probabilistic
existence of low-variance frame equipartitions from Appendix A.5 and Section 4.2 of Albert
Senen-Cerda, *"The suboptimality ratio of projective measurements restricted to low-rank
subspaces"*, `arXiv:2412.12413v1` (building on `Papers/arxiv_2412_12413/VarianceExpansion.lean`).

## Main declarations

- `Papers.arxiv_2412_12413.momentExpectedTrace_sub_diag_le`,
  `Papers.arxiv_2412_12413.isBigOWith_momentExpectedTrace_sub_diag`,
  `Papers.arxiv_2412_12413.isBigO_momentExpectedTrace_sub_diag`: quantitative non-asymptotic
  remainder bound and $T \to \infty$ asymptotic expansion for $F(k)$ (Appendix A.5, Lemma 18).
- `Papers.arxiv_2412_12413.sum_inv_pow_mul_multinomial_norm_le`: Parseval-frame multinomial
  moment estimate $\sum_{l=1}^k r^{-(l-1)} \sum_{\kappa \in \mathcal{M}(k, l)} \binom{k}{\kappa}
  \prod_i \|v_i\|^{2 \kappa_i} \le 2 r k^k$ (Appendix A.5, unlabelled lemma).
- `Papers.arxiv_2412_12413.momentExpectedTrace_le`,
  `Papers.arxiv_2412_12413.exists_momentExpectedTrace_le`: upper bound on $F(k)$ for Parseval
  frames (Section 4.2, Lemma 2).
- `Papers.arxiv_2412_12413.exists_perm_phase_opNorm_equipartitionVarianceOp_lt_explicit`,
  `Papers.arxiv_2412_12413.exists_perm_phase_opNorm_equipartitionVarianceOp_lt`: probabilistic
  existence of a permutation $\pi^\star$ and phase modifier $\Theta^\star$ satisfying
  $\|\mathcal{L}^{\pi^\star}(\Theta^\star)\|_{\mathrm{op}} < c \log r$ for $T \ge T_0(r)$
  (Section 4.2, Proposition 1).

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.5 (`\label{secappendix:moment_estimate}`, Lemma `\ref{lem:moment_bound_variance}`
    and the unlabelled multinomial moment lemma):
    `momentExpectedTrace_sub_diag_le`, `isBigOWith_momentExpectedTrace_sub_diag`,
    `isBigO_momentExpectedTrace_sub_diag`, `sum_inv_pow_mul_multinomial_norm_le`.
  - Section 4.2 (`\label{sec:partitions_frames}`,
    Lemma `\ref{lem:variance_bound_moment_bound}`, Proposition `\ref{prop:variance_term_bounded}`):
    `momentExpectedTrace_le`, `exists_momentExpectedTrace_le`,
    `exists_perm_phase_opNorm_equipartitionVarianceOp_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory QuantumInformation
open scoped BigOperators ComplexOrder InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

open scoped Papers.arxiv_2412_12413

/-! ### Multinomial and Combinatorial Helpers for Moment Bounds -/

section MomentHelpers

private lemma finrank_eq_of_orthonormalBasis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S) :
    Module.finrank ℂ S = r := by
  rw [Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]

private lemma sum_allMultSet_multinomial_mul_prod {m k : ℕ} (a : Fin m → ℝ) :
    ∑ κ ∈ allMultSet m k, (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, a i ^ κ i =
      (∑ i : Fin m, a i) ^ k := by
  have hpi : allMultSet m k = (Finset.univ : Finset (Fin m)).piAntidiag k := by
    ext κ
    rw [mem_allMultSet_iff, Finset.mem_piAntidiag]
    exact ⟨fun h ↦ ⟨h, fun i _ ↦ Finset.mem_univ i⟩, fun h ↦ h.1⟩
  rw [hpi, Finset.sum_pow_eq_sum_piAntidiag Finset.univ a k]

private lemma sum_allMultSet_multinomial_norm_sq {S : Type*} [NormedAddCommGroup S]
    {m k : ℕ} (v : Fin m → S) :
    ∑ κ ∈ allMultSet m k,
        (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) =
      (∑ i : Fin m, ‖v i‖ ^ 2) ^ k := by
  have hpow : ∀ κ : Fin m → ℕ,
      ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) = ∏ i : Fin m, (‖v i‖ ^ 2) ^ κ i := fun κ ↦
    Finset.prod_congr rfl fun i _ ↦ pow_mul ‖v i‖ 2 (κ i)
  simp_rw [hpow]
  exact sum_allMultSet_multinomial_mul_prod (fun i ↦ ‖v i‖ ^ 2)

private lemma expIndexMultinomial_eq_multinomial_of_multFrequency_eq {T m k : ℕ}
    {ℓ : ExpIndex T k} {κ : Fin m → ℕ} (hsum : ∑ i : Fin m, κ i = k)
    (hfreq : (multFrequency κ : Frequency k) = multFrequency (expIndexMult ℓ)) :
    expIndexMultinomial ℓ = Nat.multinomial Finset.univ κ := by
  have hmult := (multFrequency_eq_iff_posMultiset_eq hsum (sum_expIndexMult ℓ)).mp hfreq
  have hprod_kappa :
      ∏ i : Fin m, (κ i)! =
        (((Finset.univ.val.map κ).filter (0 < ·)).map Nat.factorial).prod := by
    have h1 : ∏ i : Fin m, (κ i)! = ((Finset.univ.val.map κ).map Nat.factorial).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    have hsplit : Finset.univ.val.map κ =
        (Finset.univ.val.map κ).filter (0 < ·) + (Finset.univ.val.map κ).filter (¬ 0 < ·) :=
      (Multiset.filter_add_not (0 < ·) _).symm
    have hzero : (((Finset.univ.val.map κ).filter (¬ 0 < ·)).map Nat.factorial).prod = 1 :=
      Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        have hy0 := (Multiset.mem_filter.mp hy).2
        have : y = 0 := by omega
        subst this
        exact Nat.factorial_zero
    rw [h1]
    nth_rw 1 [hsplit]
    rw [Multiset.map_add, Multiset.prod_add, hzero, mul_one]
  have hprod_ell :
      ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! =
        (((Finset.univ.val.map (expIndexMult ℓ)).filter (0 < ·)).map Nat.factorial).prod := by
    have h0 : ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! = ∏ t : Fin T, (expIndexMult ℓ t)! :=
      Finset.prod_subset (Finset.subset_univ _) fun t _ ht ↦ by
        rw [expIndexMult_eq_zero_of_notMem_support ℓ ht, Nat.factorial_zero]
    have h1 : ∏ t : Fin T, (expIndexMult ℓ t)! =
        ((Finset.univ.val.map (expIndexMult ℓ)).map Nat.factorial).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    have hsplit : Finset.univ.val.map (expIndexMult ℓ) =
        (Finset.univ.val.map (expIndexMult ℓ)).filter (0 < ·) +
          (Finset.univ.val.map (expIndexMult ℓ)).filter (¬ 0 < ·) :=
      (Multiset.filter_add_not (0 < ·) _).symm
    have hzero : (((Finset.univ.val.map (expIndexMult ℓ)).filter (¬ 0 < ·)).map
        Nat.factorial).prod = 1 :=
      Multiset.prod_eq_one fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        have hy0 := (Multiset.mem_filter.mp hy).2
        have : y = 0 := by omega
        subst this
        exact Nat.factorial_zero
    rw [h0, h1]
    nth_rw 1 [hsplit]
    rw [Multiset.map_add, Multiset.prod_add, hzero, mul_one]
  have hprod_eq : ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! = ∏ i : Fin m, (κ i)! := by
    rw [hprod_ell, hprod_kappa, hmult]
  have hpos : 0 < ∏ i : Fin m, (κ i)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin m)) κ
  rw [hsum] at hspec
  have hspec' := prod_factorial_expIndexMult_mul_multinomial ℓ
  rw [hprod_eq] at hspec'
  exact Nat.mul_left_cancel hpos (hspec'.trans hspec.symm)

private lemma expIndexMultinomial_le_factorial {T k : ℕ} (ℓ : ExpIndex T k) :
    expIndexMultinomial ℓ ≤ k ! := by
  have hpos : 1 ≤ ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact (Nat.le_mul_of_pos_left _ hpos).trans_eq (prod_factorial_expIndexMult_mul_multinomial ℓ)

private lemma card_filter_permOrbit_eq {T k : ℕ} (γ : PermOrbit T k) (ℓ₀ : ExpIndex T k)
    (hℓ₀ : (Quotient.mk'' ℓ₀ : PermOrbit T k) = γ) :
    (Finset.univ.filter fun ℓ : ExpIndex T k ↦ (Quotient.mk'' ℓ : PermOrbit T k) = γ).card =
      expIndexMultinomial ℓ₀ := by
  rw [← card_permOrbit_eq_multinomial ℓ₀, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun ℓ ↦ ?_)
  rw [← hℓ₀, Quotient.eq'', MulAction.orbitRel_apply]

private lemma two_mul_sq_le_factorial_mul_pow_two_mul {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ^ 2 ≤ (k ! : ℝ) * (k : ℝ) ^ (2 * k) := by
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hfac : (2 : ℝ) ≤ (k ! : ℝ) := by
    exact_mod_cast (show 2 ! ≤ Nat.factorial k from Nat.factorial_le hk)
  have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * k) := pow_le_pow_right₀ hk_pos (by omega)
  exact mul_le_mul hfac hpow (by positivity) (by positivity)

private lemma le_factorial_mul_pow_two_mul_of_lt {T k : ℕ} (hk : 1 ≤ k) (hT : T < 2 * k) :
    (T : ℝ) ≤ (k ! : ℝ) * (k : ℝ) ^ (2 * k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hT1 : T ≤ 1 := by omega
    have hTR : (T : ℝ) ≤ 1 := by exact_mod_cast hT1
    simpa using hTR
  · have hT2k : (T : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hT.le
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hfac : (2 : ℝ) ≤ (k ! : ℝ) := by
      exact_mod_cast (show 2 ! ≤ Nat.factorial k from Nat.factorial_le hk2)
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ (2 * k) := by
      simpa using pow_le_pow_right₀ hk_pos (by omega : 1 ≤ 2 * k)
    exact hT2k.trans (mul_le_mul hfac hpow (by positivity) (by positivity))

end MomentHelpers

/-! ### Moment Asymptotic Expansion (Appendix A.5, Lemma 18) -/

section MomentExpansionBound

/-- Quantitative non-asymptotic moment remainder bound (Appendix A.5, Lemma 18):
for any Parseval frame $v : \mathrm{Fin}\,(T r) \to S$ with $1 \le k$, $1 \le r$, and $2 k \le T$,
$$\Bigl|F(k) - \sum_{l=1}^k \frac{1}{r^{l-1}} \sum_{\kappa \in \mathcal{M}(k, l)}
\binom{k}{\kappa} \prod_{i=1}^{T r} \|v_i\|^{2 \kappa_i}\Bigr| \le
\frac{2 k! k^{2 k} r^k}{T}.$$ -/
theorem momentExpectedTrace_sub_diag_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hT : 2 * k ≤ T) (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S}
    (hv : FiniteFrame.IsParseval ℂ v) :
    |momentExpectedTrace e v k -
        ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet (T * r) k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)| ≤
      2 * ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
  classical
  have hdim : Module.finrank ℂ S = r := finrank_eq_of_orthonormalBasis e
  have hv_sum : ∑ i : Fin (T * r), ‖v i‖ ^ 2 = (r : ℝ) := by
    rw [sum_normSq_eq_finrank_of_finiteFrame_isParseval hv, hdim]
  have hv_allMult :
      ∑ κ ∈ allMultSet (T * r) k,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) =
        (r : ℝ) ^ k := by
    rw [sum_allMultSet_multinomial_norm_sq, hv_sum]
  have hsum_Icc :
      ∑ l ∈ Finset.Icc 1 k,
          ∑ κ ∈ multSet (T * r) k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) =
        (r : ℝ) ^ k := by
    rw [← Finset.sum_biUnion (pairwiseDisjoint_multSet (T * r) k),
      biUnion_multSet_eq_allMultSet hk, hv_allMult]
  let coeff : ExpIndex T k → CycleFactor (T * r) k → ℝ := fun ℓ V ↦
    (1 / (((T * r)!) : ℝ)) *
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
        V ∈ appearingFactors T r k ℓ π),
        (posMult ℓ π V : ℝ)
  have hcoeff_nn : ∀ ℓ V, 0 ≤ coeff ℓ V := fun ℓ V ↦ by dsimp [coeff]; positivity
  have hsplit_F :
      momentExpectedTrace e v k =
        (∑ ℓ : ExpIndex T k,
          ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.numDistinct = expIndexCard ℓ),
            coeff ℓ V * (V.eval v).re) +
        (∑ ℓ : ExpIndex T k,
          ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
            coeff ℓ V * (V.eval v).re) := by
    rw [momentExpectedTrace_eq_re_sum_expIndex hk e v, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul]
    have hle_V : ∀ V ∈ allAppearingFactors T r k ℓ, expIndexCard ℓ ≤ V.numDistinct := by
      intro V hV
      have happ : AppearsIn V (⟨ℓ⟩ : ExpFactorData T r k) := hV
      exact (expIndexCard_le_numSubcycles happ).trans V.numSubcycles_le_numDistinct
    have hdisj : Disjoint
        ((allAppearingFactors T r k ℓ).filter (fun V ↦ V.numDistinct = expIndexCard ℓ))
        ((allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct)) := by
      rw [Finset.disjoint_left]
      intro V h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    have hunion :
        (allAppearingFactors T r k ℓ).filter (fun V ↦ V.numDistinct = expIndexCard ℓ) ∪
          (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct) =
          allAppearingFactors T r k ℓ := by
      ext V
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hV ↦ ?_⟩
      rcases eq_or_lt_of_le (hle_V V hV) with heq | hlt
      · exact Or.inl ⟨hV, heq.symm⟩
      · exact Or.inr ⟨hV, hlt⟩
    rw [← Finset.sum_union hdisj, hunion]
  let I₁ : ℝ :=
    ∑ ℓ : ExpIndex T k,
      ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.numDistinct = expIndexCard ℓ),
        coeff ℓ V * (V.eval v).re
  let I₂ : ℝ :=
    ∑ ℓ : ExpIndex T k,
      ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
        coeff ℓ V * (V.eval v).re
  let diagM : DoubleOrbit T k → ℝ := fun Δ ↦
    diagCycleWeight T r Δ *
      ∑ κ ∈ multSetOfDoubleOrbit T r k (doubleOrbitNumDistinct Δ) Δ,
        (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)
  have hI₁_eq : I₁ = ∑ Δ : DoubleOrbit T k, (doubleOrbitCard T Δ : ℝ) * diagM Δ := by
    have hinner_ℓ : ∀ ℓ : ExpIndex T k,
        ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ V.numDistinct = expIndexCard ℓ),
            coeff ℓ V * (V.eval v).re =
          diagCycleWeight T r (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit *
            ∑ κ ∈ multSetOfDoubleOrbit T r k (expIndexCard ℓ)
              (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit,
              ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := fun ℓ ↦ by
      let Γ : ExpFactorData T r k := ⟨ℓ⟩
      have hterm_diag : ∀ V ∈ (allAppearingFactors T r k ℓ).filter
          (fun V ↦ V.numDistinct = expIndexCard ℓ),
          coeff ℓ V * (V.eval v).re = (permProb (AppearsInForPerm V Γ) • V.eval v).re := by
        intro V hV
        obtain ⟨hV_app, hV_card⟩ := Finset.mem_filter.mp hV
        have hdiag : V.isDiagonal :=
          (diagonal_of_appearsIn_of_numDistinct_eq.{0} hV_app hV_card).1
        have hpos_sum :
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
                V ∈ appearingFactors T r k ℓ π),
                (posMult ℓ π V : ℝ) =
              ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) := by
          trans ∑ _π ∈ Finset.univ.filter (AppearsInForPerm V Γ), (1 : ℝ)
          · refine Finset.sum_congr rfl fun π hπ ↦ ?_
            have hVπ : V ∈ appearingFactors T r k ℓ π := (Finset.mem_filter.mp hπ).2
            rw [posMult_eq_one_of_isDiagonal hk hVπ hdiag, Nat.cast_one]
          · simp
        have hcoeff_eq : coeff ℓ V = permProb (AppearsInForPerm V Γ) := by
          dsimp [coeff]
          rw [hpos_sum, permProb_def]
          ring
        rw [hcoeff_eq]
        change _ = ((permProb (AppearsInForPerm V Γ) : ℂ) * V.eval v).re
        rw [Complex.re_ofReal_mul]
      have hcc := counting_cycles_same_length hk (rfl : Γ.toDoubleOrbit = _)
        (rfl : Γ.numDistinct = expIndexCard ℓ) v
      rw [Finset.sum_congr rfl hterm_diag, ← Complex.re_sum]
      change (∑ V ∈ (allAppearingFactors T r k Γ.index).filter (fun V ↦ V.numDistinct =
          Γ.numDistinct), permProb (AppearsInForPerm V Γ) • V.eval v).re = _
      rw [hcc, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [Complex.ofReal_re]
      rfl
    have hI₁_orb :
        I₁ = ∑ Δ : DoubleOrbit T k,
          ∑ γ ∈ Finset.univ.filter (fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ),
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ExpIndex T k ↦
                (Quotient.mk'' ℓ : PermOrbit T k) = γ),
              diagCycleWeight T r Δ *
                ∑ κ ∈ multSetOfDoubleOrbit T r k (doubleOrbitNumDistinct Δ) Δ,
                  ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
      dsimp [I₁]
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hinner_ℓ ℓ]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun ℓ : ExpIndex T k ↦ (Quotient.mk'' ℓ : PermOrbit T k))
        (fun _ _ ↦ Finset.mem_univ _)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun γ : PermOrbit T k ↦ (Quotient.mk'' γ : DoubleOrbit T k))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Δ _ ↦ Finset.sum_congr rfl fun γ hγ ↦
        Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hγ' : (Quotient.mk'' γ : DoubleOrbit T k) = Δ := (Finset.mem_filter.mp hγ).2
      have hℓ' : (Quotient.mk'' ℓ : PermOrbit T k) = γ := (Finset.mem_filter.mp hℓ).2
      have hΔ : (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit = Δ := by
        rw [ExpFactorData.toDoubleOrbit_def, hℓ', hγ']
      have hl : expIndexCard ℓ = doubleOrbitNumDistinct Δ :=
        (doubleOrbitNumDistinct_of_toDoubleOrbit hΔ).symm
      rw [hΔ, hl]
    rw [hI₁_orb]
    refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    have hsum_γ : ∀ γ ∈ Finset.univ.filter (fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ),
        ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : ExpIndex T k ↦
            (Quotient.mk'' ℓ : PermOrbit T k) = γ),
          diagCycleWeight T r Δ *
            ∑ κ ∈ multSetOfDoubleOrbit T r k (doubleOrbitNumDistinct Δ) Δ,
              ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) =
          diagM Δ := fun γ hγ ↦ by
      obtain ⟨ℓ₀, hℓ₀⟩ := Quotient.exists_rep γ
      have hcard := card_filter_permOrbit_eq γ ℓ₀ hℓ₀
      have hΔ₀ : (Quotient.mk'' (Quotient.mk'' ℓ₀ : PermOrbit T k) : DoubleOrbit T k) = Δ := by
        rw [show (Quotient.mk'' ℓ₀ : PermOrbit T k) = γ from hℓ₀]
        exact (Finset.mem_filter.mp hγ).2
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_left_comm, Finset.mul_sum]
      dsimp [diagM]
      congr 1
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      obtain ⟨hκ_mem, hκ_freq⟩ := mem_multSetOfDoubleOrbit_iff_eq.mp hκ
      have hκ_sum := (mem_multSet_iff.mp hκ_mem).1
      have hfreq : (multFrequency κ : Frequency k) = multFrequency (expIndexMult ℓ₀) := by
        rw [hκ_freq, ← hΔ₀, doubleOrbitFrequency_mk]
      rw [expIndexMultinomial_eq_multinomial_of_multFrequency_eq hκ_sum hfreq]
    rw [Finset.sum_congr rfl hsum_γ, Finset.sum_const,
      ← doubleOrbitCard_eq_card_filter T Δ, nsmul_eq_mul]
  let M : ℝ :=
    ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
      ∑ κ ∈ multSet (T * r) k l,
        (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)
  let polyOrbit : DoubleOrbit T k → ℝ := fun Δ ↦
    ∑ κ ∈ multSetOfDoubleOrbit T r k (doubleOrbitNumDistinct Δ) Δ,
      (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)
  have hpoly_nn : ∀ Δ : DoubleOrbit T k, 0 ≤ polyOrbit Δ := fun Δ ↦
    Finset.sum_nonneg fun κ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hsum_poly : ∑ Δ : DoubleOrbit T k, polyOrbit Δ = (r : ℝ) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 k)
      (g := doubleOrbitNumDistinct) (fun Δ _ ↦ Finset.mem_Icc.mpr
        ⟨doubleOrbitNumDistinct_pos_of_pos hk Δ,
          (doubleOrbitNumDistinct_le_min Δ).trans (min_le_right _ _)⟩)]
    rw [← hsum_Icc]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlT : l ≤ T := (Finset.mem_Icc.mp hl).2.trans (by omega)
    rw [← biUnion_multSetOfDoubleOrbit hlT,
      Finset.sum_biUnion (pairwiseDisjoint_multSetOfDoubleOrbit T r k l)]
    refine Finset.sum_congr rfl fun Δ hΔ ↦ ?_
    dsimp [polyOrbit]
    rw [(Finset.mem_filter.mp hΔ).2]
  have hM_eq : M = ∑ Δ : DoubleOrbit T k,
      (1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1)) * polyOrbit Δ := by
    have hsplit_l : ∀ l ∈ Finset.Icc 1 k,
        (1 / (r : ℝ) ^ (l - 1)) *
            ∑ κ ∈ multSet (T * r) k l,
              (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) =
          ∑ Δ ∈ Finset.univ.filter (fun Δ : DoubleOrbit T k ↦ doubleOrbitNumDistinct Δ = l),
            (1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1)) * polyOrbit Δ := by
      intro l hl
      have hlT : l ≤ T := (Finset.mem_Icc.mp hl).2.trans (by omega)
      rw [← biUnion_multSetOfDoubleOrbit hlT,
        Finset.sum_biUnion (pairwiseDisjoint_multSetOfDoubleOrbit T r k l), Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ hΔ ↦ ?_
      dsimp [polyOrbit]
      rw [(Finset.mem_filter.mp hΔ).2]
    change ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) * _ = _
    rw [Finset.sum_congr rfl hsplit_l]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 k)
      (g := doubleOrbitNumDistinct) (fun Δ _ ↦ Finset.mem_Icc.mpr
        ⟨doubleOrbitNumDistinct_pos_of_pos hk Δ,
          (doubleOrbitNumDistinct_le_min Δ).trans (min_le_right _ _)⟩)
      (fun Δ ↦ (1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1)) * polyOrbit Δ)
  have hdiff_I1 : |I₁ - M| ≤ (2 * (k : ℝ) ^ 2 * (r : ℝ) ^ k) / (T : ℝ) := by
    have hsub_eq : M - I₁ = ∑ Δ : DoubleOrbit T k,
        (1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) -
          (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ) * polyOrbit Δ := by
      rw [hM_eq, hI₁_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Δ _ ↦ ?_
      dsimp [diagM, polyOrbit]
      ring
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hM_ge : 0 ≤ M - I₁ := by
      rw [hsub_eq]
      refine Finset.sum_nonneg fun Δ _ ↦ mul_nonneg ?_ (hpoly_nn Δ)
      exact (doubleOrbit_mul_diagCycleWeight_sub_le hk hr hT Δ).1
    have hM_ub : M - I₁ ≤ (2 * (k : ℝ) ^ 2 / (T : ℝ)) * (r : ℝ) ^ k := by
      rw [hsub_eq, ← hsum_poly, Finset.mul_sum]
      refine Finset.sum_le_sum fun Δ _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (hpoly_nn Δ)
      have hsub_le := (doubleOrbit_mul_diagCycleWeight_sub_le hk hr hT Δ).2
      have hrpow_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) := one_le_pow₀ hr_pos
      have hden_le : (T : ℝ) ≤ (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) * (T : ℝ) :=
        le_mul_of_one_le_left hT_pos.le hrpow_ge1
      exact hsub_le.trans (div_le_div_of_nonneg_left (by positivity) hT_pos hden_le)
    rw [abs_sub_comm, abs_of_nonneg hM_ge]
    exact hM_ub.trans_eq (by ring)
  have hI2_le : |I₂| ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
    have habs_term : ∀ ℓ : ExpIndex T k,
        |∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
            coeff ℓ V * (V.eval v).re| ≤
          ∑ d ∈ Finset.Icc (expIndexCard ℓ + 1) k,
            higherCycleWeight T r d (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit *
              ∑ κ ∈ multSetOfDoubleOrbit T r k d (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
      intro ℓ
      have h1 : |∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ <
            V.numDistinct), coeff ℓ V * (V.eval v).re| ≤
          ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
            |coeff ℓ V * (V.eval v).re| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ <
            V.numDistinct), |coeff ℓ V * (V.eval v).re| ≤
          ∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
            coeff ℓ V * ‖V.eval v‖ := by
        refine Finset.sum_le_sum fun V _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hcoeff_nn ℓ V)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (V.eval v)) (hcoeff_nn ℓ V)
      have hcc := sum_posMult_counting_cycles_higher hk
        (ExpFactorData.toDoubleOrbit_def (⟨ℓ⟩ : ExpFactorData T r k)).symm
        (rfl : expIndexCard ℓ = expIndexCard ℓ) v
      exact h1.trans (h2.trans hcc)
    have htri : |I₂| ≤ ∑ ℓ : ExpIndex T k,
        |∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
          coeff ℓ V * (V.eval v).re| := Finset.abs_sum_le_sum_abs _ _
    have hsum_ℓ : ∑ ℓ : ExpIndex T k,
        |∑ V ∈ (allAppearingFactors T r k ℓ).filter (fun V ↦ expIndexCard ℓ < V.numDistinct),
          coeff ℓ V * (V.eval v).re| ≤
        ∑ Δ : DoubleOrbit T k, (k ! : ℝ) *
          ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
            ((doubleOrbitCard T Δ : ℝ) * higherCycleWeight T r d Δ) *
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
      refine (Finset.sum_le_sum fun ℓ _ ↦ habs_term ℓ).trans ?_
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun ℓ : ExpIndex T k ↦ (Quotient.mk'' ℓ : PermOrbit T k))
        (fun _ _ ↦ Finset.mem_univ _)]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun γ : PermOrbit T k ↦ (Quotient.mk'' γ : DoubleOrbit T k))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_le_sum fun Δ _ ↦ ?_
      have hfib_eq :
          ∑ γ ∈ Finset.univ.filter (fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ),
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ExpIndex T k ↦
              (Quotient.mk'' ℓ : PermOrbit T k) = γ),
              ∑ d ∈ Finset.Icc (expIndexCard ℓ + 1) k,
                higherCycleWeight T r d (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit *
                  ∑ κ ∈ multSetOfDoubleOrbit T r k d (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit,
                    (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) =
          ∑ γ ∈ Finset.univ.filter (fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ),
            ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : ExpIndex T k ↦
              (Quotient.mk'' ℓ : PermOrbit T k) = γ),
              ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
                higherCycleWeight T r d Δ *
                  ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                    (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
        refine Finset.sum_congr rfl fun γ hγ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hγ' : (Quotient.mk'' γ : DoubleOrbit T k) = Δ := (Finset.mem_filter.mp hγ).2
        have hℓ' : (Quotient.mk'' ℓ : PermOrbit T k) = γ := (Finset.mem_filter.mp hℓ).2
        have hΔ : (⟨ℓ⟩ : ExpFactorData T r k).toDoubleOrbit = Δ := by
          rw [ExpFactorData.toDoubleOrbit_def, hℓ', hγ']
        have hl : expIndexCard ℓ = doubleOrbitNumDistinct Δ :=
          (doubleOrbitNumDistinct_of_toDoubleOrbit hΔ).symm
        rw [hΔ, hl]
      rw [hfib_eq]
      have hcard_le : ∀ γ ∈ Finset.univ.filter (fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ),
          ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : ExpIndex T k ↦
            (Quotient.mk'' ℓ : PermOrbit T k) = γ),
            ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
              higherCycleWeight T r d Δ *
                ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                  (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) ≤
          (k ! : ℝ) * ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
            higherCycleWeight T r d Δ *
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
        intro γ _
        obtain ⟨ℓ₀, hℓ₀⟩ := Quotient.exists_rep γ
        rw [Finset.sum_const, card_filter_permOrbit_eq γ ℓ₀ hℓ₀, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun d _ ↦
          mul_nonneg (higherCycleWeight_nonneg T r d Δ) (Finset.sum_nonneg fun κ _ ↦
            mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)))
        exact_mod_cast expIndexMultinomial_le_factorial ℓ₀
      refine (Finset.sum_le_sum hcard_le).trans_eq ?_
      rw [Finset.sum_const, ← doubleOrbitCard_eq_card_filter T Δ, nsmul_eq_mul]
      rw [← mul_assoc, mul_comm (doubleOrbitCard T Δ : ℝ) (k ! : ℝ), mul_assoc, Finset.mul_sum]
      refine congrArg ((k ! : ℝ) * ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
      ring
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hΔ_term : ∀ Δ : DoubleOrbit T k,
        (k ! : ℝ) *
          ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
            ((doubleOrbitCard T Δ : ℝ) * higherCycleWeight T r d Δ) *
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) ≤
          (k ! : ℝ) * ((k : ℝ) ^ k / (T : ℝ)) * (r : ℝ) ^ k := by
      intro Δ
      rw [mul_assoc (k ! : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hinner :
          ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
            ((doubleOrbitCard T Δ : ℝ) * higherCycleWeight T r d Δ) *
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) ≤
          ((k : ℝ) ^ k / (T : ℝ)) *
            ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        obtain ⟨hlt, hdk⟩ := Finset.mem_Icc.mp hd
        have hlt' : doubleOrbitNumDistinct Δ < d := Nat.lt_of_succ_le hlt
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun κ _ ↦
          mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
        have hw := doubleOrbit_mul_higherCycleWeight_le hr hT Δ hlt' hdk
        have hrpow_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) := one_le_pow₀ hr_pos
        have hTpow_ge : (T : ℝ) ≤ (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ) := by
          have hexp : 1 ≤ d - doubleOrbitNumDistinct Δ := by omega
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
          simpa using pow_le_pow_right₀ hT1 hexp
        have hden : (T : ℝ) ≤
            (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) * (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ) :=
          hTpow_ge.trans (le_mul_of_one_le_left (by positivity) hrpow_ge1)
        exact hw.trans (div_le_div_of_nonneg_left (by positivity) hT_pos hden)
      refine hinner.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hsub_d : Finset.Icc (doubleOrbitNumDistinct Δ + 1) k ⊆ Finset.Icc 1 k :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      calc ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
              ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)
          ≤ ∑ d ∈ Finset.Icc (doubleOrbitNumDistinct Δ + 1) k,
              ∑ κ ∈ multSet (T * r) k d,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
            refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (fun κ hκ ↦ (mem_multSetOfDoubleOrbit_iff.mp hκ).1)
              (fun κ _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
        _ ≤ ∑ d ∈ Finset.Icc 1 k,
              ∑ κ ∈ multSet (T * r) k d,
                (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun d _ _ ↦
              Finset.sum_nonneg fun κ _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        _ = (r : ℝ) ^ k := hsum_Icc
    refine (htri.trans hsum_ℓ).trans ((Finset.sum_le_sum fun Δ _ ↦ hΔ_term Δ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (DoubleOrbit T k) : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast card_doubleOrbit_le_pow hk
    calc (Fintype.card (DoubleOrbit T k) : ℝ) * ((k ! : ℝ) * ((k : ℝ) ^ k / (T : ℝ)) * (r : ℝ) ^ k)
        ≤ (k : ℝ) ^ k * ((k ! : ℝ) * ((k : ℝ) ^ k / (T : ℝ)) * (r : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
          have hpow : (k : ℝ) ^ k * (k : ℝ) ^ k = (k : ℝ) ^ (2 * k) := by
            rw [← pow_add, ← two_mul]
          linear_combination ((k ! : ℝ) * (r : ℝ) ^ k / (T : ℝ)) * hpow
  have hsub_FM : momentExpectedTrace e v k - M = (I₁ - M) + I₂ := by
    rw [hsplit_F]
    change (I₁ + I₂) - M = (I₁ - M) + I₂
    ring
  rw [hsub_FM]
  refine (abs_add_le (I₁ - M) I₂).trans ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hI₂_zero : I₂ = 0 := by
      dsimp [I₂]
      refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun V hV ↦ ?_
      exfalso
      have hlt := (Finset.mem_filter.mp hV).2
      have hle1 : V.numDistinct ≤ 1 := V.numDistinct_le
      have hpos1 : 0 < expIndexCard ℓ := expIndexCard_pos_of_pos zero_lt_one ℓ
      omega
    rw [hI₂_zero, abs_zero, add_zero]
    refine hdiff_I1.trans_eq ?_
    simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_I1' :
        |I₁ - M| ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) :=
      hdiff_I1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (two_mul_sq_le_factorial_mul_pow_two_mul hk2) (by positivity))
        hT_pos.le)
    calc |I₁ - M| + |I₂|
        ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) +
            ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) :=
          add_le_add hdiff_I1' hI2_le
      _ = 2 * ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by ring

/-- Uniform large-$T$ asymptotic moment expansion (Appendix A.5, Lemma 18): for fixed $r, k \ge 1$
and any family of Parseval frames $v_T : \mathrm{Fin}\,(T r) \to S$,
$F(k) - \sum_{l=1}^k \frac{1}{r^{l-1}} \sum_{\kappa \in \mathcal{M}(k, l)}
\binom{k}{\kappa} \prod_{i=1}^{T r} \|v_{T,i}\|^{2 \kappa_i}$ is bounded by
$2 \cdot \frac{k! k^{2 k} r^k}{T}$ for all $T \ge 2 k$, with explicit universal constant $2$. -/
theorem isBigOWith_momentExpectedTrace_sub_diag {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (e : OrthonormalBasis (Fin r) ℂ S) (v : ∀ T : ℕ, Fin (T * r) → S)
    (hv : ∀ T : ℕ, 1 ≤ T → FiniteFrame.IsParseval ℂ (v T)) :
    Asymptotics.IsBigOWith 2 Filter.atTop
      (fun T : ℕ ↦ momentExpectedTrace e (v T) k -
        ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet (T * r) k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v T i‖ ^ (2 * κ i))
      fun T : ℕ ↦ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop]
  refine ⟨2 * k, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hle := momentExpectedTrace_sub_diag_le hk hr hT e (hv T hT1)
  have hnn : 0 ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact hle.trans_eq (by ring)

/-- Large-$T$ asymptotic moment expansion (Appendix A.5, Lemma 18): for fixed $r, k \ge 1$ and
any family of Parseval frames $v_T : \mathrm{Fin}\,(T r) \to S$,
$F(k) - \sum_{l=1}^k \frac{1}{r^{l-1}} \sum_{\kappa \in \mathcal{M}(k, l)}
\binom{k}{\kappa} \prod_{i=1}^{T r} \|v_{T,i}\|^{2 \kappa_i} =
O\bigl(\frac{k! k^{2 k} r^k}{T}\bigr)$ as $T \to \infty$. -/
theorem isBigO_momentExpectedTrace_sub_diag {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (e : OrthonormalBasis (Fin r) ℂ S) (v : ∀ T : ℕ, Fin (T * r) → S)
    (hv : ∀ T : ℕ, 1 ≤ T → FiniteFrame.IsParseval ℂ (v T)) :
    (fun T : ℕ ↦ momentExpectedTrace e (v T) k -
        ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet (T * r) k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v T i‖ ^ (2 * κ i))
      =O[Filter.atTop] fun T : ℕ ↦ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) :=
  (isBigOWith_momentExpectedTrace_sub_diag hk hr e v hv).isBigO

end MomentExpansionBound

/-! ### Parseval-Frame Multinomial Moment Estimate (Appendix A.5) -/

section MultinomialMomentEstimate

private lemma multinomial_univ_eq_of_support_subset {m : ℕ} (A : Finset (Fin m))
    (κ : Fin m → ℕ) (hzero : ∀ i : Fin m, i ∉ A → κ i = 0) :
    Nat.multinomial Finset.univ κ = Nat.multinomial A κ := by
  have hsum : ∑ i : Fin m, κ i = ∑ i ∈ A, κ i :=
    (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ hzero i hi).symm
  have hprod : ∏ i : Fin m, (κ i)! = ∏ i ∈ A, (κ i)! :=
    (Finset.prod_subset (Finset.subset_univ A) fun i _ hi ↦ by
      rw [hzero i hi, Nat.factorial_zero]).symm
  have h1 := Nat.multinomial_spec Finset.univ κ
  have h2 := Nat.multinomial_spec A κ
  rw [hsum, hprod] at h1
  exact Nat.mul_left_cancel (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (h1.trans h2.symm)

private lemma prod_norm_pow_two_mul_le_prod_sq {S : Type*} [NormedAddCommGroup S]
    {m : ℕ} {v : Fin m → S} (hnorm : ∀ i : Fin m, ‖v i‖ ≤ 1)
    {A : Finset (Fin m)} {κ : Fin m → ℕ}
    (hsupp : Finset.univ.filter (fun i : Fin m ↦ 0 < κ i) = A) :
    ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤ ∏ i ∈ A, ‖v i‖ ^ 2 := by
  have hzero : ∀ i : Fin m, i ∉ A → κ i = 0 := fun i hi ↦ by
    simp only [← hsupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  have hsub : ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) = ∏ i ∈ A, ‖v i‖ ^ (2 * κ i) :=
    (Finset.prod_subset (Finset.subset_univ A) fun i _ hi ↦ by
      rw [hzero i hi, mul_zero, pow_zero]).symm
  rw [hsub]
  refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (norm_nonneg _) _) fun i hi ↦ ?_
  have hpos : 0 < κ i := by
    rw [← hsupp, Finset.mem_filter] at hi
    exact hi.2
  have hsq_le : ‖v i‖ ^ 2 ≤ 1 := by
    have hvi := hnorm i
    have hn := norm_nonneg (v i)
    nlinarith
  rw [pow_mul]
  exact (pow_le_pow_of_le_one (sq_nonneg _) hsq_le hpos).trans_eq (pow_one _)

private lemma sum_powersetCard_prod_le {m l : ℕ} (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 ≤ a i) :
    ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard l, ∏ i ∈ A, a i ≤
      (∑ i : Fin m, a i) ^ l := by
  let P := { A : Finset (Fin m) // A ∈ (Finset.univ : Finset (Fin m)).powersetCard l }
  let f : P → (Fin l → Fin m) := fun A j ↦
    (A.1.orderIsoOfFin (Finset.mem_powersetCard.mp A.2).2 j).1
  have hf_range : ∀ A : P, Finset.univ.image (f A) = A.1 := fun A ↦ by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (A.1.orderIsoOfFin _ j).2, fun hi ↦ ?_⟩
    let e := A.1.orderIsoOfFin (Finset.mem_powersetCard.mp A.2).2
    exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  have hf_inj : Function.Injective f := fun A₁ A₂ heq ↦ Subtype.ext <| by
    rw [← hf_range A₁, ← hf_range A₂, heq]
  have hprod_eq : ∀ A : P, ∏ i ∈ A.1, a i = ∏ j : Fin l, a (f A j) := fun A ↦ by
    let e := (A.1.orderIsoOfFin (Finset.mem_powersetCard.mp A.2).2).toEquiv
    rw [← Finset.prod_coe_sort A.1 a]
    exact (Fintype.prod_equiv e (fun j : Fin l ↦ a (f A j)) (fun x : A.1 ↦ a x.1)
      fun _ ↦ rfl).symm
  calc ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard l, ∏ i ∈ A, a i
      = ∑ A : P, ∏ i ∈ A.1, a i := (Finset.sum_coe_sort _ _).symm
    _ = ∑ A : P, ∏ j : Fin l, a (f A j) := Finset.sum_congr rfl fun A _ ↦ hprod_eq A
    _ = ∑ g ∈ (Finset.univ : Finset P).image f, ∏ j : Fin l, a (g j) :=
        (Finset.sum_image (f := fun g : Fin l → Fin m ↦ ∏ j : Fin l, a (g j))
          fun _ _ _ _ h ↦ hf_inj h).symm
    _ ≤ ∑ g : Fin l → Fin m, ∏ j : Fin l, a (g j) :=
        Finset.sum_le_univ_sum_of_nonneg fun g ↦ Finset.prod_nonneg fun j _ ↦ ha (g j)
    _ = (∑ i : Fin m, a i) ^ l := (Fintype.sum_pow a l).symm

private lemma sum_Icc_pow_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ Finset.Icc 1 k, (l : ℝ) ^ k ≤ 2 * (k : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_inv_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2_lt.le
  have hterm : ∀ l ∈ Finset.Icc 1 k, (l : ℝ) ^ k ≤ (k : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - l) := by
    intro l hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hsub : (l : ℝ) / (k : ℝ) = 1 - ((k - l : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hlk]
      field_simp [hk_pos.ne']
      ring
    have hle_exp : (l : ℝ) / (k : ℝ) ≤ Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ))) := by
      rw [hsub]
      linarith [Real.add_one_le_exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))]
    have hpow_le : ((l : ℝ) / (k : ℝ)) ^ k ≤
        (Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg l) hk_pos.le) hle_exp k
    have hexp_pow : (Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))) ^ k =
        (Real.exp (-1)) ^ (k - l) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp [hk_pos.ne']
    have hpow_half : ((l : ℝ) / (k : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ (k - l) := by
      rw [hexp_pow] at hpow_le
      exact hpow_le.trans (pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp_inv_le (k - l))
    calc (l : ℝ) ^ k
        = (k : ℝ) ^ k * ((l : ℝ) / (k : ℝ)) ^ k := by
            rw [div_pow]
            field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - l) :=
          mul_le_mul_of_nonneg_left hpow_half (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hreindex :
      ∑ l ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (k - l) = ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
    refine Finset.sum_bij (fun l _ ↦ k - l)
      (fun l hl ↦ by
        obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
        exact Finset.mem_range.mpr (by omega))
      (fun l₁ hl₁ l₂ hl₂ heq ↦ by
        obtain ⟨_, hlk₁⟩ := Finset.mem_Icc.mp hl₁
        obtain ⟨_, hlk₂⟩ := Finset.mem_Icc.mp hl₂
        omega)
      (fun j hj ↦ by
        have hjk : j < k := Finset.mem_range.mp hj
        exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun _ _ ↦ rfl
  rw [hreindex, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) k]
  have hgeom_le : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) ≤ 2 := by
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) by ring]
    linarith
  calc (k : ℝ) ^ k * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1))
      ≤ (k : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ = 2 * (k : ℝ) ^ k := by ring

/-- Parseval-frame multinomial moment estimate (Appendix A.5, unlabelled lemma): for any family
$\{v_i\}_{i=1}^m \subset S$ with $\|v_i\| \le 1$ and $\sum_{i=1}^m \|v_i\|^2 = r$ ($r, k \ge 1$),
$$\sum_{l=1}^k \frac{1}{r^{l-1}} \sum_{\kappa \in \mathcal{M}(k, l)} \binom{k}{\kappa}
\prod_{i=1}^m \|v_i\|^{2 \kappa_i} \le 2 r k^k.$$ -/
theorem sum_inv_pow_mul_multinomial_norm_le {S : Type*} [NormedAddCommGroup S]
    {m r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (v : Fin m → S)
    (hnorm : ∀ i : Fin m, ‖v i‖ ≤ 1) (hsum : ∑ i : Fin m, ‖v i‖ ^ 2 = (r : ℝ)) :
    ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
        ∑ κ ∈ multSet m k l,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤
      2 * (r : ℝ) * (k : ℝ) ^ k := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlevel : ∀ l ∈ Finset.Icc 1 k,
      ∑ κ ∈ multSet m k l,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤
        (r : ℝ) ^ l * (l : ℝ) ^ k := fun l _ ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := multSet m k l)
      (t := (Finset.univ : Finset (Fin m)).powersetCard l)
      (g := fun κ : Fin m → ℕ ↦ Finset.univ.filter fun i : Fin m ↦ 0 < κ i)
      (fun κ hκ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_multSet_iff.mp hκ).2⟩)]
    have hA_le : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
        ∑ κ ∈ (multSet m k l).filter
            (fun κ : Fin m → ℕ ↦ Finset.univ.filter (fun i : Fin m ↦ 0 < κ i) = A),
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤
          (∏ i ∈ A, ‖v i‖ ^ 2) * (l : ℝ) ^ k := fun A hA ↦ by
      have hcardA : A.card = l := (Finset.mem_powersetCard.mp hA).2
      have hterm : ∀ κ ∈ (multSet m k l).filter
          (fun κ : Fin m → ℕ ↦ Finset.univ.filter (fun i : Fin m ↦ 0 < κ i) = A),
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤
            (∏ i ∈ A, ‖v i‖ ^ 2) * (Nat.multinomial A κ : ℝ) := fun κ hκ ↦ by
        obtain ⟨_, hsupp⟩ := Finset.mem_filter.mp hκ
        have hzero : ∀ i : Fin m, i ∉ A → κ i = 0 := fun i hi ↦ by
          simp only [← hsupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hi
          exact hi
        rw [multinomial_univ_eq_of_support_subset A κ hzero, mul_comm (∏ i ∈ A, ‖v i‖ ^ 2)]
        exact mul_le_mul_of_nonneg_left (prod_norm_pow_two_mul_le_prod_sq hnorm hsupp)
          (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      have hsub : (multSet m k l).filter
          (fun κ : Fin m → ℕ ↦ Finset.univ.filter (fun i : Fin m ↦ 0 < κ i) = A) ⊆
          A.piAntidiag k := fun κ hκ ↦ by
        obtain ⟨hκ_mem, hsupp⟩ := Finset.mem_filter.mp hκ
        have hκ_sum := (mem_multSet_iff.mp hκ_mem).1
        have hzero : ∀ i : Fin m, i ∉ A → κ i = 0 := fun i hi ↦ by
          simp only [← hsupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hi
          exact hi
        rw [Finset.mem_piAntidiag]
        exact ⟨(Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ hzero i hi).trans hκ_sum,
          fun i hki ↦ by by_contra hnot; exact hki (hzero i hnot)⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
      have hbin : ∑ κ ∈ A.piAntidiag k, (Nat.multinomial A κ : ℝ) =
          (∑ _i ∈ A, (1 : ℝ)) ^ k := by
        have hpow := Finset.sum_pow_eq_sum_piAntidiag A (fun _ : Fin m ↦ (1 : ℝ)) k
        simp only [one_pow, Finset.prod_const_one, mul_one] at hpow
        exact hpow.symm
      rw [hbin, Finset.sum_const, nsmul_eq_mul, mul_one, hcardA]
    refine (Finset.sum_le_sum hA_le).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (sum_powersetCard_prod_le (fun i ↦ ‖v i‖ ^ 2) fun _ ↦ sq_nonneg _).trans_eq
      (by rw [hsum])
  have hIcc_le :
      ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet m k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i) ≤
        ∑ l ∈ Finset.Icc 1 k, (r : ℝ) * (l : ℝ) ^ k := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
    have hdiv : (1 / (r : ℝ) ^ (l - 1)) * ((r : ℝ) ^ l * (l : ℝ) ^ k) =
        (r : ℝ) * (l : ℝ) ^ k := by
      have hr_pow : (r : ℝ) ^ l = (r : ℝ) * (r : ℝ) ^ (l - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl1, pow_succ']
      rw [hr_pow]
      field_simp [hr_pos.ne']
    exact (mul_le_mul_of_nonneg_left (hlevel l hl) (by positivity)).trans_eq hdiv
  calc ∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet m k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin m, ‖v i‖ ^ (2 * κ i)
      ≤ ∑ l ∈ Finset.Icc 1 k, (r : ℝ) * (l : ℝ) ^ k := hIcc_le
    _ = (r : ℝ) * ∑ l ∈ Finset.Icc 1 k, (l : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (r : ℝ) * (2 * (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul hk) hr_pos.le
    _ = 2 * (r : ℝ) * (k : ℝ) ^ k := by ring

end MultinomialMomentEstimate

/-! ### Uniform Moment Bound and Probabilistic Existence (Section 4.2) -/

section VarianceOperatorBound

private lemma trace_equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S} (hv : FiniteFrame.IsParseval ℂ v)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ) = (r : ℂ) := by
  have hdim : Module.finrank ℂ S = r := finrank_eq_of_orthonormalBasis e
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  have hdiag : ∀ i : Fin r,
      Matrix.diag (LinearMap.toMatrix e.toBasis e.toBasis (equipartitionVarianceOp e v π Θ)) i =
        ∑ t : Fin T, ((‖v (π (blockIndexEquiv T r (t, i)))‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, equipartitionVarianceOp_inner_basis]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sub_self, mul_zero, Complex.exp_zero, one_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_comm, ← Fintype.sum_prod_type',
    Fintype.sum_equiv ((blockIndexEquiv T r).trans π)
      (fun x : Fin T × Fin r ↦ ((‖v (π (blockIndexEquiv T r (x.1, x.2)))‖ ^ 2 : ℝ) : ℂ))
      (fun j : Fin (T * r) ↦ ((‖v j‖ ^ 2 : ℝ) : ℂ)) (fun ⟨_, _⟩ ↦ rfl),
    ← Complex.ofReal_sum, sum_normSq_eq_finrank_of_finiteFrame_isParseval hv, hdim]
  norm_cast

private lemma re_trace_pow_le_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A : S →ₗ[ℂ] S} (hA : A.IsPositive)
    {k : ℕ} (hk : 1 ≤ k) :
    (LinearMap.trace ℂ S (A ^ k)).re ≤ (LinearMap.trace ℂ S A).re ^ k := by
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let lam := hA.isSymmetric.eigenvalues rfl
  have hlam_nn : ∀ i : Fin (Module.finrank ℂ S), 0 ≤ lam i := fun i ↦ by
    have hre : 0 ≤ (⟪b i, A (b i)⟫_ℂ).re := hA.re_inner_nonneg_right (b i)
    have heig : (⟪b i, A (b i)⟫_ℂ).re = lam i := by
      rw [hA.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      norm_num
      rfl
    rwa [heig] at hre
  have htr_pow : ∀ m : ℕ, (LinearMap.trace ℂ S (A ^ m)).re = ∑ i, lam i ^ m := fun m ↦ by
    have hpow : ∀ (i : Fin (Module.finrank ℂ S)) (n : ℕ),
        (A ^ n) (b i) = ((lam i ^ n : ℝ) : ℂ) • b i := fun i n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hA.isSymmetric.apply_eigenvectorBasis rfl i,
          smul_smul]
        exact congrArg (fun c : ℂ ↦ c • b i) (by
          change ((lam i ^ n : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) = ((lam i ^ (n + 1) : ℝ) : ℂ)
          rw [pow_succ, Complex.ofReal_mul])
    have htr : LinearMap.trace ℂ S (A ^ m) = ∑ i, ((lam i ^ m : ℝ) : ℂ) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis (A ^ m) i i = ⟪b i, (A ^ m) (b i)⟫_ℂ := by
        rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
          OrthonormalBasis.repr_apply_apply]
      rw [Matrix.diag_apply, hmat, hpow i m, inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 i]
      simp
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  rw [htr_pow k, show A = A ^ 1 from (pow_one A).symm, htr_pow 1]
  simp_rw [pow_one]
  calc ∑ i, lam i ^ k
      = ∑ i, lam i * lam i ^ (k - 1) := Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    _ ≤ ∑ i, lam i * (∑ j, lam j) ^ (k - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn i)
        exact pow_le_pow_left₀ (hlam_nn i)
          (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (k - 1)
    _ = (∑ i, lam i) ^ k := by
        rw [← Finset.sum_mul]
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']

private lemma momentExpectedTrace_le_pow {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k)
    (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S} (hv : FiniteFrame.IsParseval ℂ v) :
    momentExpectedTrace e v k ≤ (r : ℝ) ^ k := by
  rw [momentExpectedTrace_def]
  have hint_le : ∀ π : Equiv.Perm (Fin (T * r)),
      ∫ Θ : Fin (T * r) → ℝ,
          (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
          ∂uniformPhaseMeasure (T * r) ≤ (r : ℝ) ^ k := fun π ↦ by
    have hpt : ∀ Θ : Fin (T * r) → ℝ,
        (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re ≤ (r : ℝ) ^ k := fun Θ ↦ by
      have hle := re_trace_pow_le_of_isPositive (isPositive_equipartitionVarianceOp e v π Θ) hk
      rwa [trace_equipartitionVarianceOp e hv π Θ, Complex.natCast_re] at hle
    refine (integral_mono (integrable_re_trace_pow_equipartitionVarianceOp e v π k)
      (integrable_const ((r : ℝ) ^ k)) hpt).trans_eq ?_
    simp
  have hsum_le :
      ∑ π : Equiv.Perm (Fin (T * r)),
        ∫ Θ : Fin (T * r) → ℝ,
          (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
          ∂uniformPhaseMeasure (T * r) ≤
        (((T * r)!) : ℝ) * (r : ℝ) ^ k := by
    refine (Finset.sum_le_sum fun π _ ↦ hint_le π).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (((T * r)!) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  field_simp [hfac_pos.ne']

/-- Uniform $k$-th moment upper bound (Section 4.2, Lemma 2): for any Parseval frame
$v : \mathrm{Fin}\,(T r) \to S$ with $1 \le r$, $1 \le T$, and $1 \le k$,
$$F(k) \le 2 \Bigl( r k^k + \frac{k! k^{2 k} r^k}{T} \Bigr).$$ -/
theorem momentExpectedTrace_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hT : 1 ≤ T) (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S}
    (hv : FiniteFrame.IsParseval ℂ v) :
    momentExpectedTrace e v k ≤
      2 * ((r : ℝ) * (k : ℝ) ^ k +
        ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  by_cases h2k : 2 * k ≤ T
  · have hrem := momentExpectedTrace_sub_diag_le hk hr h2k e hv
    have hdiag := sum_inv_pow_mul_multinomial_norm_le hr hk v
      (norm_le_one_of_finiteFrame_isParseval hv)
      (by rw [sum_normSq_eq_finrank_of_finiteFrame_isParseval hv,
        finrank_eq_of_orthonormalBasis e])
    have hM : momentExpectedTrace e v k ≤
        (∑ l ∈ Finset.Icc 1 k, (1 / (r : ℝ) ^ (l - 1)) *
          ∑ κ ∈ multSet (T * r) k l,
            (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i)) +
          2 * ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
      linarith [(abs_le.mp hrem).2]
    have hdiv :
        2 * ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) =
          2 * (((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ)) := by
      ring
    linarith
  · have hT_lt : T < 2 * k := by omega
    have hpow := momentExpectedTrace_le_pow hk e hv
    have hratio : 1 ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k)) / (T : ℝ) := by
      rw [one_le_div hT_pos]
      exact le_factorial_mul_pow_two_mul_of_lt hk hT_lt
    have hrk : (r : ℝ) ^ k ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by
      calc (r : ℝ) ^ k
          = 1 * (r : ℝ) ^ k := (one_mul _).symm
        _ ≤ (((k ! : ℝ) * (k : ℝ) ^ (2 * k)) / (T : ℝ)) * (r : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by ring
    have hnn : (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) ^ k := by positivity
    have herr_nn : 0 ≤ ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) := by positivity
    linarith

/-- Existential uniform $k$-th moment upper bound (Section 4.2, Lemma 2): there exists $c > 0$
such that for all $r \ge 2$, $T \ge 2$, and $1 \le k \le r$,
$F(k) \le c \bigl(r k^k + k! k^{2 k} r^k / T\bigr)$. -/
theorem exists_momentExpectedTrace_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
        {T r k : ℕ}, 2 ≤ r → 2 ≤ T → 1 ≤ k → k ≤ r →
        ∀ (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S}, FiniteFrame.IsParseval ℂ v →
          momentExpectedTrace e v k ≤
            c * ((r : ℝ) * (k : ℝ) ^ k +
              ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ)) := by
  refine ⟨2, by norm_num, fun {S} _ _ _ {T r k} hr hT hk _ e {v} hv ↦ ?_⟩
  exact momentExpectedTrace_le hk (by omega) (by omega) e hv

/-- Quantitative probabilistic existence of a low-variance frame equipartition (Section 4.2,
Proposition 1, explicit constant $c = 64$ and threshold $T_0(r)$): for any $r \ge 2$ and
$T \ge T_0(r)$, every Parseval frame $v : \mathrm{Fin}\,(T r) \to S$ admits a permutation
$\pi^\star$ and phase modifier $\Theta^\star$ such that
$\|\mathcal{L}^{\pi^\star}(\Theta^\star)\|_{\mathrm{op}} < 64 \log r$. -/
theorem exists_perm_phase_opNorm_equipartitionVarianceOp_lt_explicit (r : ℕ) (hr : 2 ≤ r) :
    let k := max 1 (Nat.floor (Real.log r))
    let T₀ := k ! * k ^ (2 * k) * r ^ k + 1
    ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      {T : ℕ}, T₀ ≤ T →
      ∀ (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S}, FiniteFrame.IsParseval ℂ v →
        ∃ (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ),
          ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ < 64 * Real.log r := by
  intro k T₀ S _ _ _ T hT e v hv
  have hk : 1 ≤ k := le_max_left 1 _
  have hr1 : 1 ≤ r := by omega
  have hT1 : 1 ≤ T := le_trans (by dsimp [T₀]; omega) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hlog_pos : 0 < Real.log (r : ℝ) := by
    have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) h2r)
  have hT₀_le : ((k ! : ℝ) * (k : ℝ) ^ (2 * k) * (r : ℝ) ^ k) / (T : ℝ) ≤ 1 := by
    rw [div_le_one hT_pos]
    have hnat : k ! * k ^ (2 * k) * r ^ k ≤ T := (Nat.le_succ _).trans hT
    exact_mod_cast hnat
  have hmom_le : momentExpectedTrace e v k ≤ 4 * (r : ℝ) * (k : ℝ) ^ k := by
    have hm := momentExpectedTrace_le hk hr1 hT1 e hv
    have hrk1 : (1 : ℝ) ≤ (r : ℝ) * (k : ℝ) ^ k := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hk)
      nlinarith
    linarith
  have hstrict : momentExpectedTrace e v k < (64 * Real.log (r : ℝ)) ^ k := by
    refine hmom_le.trans_lt ?_
    by_cases hlog1 : Real.log (r : ℝ) < 1
    · have hfl : Nat.floor (Real.log (r : ℝ)) = 0 := Nat.floor_eq_zero.mpr hlog1
      have hk_eq : k = 1 := by dsimp [k]; rw [hfl]; norm_num
      have hr_lt3 : (r : ℝ) < 3 := by
        calc (r : ℝ) = Real.exp (Real.log (r : ℝ)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp 1 := Real.exp_lt_exp.mpr hlog1
          _ < 3 := Real.exp_one_lt_three
      have hr_eq2 : r = 2 := by
        have hr_lt_nat : r < 3 := by exact_mod_cast hr_lt3
        omega
      rw [hk_eq, hr_eq2]
      push_cast
      rw [pow_one, pow_one, mul_one]
      have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      linarith
    · have h1_le_log : 1 ≤ Real.log (r : ℝ) := le_of_not_gt hlog1
      have hfl_ge1 : 1 ≤ Nat.floor (Real.log (r : ℝ)) := Nat.floor_pos.mpr h1_le_log
      have hk_eq : k = Nat.floor (Real.log (r : ℝ)) := max_eq_right hfl_ge1
      have hk_le_log : (k : ℝ) ≤ Real.log (r : ℝ) := by
        rw [hk_eq]; exact Nat.floor_le hlog_pos.le
      have hlog_lt_k1 : Real.log (r : ℝ) < (k : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.lt_floor_add_one _
      have hr_lt : (r : ℝ) < 3 * (3 : ℝ) ^ k := by
        calc (r : ℝ) = Real.exp (Real.log (r : ℝ)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ((k : ℝ) + 1) := Real.exp_lt_exp.mpr hlog_lt_k1
          _ = Real.exp 1 * (Real.exp 1) ^ k := by
              rw [add_comm, Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 from (mul_one _).symm,
                Real.exp_nat_mul]
          _ < 3 * (3 : ℝ) ^ k := by
              have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
              have hep : (Real.exp 1) ^ k < (3 : ℝ) ^ k :=
                pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
              nlinarith [Real.exp_pos 1, pow_pos (by norm_num : (0 : ℝ) < 3) k]
      have h12_le : (12 : ℝ) ≤ (12 : ℝ) ^ k := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hk)
      have h4r_lt : 4 * (r : ℝ) < (64 : ℝ) ^ k := by
        calc 4 * (r : ℝ) < 4 * (3 * (3 : ℝ) ^ k) := by linarith
          _ = 12 * (3 : ℝ) ^ k := by ring
          _ ≤ (12 : ℝ) ^ k * (3 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right h12_le (by positivity)
          _ = (36 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          _ < (64 : ℝ) ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      have hk_pow : (k : ℝ) ^ k ≤ (Real.log (r : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_log k
      calc 4 * (r : ℝ) * (k : ℝ) ^ k
          < (64 : ℝ) ^ k * (k : ℝ) ^ k := mul_lt_mul_of_pos_right h4r_lt (by positivity)
        _ ≤ (64 : ℝ) ^ k * (Real.log (r : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hk_pow (by positivity)
        _ = (64 * Real.log (r : ℝ)) ^ k := by rw [mul_pow]
  by_contra hnot
  push Not at hnot
  have hconst_int : ∫ _Θ : Fin (T * r) → ℝ, (64 * Real.log (r : ℝ)) ^ k
      ∂uniformPhaseMeasure (T * r) = (64 * Real.log (r : ℝ)) ^ k := by
    simp
  have hpi_ge : ∀ π : Equiv.Perm (Fin (T * r)),
      (64 * Real.log (r : ℝ)) ^ k ≤
        ∫ Θ : Fin (T * r) → ℝ,
          ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k
          ∂uniformPhaseMeasure (T * r) := fun π ↦ by
    rw [← hconst_int]
    refine integral_mono (integrable_const _)
      (integrable_opNorm_pow_equipartitionVarianceOp e v π k) fun Θ ↦ ?_
    exact pow_le_pow_left₀ (by positivity) (hnot π Θ) k
  have hsum_ge :
      (((T * r)!) : ℝ) * (64 * Real.log (r : ℝ)) ^ k ≤
        ∑ π : Equiv.Perm (Fin (T * r)),
          ∫ Θ : Fin (T * r) → ℝ,
            ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k
            ∂uniformPhaseMeasure (T * r) := by
    have hcard : (((T * r)!) : ℝ) * (64 * Real.log (r : ℝ)) ^ k =
        ∑ _π : Equiv.Perm (Fin (T * r)), (64 * Real.log (r : ℝ)) ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hcard]
    exact Finset.sum_le_sum fun π _ ↦ hpi_ge π
  have hfac_pos : (0 : ℝ) < (((T * r)!) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp_ge :
      (64 * Real.log (r : ℝ)) ^ k ≤
        (1 / (((T * r)!) : ℝ)) *
          ∑ π : Equiv.Perm (Fin (T * r)),
            ∫ Θ : Fin (T * r) → ℝ,
              ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k
              ∂uniformPhaseMeasure (T * r) := by
    calc (64 * Real.log (r : ℝ)) ^ k
        = (1 / (((T * r)!) : ℝ)) * ((((T * r)!) : ℝ) * (64 * Real.log (r : ℝ)) ^ k) := by
          field_simp [hfac_pos.ne']
      _ ≤ (1 / (((T * r)!) : ℝ)) * _ :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hle_mom := hexp_ge.trans
    (expectation_opNorm_pow_equipartitionVarianceOp_le_momentExpectedTrace e v hk)
  linarith

/-- Probabilistic existence of a low-variance frame equipartition (Section 4.2, Proposition 1):
there exists a universal constant $c > 0$ such that for all $r \ge 2$ there exists $T_0 \ge 1$
such that for every $T \ge T_0$, every finite-dimensional complex Hilbert space $S$ with
orthonormal basis $e : \mathrm{Fin}\,r \to S$, and every Parseval frame $v : \mathrm{Fin}\,(T r)
\to S$, there exist a permutation $\pi^\star \in S_{T r}$ and phase modifier
$\Theta^\star \in \mathbb{R}^{T r}$ satisfying
$\|\mathcal{L}^{\pi^\star}(\Theta^\star)\|_{\mathrm{op}} < c \log r$. -/
theorem exists_perm_phase_opNorm_equipartitionVarianceOp_lt :
    ∃ c : ℝ, 0 < c ∧
      ∀ (r : ℕ), 2 ≤ r → ∃ T₀ : ℕ, 1 ≤ T₀ ∧
        ∀ (T : ℕ), T₀ ≤ T →
          ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
            (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S}, FiniteFrame.IsParseval ℂ v →
            ∃ (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ),
              ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ < c * Real.log r := by
  refine ⟨64, by norm_num, fun r hr ↦ ?_⟩
  let k := max 1 (Nat.floor (Real.log r))
  let T₀ := k ! * k ^ (2 * k) * r ^ k + 1
  refine ⟨T₀, by dsimp [T₀]; omega, fun T hT {S} _ _ _ e {v} hv ↦ ?_⟩
  exact exists_perm_phase_opNorm_equipartitionVarianceOp_lt_explicit r hr hT e hv

end VarianceOperatorBound

end Papers.arxiv_2412_12413
