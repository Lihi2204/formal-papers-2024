module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeAnticoncentration
public import PaperLib.Combinatorics.Additive.CubeEquidistribution
public import PaperLib.Combinatorics.Additive.SumsetThreshold

import Papers.arxiv_2405_04391.SunflowerBalls

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Greedy Separation-or-Ball Dichotomy and Fixed-`ε` Density Bound (`arXiv:2405.04391v1`)

This module formalizes the greedy maximal separated-subset dichotomy and quantitative fixed-`ε`
density bound in Section 3.3 (`lines 302–312`) of Thomas Karam, *On small densities defined without
pseudorandomness* (`arXiv:2405.04391v1`).

Given any finite family `φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` over a prime field
`ZMod p`, selecting a maximal `(r + 1)`-separated subset `M ⊆ Fin k` yields a sharp structural
dichotomy: either `|M| ≥ u` (giving a `u`-element `(r + 1)`-separated subfamily controlled by
Fourier equidistribution), or `|M| < u` and every `φ i` lies within support distance `r` of the
subspace spanned by `{φ j : j ∈ M}`, so pigeonhole over the at most `p ^ (u - 1) ≤ p ^ u` linear
combinations extracts a support ball of radius `r` containing at least `k / p ^ u` forms (controlled
by Erdős–Rado sunflower extraction).

## Main declarations

* `Papers.arxiv_2405_04391.exists_separated_sub_or_ball_partition`: greedy maximal
  `(r + 1)`-separated subset dichotomy yielding either a `u`-element `(r + 1)`-separated subfamily
  or a radius-`r` support ball covering at least `k / p ^ u` forms.
* `Papers.arxiv_2405_04391.cubeDensity_le_eps_of_sep_and_k_ge`: quantitative Section 3.3 density
  bound `≤ ε` when `k ≥ p ^ u * p ^ r * r! * (β⁻¹ * log (p / ε) + 2) ^ (r + 1)` under pairwise
  translation-invariant sumset-threshold separation.

## Source correspondence

* Section 3.3, greedy maximal `(r + 1)`-separated subset argument (`lines 302–309`) ↔
  `Papers.arxiv_2405_04391.exists_separated_sub_or_ball_partition`.
* Section 3.3, equation (8) and fixed-`ε` bound (`lines 310–312`) ↔
  `Papers.arxiv_2405_04391.cubeDensity_le_eps_of_sep_and_k_ge`.

## Formalization Notes

* On `line 312` (equation (8)) of `arXiv:2405.04391v1`, the displayed sufficiency threshold
  writes `k ≤ p ^ u p ^ r r! (β(p, S)⁻¹ log(p ε⁻¹) + 2) ^ r` with `≤` reversed for `≥` and exponent
  `r` in place of `r + 1` (matching Proposition 3.2); `cubeDensity_le_eps_of_sep_and_k_ge` proves
  the bound `≤ ε` under the lower bound `p ^ u * p ^ r * r! * (β⁻¹ * log (p / ε) + 2) ^ (r + 1) ≤ k`
  and pairwise `Finset.transSumsetThreshold` separation. See `README.md#formalization-notes`
  and `Papers/arxiv_2405_04391/Errata.lean`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function LinearMap
open scoped BigOperators

/-! ### Greedy Separated-Subset vs. Ball-Partition Dichotomy -/

section GreedyDichotomy

private lemma exists_ball_center_of_maximal_separated {p n k r : ℕ} [Fact p.Prime]
    (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    {M : Finset (Fin k)} (hM_sep : IsSeparated (r + 1) (fun i : M ↦ φ i.1))
    (hM_max : ∀ S : Finset (Fin k), IsSeparated (r + 1) (fun i : S ↦ φ i.1) →
      S.card ≤ M.card)
    (i : Fin k) :
    ∃ a : M → ZMod p, (φ i - ∑ j : M, a j • φ j.1).zmodSupport.card ≤ r := by
  classical
  by_cases hiM : i ∈ M
  · refine ⟨Pi.single ⟨i, hiM⟩ 1, ?_⟩
    have hsum : (∑ j : M, Pi.single (M := fun _ ↦ ZMod p) ⟨i, hiM⟩ 1 j • φ j.1) = φ i := by
      rw [Finset.sum_eq_single ⟨i, hiM⟩]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ (⟨i, hiM⟩ : M)) h
    rw [hsum, sub_self, zmodSupport_zero, Finset.card_empty]
    exact Nat.zero_le r
  · have hnot : ¬ IsSeparated (r + 1) (fun j : (insert i M : Finset (Fin k)) ↦ φ j.1) := by
      intro hsep
      have hle := hM_max (insert i M) hsep
      rw [Finset.card_insert_of_notMem hiM] at hle
      omega
    rw [isSeparated_iff] at hnot
    push Not at hnot
    obtain ⟨b, hb_ne, hb_lt⟩ := hnot
    let B : Fin k → ZMod p := fun t ↦ if ht : t ∈ insert i M then b ⟨t, ht⟩ else 0
    have hsum_ins :
        (∑ j : (insert i M : Finset (Fin k)), b j • φ j.1) = B i • φ i + ∑ t ∈ M, B t • φ t := by
      have h1 : (∑ j : (insert i M : Finset (Fin k)), b j • φ j.1) =
          ∑ t ∈ insert i M, B t • φ t := by
        rw [← Finset.sum_attach (insert i M) fun t ↦ B t • φ t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [B]
        rw [dite_eq_left j.2]
      rw [h1, Finset.sum_insert hiM]
    have hBi_ne : B i ≠ 0 := by
      intro hBi0
      let b' : M → ZMod p := fun j ↦ b ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      have hb'_ne : b' ≠ 0 := by
        intro hb'0
        apply hb_ne
        ext ⟨t, ht⟩
        rcases Finset.mem_insert.mp ht with rfl | htM
        · simpa [B] using hBi0
        · simpa [b'] using congrFun hb'0 ⟨t, htM⟩
      have hsum_M : (∑ j : M, b' j • φ j.1) = ∑ t ∈ M, B t • φ t := by
        rw [← Finset.sum_attach M fun t ↦ B t • φ t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [B, b']
        rw [dite_eq_left (Finset.mem_insert_of_mem j.2)]
      have hlt' : (∑ j : M, b' j • φ j.1).zmodSupport.card < r + 1 := by
        rwa [hsum_M, ← zero_add (∑ t ∈ M, B t • φ t), ← zero_smul (ZMod p) (φ i), ← hBi0,
          ← hsum_ins]
      exact (Nat.not_le_of_lt hlt') ((isSeparated_iff _ _).mp hM_sep b' hb'_ne)
    let c : ZMod p := B i
    let a : M → ZMod p := fun j ↦ -(c⁻¹ * B j.1)
    refine ⟨a, ?_⟩
    have hsmul_eq :
        c • (φ i - ∑ j : M, a j • φ j.1) = ∑ j : (insert i M : Finset (Fin k)), b j • φ j.1 := by
      have hsum_M : (∑ j : M, (-(c * a j)) • φ j.1) = ∑ t ∈ M, B t • φ t := by
        rw [← Finset.sum_attach M fun t ↦ B t • φ t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hca : -(c * a j) = B j.1 := by
          dsimp only [a]
          rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hBi_ne, one_mul]
        rw [hca]
      rw [smul_sub, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp_rw [smul_smul, ← neg_smul]
      rw [hsum_M, ← hsum_ins]
    have hsupp_eq : (φ i - ∑ j : M, a j • φ j.1).zmodSupport =
        (∑ j : (insert i M : Finset (Fin k)), b j • φ j.1).zmodSupport := by
      rw [← hsmul_eq, zmodSupport_smul hBi_ne]
    rw [hsupp_eq]
    exact Nat.le_of_lt_succ hb_lt

private lemma exists_ball_partition_of_lt {p n k u r : ℕ} [Fact p.Prime]
    (hu : 1 ≤ u) (hk : 1 ≤ k) (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    {M : Finset (Fin k)} (hMu : M.card < u)
    (hcov : ∀ i : Fin k, ∃ a : M → ZMod p, (φ i - ∑ j : M, a j • φ j.1).zmodSupport.card ≤ r) :
    ∃ (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (J : Finset (Fin k)),
      k ≤ p ^ u * J.card ∧ ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r := by
  classical
  let g : Fin k → (M → ZMod p) := fun i ↦ (hcov i).choose
  have hg_spec : ∀ i : Fin k, (φ i - ∑ j : M, g i j • φ j.1).zmodSupport.card ≤ r :=
    fun i ↦ (hcov i).choose_spec
  let fib : (M → ZMod p) → Finset (Fin k) := fun a ↦ Finset.univ.filter fun i ↦ g i = a
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (M → ZMod p))
    (fun a ↦ (fib a).card) ⟨g ⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨∑ j : M, a₀ j • φ j.1, fib a₀, ?_, fun i hi ↦ ?_⟩
  · have hpart : (Finset.univ : Finset (Fin k)).card =
        ∑ a ∈ (Finset.univ : Finset (M → ZMod p)), (fib a).card :=
      Finset.card_eq_sum_card_fiberwise fun i _ ↦ Finset.mem_univ (g i)
    have hsum_le : ∑ a ∈ (Finset.univ : Finset (M → ZMod p)), (fib a).card ≤
        (Finset.univ : Finset (M → ZMod p)).card * (fib a₀).card := by
      refine (Finset.sum_le_sum fun a ha ↦ ha₀_max a ha).trans_eq ?_
      rw [Finset.sum_const, smul_eq_mul]
    have hcard_fn : (Finset.univ : Finset (M → ZMod p)).card = p ^ M.card := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have hpow_le : p ^ M.card ≤ p ^ u := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      calc
        p ^ M.card ≤ p ^ (u - 1) := Nat.pow_le_pow_right hp_pos (Nat.le_pred_of_lt hMu)
        _ ≤ p * p ^ (u - 1) := Nat.le_mul_of_pos_left _ hp_pos
        _ = p ^ u := by rw [← pow_succ', Nat.sub_add_cancel hu]
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ ≤ (Finset.univ : Finset (M → ZMod p)).card * (fib a₀).card := hpart ▸ hsum_le
      _ = p ^ M.card * (fib a₀).card := by rw [hcard_fn]
      _ ≤ p ^ u * (fib a₀).card := Nat.mul_le_mul_right _ hpow_le
  · have hgi : g i = a₀ := (Finset.mem_filter.mp hi).2
    simpa [hgi] using hg_spec i

/-- Greedy maximal `(r + 1)`-separated subset dichotomy: given `1 ≤ u`, `1 ≤ k`, and a family
`φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` over a prime field `ZMod p`, either there is
a `u`-element subset `I ⊆ Finset.univ` on which `φ` is `(r + 1)`-separated, or there exist a
center `φ₀` and a subset `J : Finset (Fin k)` with `k ≤ p ^ u * J.card` such that every `φ i`
(`i ∈ J`) lies within coordinate support distance `r` of `φ₀`. -/
theorem exists_separated_sub_or_ball_partition {p n k u : ℕ} [Fact p.Prime]
    (hu : 1 ≤ u) (hk : 1 ≤ k) (r : ℕ)
    (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (∃ I : Finset (Fin k), I.card = u ∧ IsSeparated (r + 1) (fun i : I ↦ φ i.1)) ∨
      ∃ (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (J : Finset (Fin k)),
        k ≤ p ^ u * J.card ∧ ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r := by
  let 𝒞 : Finset (Finset (Fin k)) := by
    classical
    exact (Finset.univ : Finset (Fin k)).powerset.filter fun S ↦
      IsSeparated (r + 1) (fun i : S ↦ φ i.1)
  have h_empty : (∅ : Finset (Fin k)) ∈ 𝒞 := by
    classical
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isSeparated_of_isEmpty (r + 1) _⟩
  obtain ⟨M, hM_mem, hM_max⟩ := 𝒞.exists_max_image Finset.card ⟨∅, h_empty⟩
  have hM_sep : IsSeparated (r + 1) (fun i : M ↦ φ i.1) := by
    classical
    exact (Finset.mem_filter.mp hM_mem).2
  by_cases hMu : u ≤ M.card
  · obtain ⟨I, hIM, hI_card⟩ := Finset.exists_subset_card_eq hMu
    let f : I → M := fun i ↦ ⟨i.1, hIM i.2⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : M → Fin k) h)
    have hcomp : IsSeparated (r + 1) ((fun i : M ↦ φ i.1) ∘ f) :=
      IsSeparated.comp_injective hM_sep hf_inj
    have hI_sep : IsSeparated (r + 1) (fun i : I ↦ φ i.1) := by
      simpa [Function.comp_def] using hcomp
    exact Or.inl ⟨I, hI_card, hI_sep⟩
  · have hcov : ∀ i : Fin k,
        ∃ a : M → ZMod p, (φ i - ∑ j : M, a j • φ j.1).zmodSupport.card ≤ r :=
      exists_ball_center_of_maximal_separated φ hM_sep fun S hS ↦ by
        classical
        exact hM_max S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)
    exact Or.inr (exists_ball_partition_of_lt hu hk φ (M := M) (r := r)
      (Nat.lt_of_not_ge hMu) hcov)

end GreedyDichotomy

/-! ### Quantitative Section 3.3 Bound -/

section QuantitativeBound

private lemma log_div_eps_pos {p : ℕ} [Fact p.Prime] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1) :
    0 < Real.log ((p : ℝ) / ε) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hlt2 : ε < 2 := hε1.trans_lt (div_lt_self two_pos (by linarith [Real.exp_one_gt_two]))
  exact Real.log_pos ((one_lt_div hε0).mpr (hlt2.trans_le hp2))

/-- Quantitative Fourier equidistribution bound for the separated-subset branch of Section 3.3:
for `0 < ε ≤ 2 / Real.exp 1`, `u = ⌈p * log (2 / ε)⌉₊`, `r = ⌊5 * p ^ 4 * log (2 / ε)⌋₊`, if `φ`
contains a `u`-element `(r + 1)`-separated subset `I`, then the cube density is at most `ε`. -/
theorem cubeDensity_le_eps_of_separated_sub {p n k u r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ t, E t ≠ Finset.univ)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1)
    (hu : u = Nat.ceil ((p : ℝ) * Real.log (2 / ε)))
    (hr : r = Nat.floor (5 * (p : ℝ) ^ 4 * Real.log (2 / ε)))
    {I : Finset (Fin k)} (hI_card : I.card = u)
    (hI_sep : IsSeparated (r + 1) (fun i : I ↦ φ i.1)) :
    Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hL_ge : 1 ≤ Real.log (2 / ε) := by
    have hdiv : Real.exp 1 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by
      simpa [mul_comm] using (le_div_iff₀ (Real.exp_pos 1)).mp hε1)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hdiv
  let e : I ≃ Fin u := I.equivFin.trans (finCongr hI_card)
  let φ_sub : Fin u → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun j ↦ φ (e.symm j).1
  let E_sub : Fin u → Finset (ZMod p) := fun j ↦ E (e.symm j).1
  have hsep_sub : IsSeparated (r + 1) φ_sub := hI_sep.comp_injective e.symm.injective
  have hmono : Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
      Finset.cubeDensity S (fun x ↦ ∀ j, φ_sub j x ∈ E_sub j) :=
    Finset.cubeDensity_mono fun _ _ hx j ↦ hx (e.symm j).1
  have hbound := cubeDensity_forall_mem_le_of_isSeparated hS hsep_sub (fun j ↦ hE (e.symm j).1)
  have hu_lt : (u : ℝ) < (p : ℝ) * Real.log (2 / ε) + 1 := by
    rw [hu]; exact Nat.ceil_lt_add_one (by positivity)
  have hr_lt : 5 * (p : ℝ) ^ 4 * Real.log (2 / ε) < (r : ℝ) + 1 := by
    rw [hr]; exact Nat.lt_floor_add_one _
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) :=
    (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
  have hpow_le : (1 - (p : ℝ)⁻¹ ^ 2) ^ (r + 1) ≤ (p : ℝ)⁻¹ ^ u := by
    have hu_le_mul : (u : ℝ) ≤ 2 * (p : ℝ) * Real.log (2 / ε) := by nlinarith
    have hlog_cmp : (u : ℝ) * Real.log (p : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ 2 := by
      have hmul_p2 : (u : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) := by
        calc
          (u : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ 2
              ≤ (2 * (p : ℝ) * Real.log (2 / ε)) * (p : ℝ) * (p : ℝ) ^ 2 := by gcongr
          _ = 2 * (p : ℝ) ^ 4 * Real.log (2 / ε) := by ring
          _ ≤ 5 * (p : ℝ) ^ 4 * Real.log (2 / ε) := by nlinarith [pow_pos hp_pos 4]
          _ ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; exact hr_lt.le
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp_pos 2)]
      exact hmul_p2
    have hbase0 : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
      have hinv : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
      nlinarith [inv_nonneg.mpr hp_pos.le]
    have hbase_exp : 1 - (p : ℝ)⁻¹ ^ 2 ≤ Real.exp (-((p : ℝ)⁻¹ ^ 2)) := by
      linarith [Real.add_one_le_exp (-((p : ℝ)⁻¹ ^ 2))]
    calc
      (1 - (p : ℝ)⁻¹ ^ 2) ^ (r + 1)
          ≤ (Real.exp (-((p : ℝ)⁻¹ ^ 2))) ^ (r + 1) := pow_le_pow_left₀ hbase0 hbase_exp _
      _ = Real.exp (-(((r + 1 : ℕ) : ℝ) * (p : ℝ)⁻¹ ^ 2)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((u : ℝ) * Real.log (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-Real.log (p : ℝ))) ^ u := by rw [← Real.exp_nat_mul]; ring_nf
      _ = (p : ℝ)⁻¹ ^ u := by rw [Real.exp_neg, Real.exp_log hp_pos]
  have hp_sub_nonneg : 0 ≤ (p - 1 : ℝ) := by linarith
  have h1m_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
    have hinv : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hcomb : (p - 1 : ℝ) ^ u * ((p : ℝ)⁻¹ ^ u + (1 - (p : ℝ)⁻¹ ^ 2) ^ (r + 1)) ≤
      2 * (1 - (p : ℝ)⁻¹) ^ u := by
    calc
      (p - 1 : ℝ) ^ u * ((p : ℝ)⁻¹ ^ u + (1 - (p : ℝ)⁻¹ ^ 2) ^ (r + 1))
          ≤ (p - 1 : ℝ) ^ u * ((p : ℝ)⁻¹ ^ u + (p : ℝ)⁻¹ ^ u) := by gcongr
      _ = 2 * ((p - 1 : ℝ) * (p : ℝ)⁻¹) ^ u := by rw [mul_pow]; ring
      _ = 2 * (1 - (p : ℝ)⁻¹) ^ u := by congr 2; field_simp [hp_pos.ne']
  have hexp_u : 2 * (1 - (p : ℝ)⁻¹) ^ u ≤ ε := by
    have h1m_exp : 1 - (p : ℝ)⁻¹ ≤ Real.exp (-(p : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (-(p : ℝ)⁻¹)]
    have hu_ge_mul : (p : ℝ) * Real.log (2 / ε) ≤ (u : ℝ) := by
      rw [hu]; exact Nat.le_ceil _
    have hdiv_le : -((u : ℝ) / (p : ℝ)) ≤ -Real.log (2 / ε) := by
      rw [neg_le_neg_iff, le_div_iff₀ hp_pos]; linarith
    calc
      2 * (1 - (p : ℝ)⁻¹) ^ u ≤ 2 * (Real.exp (-(p : ℝ)⁻¹)) ^ u := by gcongr
      _ = 2 * Real.exp (-((u : ℝ) / (p : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 2 * Real.exp (-Real.log (2 / ε)) := by gcongr
      _ = ε := by
          rw [Real.exp_neg, Real.exp_log (div_pos two_pos hε0), inv_div]
          field_simp
  exact hmono.trans (hbound.trans (hcomb.trans hexp_u))

private lemma cubeDensity_le_eps_of_ball_partition {p n k u r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ t, E t ≠ Finset.univ)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1)
    (hk_ge : (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) *
      ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log (p / ε) + 2) ^ (r + 1) ≤ (k : ℝ))
    (hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
        (φ j - φ i).zmodSupport.card)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} {J : Finset (Fin k)}
    (hJ_card : k ≤ p ^ u * J.card) (hJ_supp : ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r) :
    Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hβ_pos : 0 < Finset.minNonzeroCubeProb p S := Finset.minNonzeroCubeProb_pos hS
  have hlog_pos : 0 < Real.log ((p : ℝ) / ε) := log_div_eps_pos hε0 hε1
  let A : ℝ := (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2
  have hA_nonneg : 0 ≤ A := by positivity
  have hmono : Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
      Finset.cubeDensity S (fun x ↦ ∀ i ∈ J, φ i x ∈ E i) :=
    Finset.cubeDensity_mono fun _ _ hx i _ ↦ hx i
  have hball := cubeDensity_mem_le_of_ball hS (fun i _ ↦ hE i) hJ_supp fun i _ j _ hij ↦
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Finset.sup_mono (Finset.subset_univ J))) 1).trans
      (hsep i j hij)
  have hJ_cardR : (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) * A ^ (r + 1) ≤
      (p : ℝ) ^ u * (J.card : ℝ) := hk_ge.trans (by exact_mod_cast hJ_card)
  have hpow_A : A ^ (r + 1) ≤ (J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ)) := by
    have hpu_pos : (0 : ℝ) < (p : ℝ) ^ u := pow_pos hp_pos u
    have hD_pos : 0 < (p : ℝ) ^ r * (r.factorial : ℝ) :=
      mul_pos (pow_pos hp_pos r) (by exact_mod_cast Nat.factorial_pos r)
    have h1 : (p : ℝ) ^ r * (r.factorial : ℝ) * A ^ (r + 1) ≤ (J.card : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hpu_pos
      simpa [mul_assoc] using hJ_cardR
    exact (le_div_iff₀ hD_pos).mpr (by linarith)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hroot_le : A ≤ ((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
      (1 / ((r + 1 : ℕ) : ℝ)) := by
    have hpow_rpow : (A ^ (r + 1)) ^ (1 / ((r + 1 : ℕ) : ℝ)) = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg, mul_one_div_cancel hr1_pos.ne',
        Real.rpow_one]
    rw [← hpow_rpow]
    exact Real.rpow_le_rpow (pow_nonneg hA_nonneg _) hpow_A (by positivity)
  have hexp_arg : -Finset.minNonzeroCubeProb p S *
      (((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
        (1 / ((r + 1 : ℕ) : ℝ)) - 2) ≤ Real.log (ε / (p : ℝ)) := by
    have hsub : (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) ≤
        ((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^ (1 / ((r + 1 : ℕ) : ℝ)) - 2 := by
      dsimp only [A] at hroot_le; linarith
    calc
      -Finset.minNonzeroCubeProb p S *
          (((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
            (1 / ((r + 1 : ℕ) : ℝ)) - 2)
          ≤ -Finset.minNonzeroCubeProb p S *
              ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε)) := by
            rw [neg_mul, neg_mul, neg_le_neg_iff]
            exact mul_le_mul_of_nonneg_left hsub hβ_pos.le
      _ = -Real.log ((p : ℝ) / ε) := by
          rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
      _ = Real.log (ε / (p : ℝ)) := by rw [← Real.log_inv, inv_div]
  have hexp_le : (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
      (((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
        (1 / ((r + 1 : ℕ) : ℝ)) - 2)) ≤ ε := by
    calc
      (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
          (((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
            (1 / ((r + 1 : ℕ) : ℝ)) - 2))
          ≤ (p : ℝ) * Real.exp (Real.log (ε / (p : ℝ))) := by gcongr
      _ = (p : ℝ) * (ε / (p : ℝ)) := by rw [Real.exp_log (div_pos hε0 hp_pos)]
      _ = ε := mul_div_cancel₀ ε hp_pos.ne'
  exact hmono.trans (hball.trans hexp_le)

/-- Quantitative density bound combining Fourier equidistribution and ball-to-sunflower
extraction: for `0 < ε ≤ 2 / Real.exp 1`, `u = ⌈p * log (2 / ε)⌉₊`, and
`r = ⌊5 * p ^ 4 * log (2 / ε)⌋₊`, if
`k ≥ p ^ u * p ^ r * r! * (β⁻¹ * log (p / ε) + 2) ^ (r + 1)` (where `β = minNonzeroCubeProb p S`)
and every pair of distinct forms has support distance at least `2 * max_t L*(S, E_t) - 1`, then
the cube density of `∀ i, φ i x ∈ E i` on `S ^ n` (`2 ≤ |S|`) is at most `ε`. -/
theorem cubeDensity_le_eps_of_sep_and_k_ge {p n k : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ t, E t ≠ Finset.univ)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 2 / Real.exp 1)
    {u r : ℕ} (hu : u = Nat.ceil ((p : ℝ) * Real.log (2 / ε)))
    (hr : r = Nat.floor (5 * (p : ℝ) ^ 4 * Real.log (2 / ε)))
    (hk_ge : (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) *
      ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log (p / ε) + 2) ^ (r + 1) ≤ (k : ℝ))
    (hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
        (φ j - φ i).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ ε := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hL_ge : 1 ≤ Real.log (2 / ε) := by
    have hdiv : Real.exp 1 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by
      simpa [mul_comm] using (le_div_iff₀ (Real.exp_pos 1)).mp hε1)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hdiv
  have hu_ge : 1 ≤ u := by
    rw [hu]
    exact Nat.one_le_cast.mp ((by nlinarith : (1 : ℝ) ≤ (p : ℝ) * Real.log (2 / ε)).trans
      (Nat.le_ceil _))
  have hβ_pos : 0 < Finset.minNonzeroCubeProb p S := Finset.minNonzeroCubeProb_pos hS
  have hlog_pos : 0 < Real.log ((p : ℝ) / ε) := log_div_eps_pos hε0 hε1
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ u := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (p : ℝ) ^ r := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h4_base : 1 ≤ (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2 := by
      have hmul_nonneg : 0 ≤ (Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) := by
        positivity
      linarith
    have h4 : (1 : ℝ) ≤ ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2) ^
        (r + 1) := one_le_pow₀ h4_base
    have h12 : (1 : ℝ) ≤ (p : ℝ) ^ u * (p : ℝ) ^ r := one_le_mul_of_one_le_of_one_le h1 h2
    have h123 : (1 : ℝ) ≤ (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) :=
      one_le_mul_of_one_le_of_one_le h12 h3
    have hmul : (1 : ℝ) ≤ (p : ℝ) ^ u * (p : ℝ) ^ r * (r.factorial : ℝ) *
        ((Finset.minNonzeroCubeProb p S)⁻¹ * Real.log ((p : ℝ) / ε) + 2) ^ (r + 1) :=
      one_le_mul_of_one_le_of_one_le h123 h4
    exact hmul.trans hk_ge
  have hk1 : 1 ≤ k := Nat.one_le_cast.mp hk_ge_one
  rcases exists_separated_sub_or_ball_partition hu_ge hk1 r φ with
    ⟨I, hI_card, hI_sep⟩ | ⟨φ₀, J, hJ_card, hJ_supp⟩
  · exact cubeDensity_le_eps_of_separated_sub hS hE hε0 hε1 hu hr hI_card hI_sep
  · exact cubeDensity_le_eps_of_ball_partition hS hE hε0 hε1 hk_ge hsep hJ_card hJ_supp

end QuantitativeBound

end Papers.arxiv_2405_04391
