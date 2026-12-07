module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.GroupRIS

/-!
# Optimal Dual-Polarized BD-RIS Architectures and Pareto Frontier (`arXiv:2412.16097v2`)

Formalizes the `Finpartition` theory of Section IV of Nerini and Clerckx, *Dual-Polarized Beyond
Diagonal RIS*: Pareto-optimal received power `paretoReceivedPower`, optimal partition predicate
`IsOptimalParetoPartition`, canonical construction `canonicalParetoFinpartition`, Eq. (25)
quadratic expansion and linear-term counterexample, Proposition 2 for unconstrained (`N - n ≤
P.parts.card`) and fixed (`P.parts.card = N - n`)
`Finpartition`s, and the `groupCircuitComplexity P ≤ N + n` bridge lemmas, under standard Lean
axioms.

## Formalization Notes

- In Section IV, `\label{eq:Q4}` (`main.tex:420`) prints $2n(1-\chi)n_h$ instead of
  $2n(1-\chi)^2 n_h$; the exact identity (`polar_count_prod_eq_sub_sq`), disproof
  (`polar_count_prod_ne_uncorrected_linear_term`), and counterexample at `n=1, χ=1/2`
  (`polar_count_prod_uncorrected_counterexample`) are proved below, matching `main.tex:423–425`.
-/

public section
namespace Papers.arxiv_2412_16097
open scoped ComplexConjugate Matrix
private theorem two_mul_div_two {N : ℕ} (hN : Even N) : 2 * (N / 2) = N := by
  rcases hN with ⟨k, rfl⟩; omega
private noncomputable abbrev ch := polarizedChannel

/-! ## Section 1: Pareto-Optimal Received Power and Partition Characterization -/
/-- Pareto-optimal power $P_R^{(n)} = (n(1+\chi) + (N-2n)\sqrt{\chi})^2$. -/
noncomputable def paretoReceivedPower (N n : ℕ) (χ : ℝ) : ℝ :=
  ((n : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (n : ℝ)) * Real.sqrt χ) ^ 2

/-- Unfolding lemma for `paretoReceivedPower`. -/
theorem paretoReceivedPower_def (N n : ℕ) (χ : ℝ) : paretoReceivedPower N n χ =
    ((n : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (n : ℝ)) * Real.sqrt χ) ^ 2 := by
  unfold paretoReceivedPower; rfl

/-- Optimal Pareto partition of order `n`: `n` opposite-polarized pairs and `N - 2n` singletons. -/
def IsOptimalParetoPartition {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (n : ℕ) : Prop :=
  (P.parts.filter (IsOppositePolarizedGroup N)).card = n ∧
    (P.parts.filter (fun S ↦ S.card = 1)).card = N - 2 * n

/-- Unfolding lemma for `IsOptimalParetoPartition`. -/
theorem isOptimalParetoPartition_def {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (n : ℕ) : IsOptimalParetoPartition P n = ((P.parts.filter (IsOppositePolarizedGroup N)).card = n
      ∧ (P.parts.filter (fun S ↦ S.card = 1)).card = N - 2 * n) := by
  unfold IsOptimalParetoPartition; rfl

private theorem disjoint_opp_sing {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    Disjoint (P.parts.filter (IsOppositePolarizedGroup N)) (P.parts.filter (·.card = 1)) := by
  rw [Finset.disjoint_left]; intro S h2 h1
  have := ((isOppositePolarizedGroup_def N S).mp (Finset.mem_filter.mp h2).2).1
  have := (Finset.mem_filter.mp h1).2; omega
private theorem sum_nonSing_add_sing {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    (∑ S ∈ P.parts.filter (¬ ·.card = 1), S.card) + (P.parts.filter (·.card = 1)).card = N := by
  have h1 := (Finset.sum_filter_add_sum_filter_not P.parts (·.card = 1) Finset.card).trans
    (by simpa using P.sum_card_parts)
  have h2 : ∑ S ∈ P.parts.filter (·.card = 1), S.card = (P.parts.filter (·.card = 1)).card := by
    rw [Finset.sum_congr rfl fun (_ : Finset (Fin N)) h ↦ (Finset.mem_filter.mp h).2]; simp
  omega
private theorem two_mul_le_sum_nonSing {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N))) :
    2 * (P.parts.filter (¬ ·.card = 1)).card ≤ ∑ S ∈ P.parts.filter (¬ ·.card = 1), S.card :=
  (Finset.sum_le_sum fun S hS ↦ by
    have := one_le_card_of_mem_parts P (Finset.mem_filter.mp hS).1
    have := (Finset.mem_filter.mp hS).2; omega :
    ∑ _S ∈ P.parts.filter (¬ ·.card = 1), 2 ≤ _).trans_eq' (by simp [mul_comm])
private theorem parts_eq_opp_union_sing {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n) :
    P.parts = P.parts.filter (IsOppositePolarizedGroup N) ∪ P.parts.filter (·.card = 1) := by
  rw [isOptimalParetoPartition_def] at hP
  set S₂ := P.parts.filter (IsOppositePolarizedGroup N); set S₁ := P.parts.filter (·.card = 1)
  have hsub : S₂ ∪ S₁ ⊆ P.parts := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have h2 : ∑ S ∈ S₂, S.card = 2 * n := by
    rw [Finset.sum_congr rfl fun S hS ↦ ((isOppositePolarizedGroup_def N S).mp
      (Finset.mem_filter.mp hS).2).1, Finset.sum_const, smul_eq_mul, hP.1, mul_comm]
  have h1 : ∑ S ∈ S₁, S.card = N - 2 * n := by
    rw [Finset.sum_congr rfl fun (_ : Finset (Fin N)) h ↦ (Finset.mem_filter.mp h).2]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hP.2
  have h0 := (Finset.sum_sdiff hsub (f := Finset.card)).trans (by simpa using P.sum_card_parts)
  rw [Finset.sum_union (disjoint_opp_sing P), h2, h1] at h0
  have hrem := Finset.sum_eq_zero_iff.mp (by omega : ∑ S ∈ P.parts \ (S₂ ∪ S₁), S.card = 0)
  exact (Finset.sdiff_eq_empty_iff_subset.mp (Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
    have := one_le_card_of_mem_parts P (Finset.sdiff_subset hS); have := hrem S hS; omega)).antisymm
      hsub

private theorem two_mul_le_of_isOptimalParetoPartition {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n) :
    2 * n ≤ N := by
  rw [isOptimalParetoPartition_def] at hP
  set S₂ : Finset (Finset (Fin N)) := P.parts.filter (IsOppositePolarizedGroup N)
  have hsum : ∑ S ∈ S₂, S.card = 2 * n := by
    rw [Finset.sum_congr rfl fun S hS ↦ ((isOppositePolarizedGroup_def N S).mp
      (Finset.mem_filter.mp hS).2).1, Finset.sum_const, smul_eq_mul, hP.1, mul_comm]
  have hle : ∑ S ∈ S₂, S.card ≤ ∑ S ∈ P.parts, S.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P.parts) fun _ _ _ ↦ Nat.zero_le _
  have hN : ∑ S ∈ P.parts, S.card = N := by simpa using P.sum_card_parts
  omega

/-- Any optimal Pareto partition of order `n` has `N - n` parts. -/
theorem card_parts_eq_of_isOptimalParetoPartition {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n) :
    P.parts.card = N - n := by
  have hu := parts_eq_opp_union_sing hP
  have h2n := two_mul_le_of_isOptimalParetoPartition hP
  rw [isOptimalParetoPartition_def] at hP
  rw [hu, Finset.card_union_of_disjoint (disjoint_opp_sing P), hP.1, hP.2]; omega

/-- Any optimal Pareto partition of order `n` has circuit complexity `N + n`. -/
theorem groupCircuitComplexity_of_isOptimalParetoPartition {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n) :
    groupCircuitComplexity P = N + n := by
  have h2n := two_mul_le_of_isOptimalParetoPartition hP
  have hle2 : ∀ S ∈ P.parts, S.card ≤ 2 := fun S hS ↦ by
    rw [parts_eq_opp_union_sing hP, Finset.mem_union] at hS; rcases hS with hS | hS
    · exact (((isOppositePolarizedGroup_def N S).mp (Finset.mem_filter.mp hS).2).1).le
    · exact ((Finset.mem_filter.mp hS).2).le.trans (by decide)
  rw [groupCircuitComplexity_eq_forestCircuitComplexity_of_le_two P hle2,
    forestCircuitComplexity_def, card_parts_eq_of_isOptimalParetoPartition hP]; omega

/-- Canonical `g`-th part (`0 ≤ g < N - n`) of the Pareto-optimal partition for even `N`. -/
def canonicalParetoPart (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) (g : Fin (N - n)) :
    Finset (Fin N) := have := two_mul_div_two hN
  if _ : g.1 < n then {⟨g.1, by omega⟩, ⟨g.1 + N / 2, by omega⟩}
  else if _ : g.1 < N / 2 then {⟨g.1, by omega⟩} else {⟨g.1 + n, by have := g.2; omega⟩}

/-- Unfolding lemma for `canonicalParetoPart`. -/
theorem canonicalParetoPart_def (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) (g : Fin (N - n)) :
    canonicalParetoPart N n hN hn g =
      (if _ : g.1 < n then {⟨g.1, by have := two_mul_div_two hN; omega⟩,
          ⟨g.1 + N / 2, by have := two_mul_div_two hN; omega⟩}
        else if _ : g.1 < N / 2 then {⟨g.1, by have := two_mul_div_two hN; omega⟩}
        else {⟨g.1 + n, by have := g.2; omega⟩}) := by
  unfold canonicalParetoPart; rfl

/-- Canonical part index in `0 .. N - n - 1` assigned to RIS element `i : Fin N`. -/
def canonicalParetoIdx (N n : ℕ) (i : Fin N) : ℕ :=
  if i.1 < N / 2 then i.1 else if i.1 < N / 2 + n then i.1 - N / 2 else i.1 - n

/-- Unfolding lemma for `canonicalParetoIdx`. -/
theorem canonicalParetoIdx_def (N n : ℕ) (i : Fin N) :
    canonicalParetoIdx N n i =
      if i.1 < N / 2 then i.1 else if i.1 < N / 2 + n then i.1 - N / 2 else i.1 - n := by
  unfold canonicalParetoIdx; rfl

/-- `canonicalParetoIdx N n i < N - n` for even `N` and `n ≤ N / 2`. -/
theorem canonicalParetoIdx_lt (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) (i : Fin N) :
    canonicalParetoIdx N n i < N - n := by
  rw [canonicalParetoIdx_def]; have := i.2; have := two_mul_div_two hN; split_ifs <;> omega

/-- Membership in `canonicalParetoPart`: `i ∈ canonicalParetoPart ... ↔ g.1 = canonicalParetoIdx`.
-/
@[simp]
theorem mem_canonicalParetoPart_iff (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2)
    (g : Fin (N - n)) (i : Fin N) :
    i ∈ canonicalParetoPart N n hN hn g ↔ g.1 = canonicalParetoIdx N n i := by
  rw [canonicalParetoPart_def, canonicalParetoIdx_def]
  have := g.2; have := i.2; have := two_mul_div_two hN
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega

private theorem canonicalParetoPart_inj (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    Function.Injective (canonicalParetoPart N n hN hn) := fun g₁ g₂ heq ↦ by
  rcases (by rw [canonicalParetoPart_def]; split_ifs <;> simp :
      (canonicalParetoPart N n hN hn g₁).Nonempty) with ⟨i, hi⟩
  exact Fin.ext (((mem_canonicalParetoPart_iff N n hN hn g₁ i).mp hi).trans
    ((mem_canonicalParetoPart_iff N n hN hn g₂ i).mp (heq ▸ hi)).symm)

/-- Canonical Pareto-optimal BD-RIS partition of `Fin N` into `N - n` parts (`N` even). -/
@[expose]
def canonicalParetoFinpartition (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    Finpartition (Finset.univ : Finset (Fin N)) where
  parts := Finset.univ.image (canonicalParetoPart N n hN hn)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun S₁ h₁ S₂ h₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h₁) with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h₂) with ⟨g₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]; intro i hi₁ hi₂; apply hne; congr 1
    exact Fin.ext (((mem_canonicalParetoPart_iff N n hN hn g₁ i).mp hi₁).trans
      ((mem_canonicalParetoPart_iff N n hN hn g₂ i).mp hi₂).symm)
  sup_parts := Finset.ext fun i ↦ by
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨_, ⟨⟨canonicalParetoIdx N n i, canonicalParetoIdx_lt N n hN hn i⟩, rfl⟩,
      (mem_canonicalParetoPart_iff N n hN hn _ i).mpr rfl⟩
  bot_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro g hg
    rw [canonicalParetoPart_def] at hg; split_ifs at hg <;> simp at hg

/-- `parts` of `canonicalParetoFinpartition N n hN hn`. -/
@[simp]
theorem parts_canonicalParetoFinpartition (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2) :
    (canonicalParetoFinpartition N n hN hn).parts =
      Finset.univ.image (canonicalParetoPart N n hN hn) := rfl

private theorem isOpp_canonicalParetoPart_iff (N n : ℕ) (hN : Even N) (hn : n ≤ N / 2)
    (g : Fin (N - n)) :
    IsOppositePolarizedGroup N (canonicalParetoPart N n hN hn g) ↔ g.1 < n := by
  rw [isOppositePolarizedGroup_def]; constructor
  · intro hg; have hc := hg.1; rw [canonicalParetoPart_def] at hc; split_ifs at hc <;> simp_all
  · intro h1; have := two_mul_div_two hN
    let v : Fin N := ⟨g.1, by omega⟩; let w : Fin N := ⟨g.1 + N / 2, by omega⟩
    have hgrp : canonicalParetoPart N n hN hn g = {v, w} := by
      rw [canonicalParetoPart_def]; simp [h1, v, w]
    refine ⟨by rw [hgrp, Finset.card_pair (Fin.ne_of_val_ne (by dsimp [v, w]; omega))], v,
      by rw [hgrp]; simp, w, by rw [hgrp]; simp, risElementPolarization_of_lt
        (Nat.lt_of_lt_of_le h1 hn), risElementPolarization_of_ge (by dsimp [w]; omega)⟩

/-- `canonicalParetoFinpartition N n hN hn` satisfies `IsOptimalParetoPartition ... n`. -/
theorem isOptimalParetoPartition_canonicalParetoFinpartition (N n : ℕ) (hN : Even N)
    (hn : n ≤ N / 2) : IsOptimalParetoPartition (canonicalParetoFinpartition N n hN hn) n := by
  have := two_mul_div_two hN; have hinj := canonicalParetoPart_inj N n hN hn
  let P := canonicalParetoFinpartition N n hN hn
  have h1 : (P.parts.filter (IsOppositePolarizedGroup N)).card = n := by
    have hfilt : P.parts.filter (IsOppositePolarizedGroup N) =
        Finset.univ.image (fun i : Fin n ↦ canonicalParetoPart N n hN hn ⟨i.1, by omega⟩) := by
      ext S; simp only [P, parts_canonicalParetoFinpartition, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨g, hg⟩, ho⟩ ↦
          ⟨⟨g.1, (isOpp_canonicalParetoPart_iff N n hN hn g).mp (hg ▸ ho)⟩, hg⟩,
        fun ⟨i, hi⟩ ↦ ⟨⟨_, hi⟩, hi ▸ (isOpp_canonicalParetoPart_iff N n hN hn _).mpr i.2⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj (hinj h))]; simp
  have hsing : P.parts.filter (·.card = 1) = P.parts.filter (¬ IsOppositePolarizedGroup N ·) := by
    ext S; simp only [Finset.mem_filter, and_congr_right_iff]; rintro hS
    rcases Finset.mem_image.mp hS with ⟨g, _, rfl⟩
    rw [isOpp_canonicalParetoPart_iff N n hN hn g, canonicalParetoPart_def]; split_ifs with h1
    · rw [Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]; simp [h1]
    all_goals simp [h1]
  have := Finset.card_filter_add_card_filter_not (s := P.parts) (IsOppositePolarizedGroup N)
  have htot : P.parts.card = N - n := (Finset.card_image_of_injective _ hinj).trans
    (by rw [Finset.card_univ, Fintype.card_fin])
  rw [isOptimalParetoPartition_def]; refine ⟨h1, ?_⟩; rw [hsing]; omega

/-- `canonicalParetoFinpartition N n hN hn` has circuit complexity `N + n`. -/
theorem groupCircuitComplexity_canonicalParetoFinpartition (N n : ℕ) (hN : Even N)
    (hn : n ≤ N / 2) : groupCircuitComplexity (canonicalParetoFinpartition N n hN hn) = N + n :=
  groupCircuitComplexity_of_isOptimalParetoPartition
    (isOptimalParetoPartition_canonicalParetoFinpartition N n hN hn)

/-- For `N - n ≤ P.parts.card`, at least `N - 2n` parts are singletons. -/
theorem card_singleton_parts_ge {N n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hG : N - n ≤ P.parts.card) :
    N - 2 * n ≤ (P.parts.filter (fun S ↦ S.card = 1)).card := by
  have := Finset.card_filter_add_card_filter_not (s := P.parts) (fun S ↦ S.card = 1)
  have := sum_nonSing_add_sing P; have := two_mul_le_sum_nonSing P; omega

/-- On any singleton `S`, the opposite-polarized Tx/Rx group-norm product is $\sqrt{\chi}$. -/
theorem groupNorm_mul_groupNorm_singleton_opposite_of_isLoSChannel {N : ℕ}
    {S : Finset (Fin N)} (hS : S.card = 1) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupNorm (polarizedChannel N polR χ hR) S *
      groupNorm (polarizedChannel N polT χ hT) S = Real.sqrt χ := by
  rcases Finset.card_eq_one.mp hS with ⟨i, rfl⟩
  have hn (pol : Polarization) (h : Fin N → ℂ) (hh : IsLoSChannel h) :
      groupNorm (ch N pol χ h) {i} = polarizationVector N pol χ i := by
    rw [groupNorm_def, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _),
      norm_polarizedChannel pol hχ, hh.norm_eq_one i, mul_one]
  rw [hn polR hR hhR, hn polT hT hhT, hpol, polarizationVector_mul_opposite]

/-! ## Section 2: Equation (25) Quadratic Expansion, Upper Bound, and Disproof -/

/-- Quadratic expansion of $(n_v \chi + n_h)(n_v + n_h \chi)$ under $n_v + n_h = 2n$. -/
theorem polar_count_prod_eq_sub_sq {n nv nh χ : ℝ} (hsum : nv + nh = 2 * n) :
    (nv * χ + nh) * (nv + nh * χ) =
      -(1 - χ) ^ 2 * nh ^ 2 + 2 * n * (1 - χ) ^ 2 * nh + 4 * n ^ 2 * χ := by
  rw [show nv = 2 * n - nh by linarith]; ring

/-- Disproof of the un-squared linear term in `\label{eq:Q4}` (`main.tex:420`). -/
theorem polar_count_prod_ne_uncorrected_linear_term {n nv nh χ : ℝ} (hsum : nv + nh = 2 * n)
    (hn : 0 < n) (hnh : 0 < nh) (hχ₀ : 0 < χ) (hχ₁ : χ < 1) :
    (nv * χ + nh) * (nv + nh * χ) ≠
      -(1 - χ) ^ 2 * nh ^ 2 + 2 * n * (1 - χ) * nh + 4 * n ^ 2 * χ := by
  rw [polar_count_prod_eq_sub_sq hsum]; intro heq
  have hdiff : 2 * n * nh * χ * (1 - χ) = 0 := by linarith
  exact ne_of_gt (by have : 0 < 1 - χ := sub_pos.mpr hχ₁; positivity) hdiff

/-- Concrete counterexample to `\label{eq:Q4}` at `n = 1, nv = 1, nh = 1, χ = 1 / 2`. -/
theorem polar_count_prod_uncorrected_counterexample :
    (1 + 1 : ℝ) = 2 * 1 ∧ ((1 : ℝ) * (1 / 2) + 1) * (1 + 1 * (1 / 2)) ≠
      -(1 - (1 / 2 : ℝ)) ^ 2 * 1 ^ 2 + 2 * 1 * (1 - 1 / 2) * 1 + 4 * 1 ^ 2 * (1 / 2) :=
  ⟨by norm_num, by norm_num⟩

/-- Optimal upper bound $(n_v \chi + n_h)(n_v + n_h \chi) \le n^2 (1 + \chi)^2$. -/
theorem polar_count_prod_le {n nv nh χ : ℝ} (hsum : nv + nh = 2 * n) :
    (nv * χ + nh) * (nv + nh * χ) ≤ n ^ 2 * (1 + χ) ^ 2 := by
  have : n ^ 2 * (1 + χ) ^ 2 - (nv * χ + nh) * (nv + nh * χ) = (1 - χ) ^ 2 * (nh - n) ^ 2 := by
    rw [show nv = 2 * n - nh by linarith]; ring
  nlinarith [sq_nonneg ((1 - χ) * (nh - n))]

/-! ## Section 3: Proposition 2 for Partitions and Complexity Bounds -/
private theorem inter_polar_union {N : ℕ} (U : Finset (Fin N)) (pol : Polarization) :
    (U ∩ elementsOfPolarization N pol) ∪ (U ∩ elementsOfPolarization N pol.opposite) = U := by
  rw [← Finset.inter_union_distrib_left, elementsOfPolarization_union_opposite, Finset.inter_univ]
private theorem inter_polar_disj {N : ℕ} (U : Finset (Fin N)) (pol : Polarization) :
    Disjoint (U ∩ elementsOfPolarization N pol) (U ∩ elementsOfPolarization N pol.opposite) :=
  Disjoint.mono (Finset.inter_subset_right (s₁ := U)) (Finset.inter_subset_right (s₁ := U))
    (disjoint_elementsOfPolarization_opposite N pol)
private theorem sum_sq_polar {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (I : Finset (Finset (Fin N))) (hI : I ⊆ P.parts) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {hTilde : Fin N → ℂ} (hh : IsLoSChannel hTilde) :
    ∑ S ∈ I, groupNorm (ch N pol χ hTilde) S ^ 2 =
      (((I.biUnion id ∩ elementsOfPolarization N pol).card : ℕ) : ℝ) +
        (((I.biUnion id ∩ elementsOfPolarization N pol.opposite).card : ℕ) : ℝ) * χ := by
  simp_rw [sq_groupNorm]; set U := I.biUnion id
  rw [show ∑ S ∈ I, ∑ i ∈ S, ‖ch N pol χ hTilde i‖ ^ 2 = ∑ i ∈ U, ‖ch N pol χ hTilde i‖ ^ 2
      from by simpa only [id_eq] using (Finset.sum_biUnion (t := id) (P.disjoint.subset hI)).symm,
    show ∑ i ∈ U, ‖ch N pol χ hTilde i‖ ^ 2 = (∑ i ∈ U ∩ elementsOfPolarization N pol,
        ‖ch N pol χ hTilde i‖ ^ 2) + ∑ i ∈ U ∩ elementsOfPolarization N pol.opposite,
        ‖ch N pol χ hTilde i‖ ^ 2 from by rw [← Finset.sum_union (inter_polar_disj U pol),
          inter_polar_union],
    Finset.sum_congr rfl fun i hi ↦ show ‖ch N pol χ hTilde i‖ ^ 2 = 1 from by
      rw [norm_sq_polarizedChannel pol hχ, hh.norm_sq_eq_one i]
      simp [mem_elementsOfPolarization.mp (Finset.mem_inter.mp hi).2],
    Finset.sum_congr rfl fun i hi ↦ show ‖ch N pol χ hTilde i‖ ^ 2 = χ from by
      have hne := (mem_elementsOfPolarization.mp (Finset.mem_inter.mp hi).2) ▸
        Polarization.opposite_ne_self pol
      rw [norm_sq_polarizedChannel pol hχ, hh.norm_sq_eq_one i]; simp [hne]]; simp

/-- Cauchy–Schwarz bound on the sum of opposite-polarized group-norm products over `I ⊆ P.parts`. -/
theorem sum_mul_le_half {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (I : Finset (Finset (Fin N))) (hI : I ⊆ P.parts) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    ∑ S ∈ I, groupNorm (polarizedChannel N polR χ hR) S *
        groupNorm (polarizedChannel N polT χ hT) S ≤
      ((∑ S ∈ I, S.card : ℕ) : ℝ) / 2 * (1 + χ) := by
  subst hpol; set U := I.biUnion id
  set nv : ℝ := (((U ∩ elementsOfPolarization N polT).card : ℕ) : ℝ)
  set nh : ℝ := (((U ∩ elementsOfPolarization N polT.opposite).card : ℕ) : ℝ)
  have hU : nv + nh = ((∑ S ∈ I, S.card : ℕ) : ℝ) := by
    dsimp [nv, nh]; exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint (inter_polar_disj U polT), inter_polar_union]
      exact Finset.card_biUnion (P.disjoint.subset hI) :
      (U ∩ elementsOfPolarization N polT).card +
        (U ∩ elementsOfPolarization N polT.opposite).card = ∑ S ∈ I, S.card)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (groupNorm (ch N polT.opposite χ hR)) (groupNorm (ch N polT χ hT))
  have hR_sq := sum_sq_polar P I hI polT.opposite hχ hhR
  rw [Polarization.opposite_opposite] at hR_sq
  rw [hR_sq, sum_sq_polar P I hI polT hχ hhT] at hcs
  exact (abs_le_of_sq_le_sq' ((by dsimp [nv, nh, U] at hcs ⊢; linarith :
      _ ≤ (nv * χ + nh) * (nv + nh * χ)).trans ((polar_count_prod_le
        (n := ((∑ S ∈ I, S.card : ℕ) : ℝ) / 2) (by linarith)).trans_eq (mul_pow _ _ 2).symm))
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by linarith))).2

/-- Sum of opposite-polarized group-norm products over a family `I` of singletons. -/
theorem sum_sing_mul {N : ℕ} (I : Finset (Finset (Fin N))) (hI : ∀ S ∈ I, S.card = 1)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    ∑ S ∈ I, groupNorm (polarizedChannel N polR χ hR) S *
        groupNorm (polarizedChannel N polT χ hT) S =
      (I.card : ℝ) * Real.sqrt χ := by
  rw [Finset.sum_congr rfl fun S hS ↦
    groupNorm_mul_groupNorm_singleton_opposite_of_isLoSChannel (hI S hS) hpol hχ hhR hhT]; simp

/-- Any optimal Pareto partition achieves `paretoReceivedPower N n χ`. -/
theorem groupReceivedPower_eq_paretoReceivedPower_of_isOptimalParetoPartition {N n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin N))} (hP : IsOptimalParetoPartition P n)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ := by
  have hu := parts_eq_opp_union_sing hP
  have h2n := two_mul_le_of_isOptimalParetoPartition hP
  rw [isOptimalParetoPartition_def] at hP
  set S₂ : Finset (Finset (Fin N)) := P.parts.filter (IsOppositePolarizedGroup N)
  set S₁ : Finset (Finset (Fin N)) := P.parts.filter (·.card = 1)
  rw [groupReceivedPower_def, paretoReceivedPower_def, hu, Finset.sum_union (disjoint_opp_sing P),
    Finset.sum_congr rfl fun S hS ↦ show groupNorm (ch N polR χ hR) S *
      groupNorm (ch N polT χ hT) S = 1 + χ from by
        have hS2 := (Finset.mem_filter.mp hS).2
        rw [groupNorm_polarizedChannel_of_isOppositePolarizedGroup hS2 polR hχ hhR,
          groupNorm_polarizedChannel_of_isOppositePolarizedGroup hS2 polT hχ hhT,
          ← Real.sqrt_mul (by linarith), Real.sqrt_mul_self (by linarith)],
    sum_sing_mul S₁ (fun _ h ↦ (Finset.mem_filter.mp h).2) hpol hχ hhR hhT,
    hP.2, Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Finset.sum_const]; rw [hP.1]; ring

private theorem sum_mul_le_defect {N : ℕ} (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin N))) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    ∑ S ∈ P.parts, groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S ≤
      (n : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (n : ℝ)) * Real.sqrt χ -
        (((P.parts.filter (fun S ↦ S.card = 1)).card : ℝ) -
          ((N : ℝ) - 2 * (n : ℝ))) / 2 * (1 - Real.sqrt χ) ^ 2 := by
  set S₁ : Finset (Finset (Fin N)) := P.parts.filter (·.card = 1)
  set S₂ : Finset (Finset (Fin N)) := P.parts.filter (¬ ·.card = 1)
  have hsp := (Finset.sum_filter_add_sum_filter_not P.parts (·.card = 1)
    (fun S ↦ groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S)).symm
  have hS₁ := sum_sing_mul S₁ (fun _ h ↦ (Finset.mem_filter.mp h).2) hpol hχ hhR hhT
  have hS₂ := sum_mul_le_half P S₂ (Finset.filter_subset _ P.parts) hpol hχ hhR hhT
  rw [show ((∑ S ∈ S₂, S.card : ℕ) : ℝ) = (N : ℝ) - (S₁.card : ℝ) from by
    have : ((∑ S ∈ S₂, S.card : ℕ) : ℝ) + (S₁.card : ℝ) = (N : ℝ) := by
      exact_mod_cast sum_nonSing_add_sing P
    linarith] at hS₂
  linarith [hsp, hS₁, hS₂, show (S₁.card : ℝ) * Real.sqrt χ +
    ((N : ℝ) - (S₁.card : ℝ)) / 2 * (1 + χ) = (n : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (n : ℝ)) *
      Real.sqrt χ - ((S₁.card : ℝ) - ((N : ℝ) - 2 * (n : ℝ))) / 2 * (1 - Real.sqrt χ) ^ 2 by
    rw [sub_sq, Real.sq_sqrt hχ]; ring]

/-- **Proposition 2 (`\label{pro:2}`, upper bound)**: if `N - n ≤ P.parts.card`, power ≤ Pareto. -/
theorem groupReceivedPower_le_paretoReceivedPower {N n : ℕ} (hn : n ≤ N / 2)
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hG : N - n ≤ P.parts.card)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) ≤
      paretoReceivedPower N n χ := by
  rw [groupReceivedPower_def, paretoReceivedPower_def]
  have hge : (N : ℝ) - 2 * (n : ℝ) ≤ ((P.parts.filter (·.card = 1)).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr (card_singleton_parts_ge P hG)
    rwa [Nat.cast_sub (by omega : 2 * n ≤ N), Nat.cast_mul, Nat.cast_ofNat] at this
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun S _ ↦ mul_nonneg (groupNorm_nonneg _ S)
    (groupNorm_nonneg _ S)) ((sum_mul_le_defect n P hpol hχ hhR hhT).trans
      (sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hge) (by norm_num)) (sq_nonneg _)))) 2

private theorem mul_size_two_not_opp {N : ℕ} {S : Finset (Fin N)} (hS2 : S.card = 2)
    (hnot : ¬ IsOppositePolarizedGroup N S) {polR polT : Polarization} (hpol : polR = polT.opposite)
    {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S = 2 * Real.sqrt χ := by
  subst hpol; rcases Finset.card_eq_two.mp hS2 with ⟨i, j, hij, hpair⟩
  have hsame : risElementPolarization N i = risElementPolarization N j := by
    by_contra hne; apply hnot; rw [isOppositePolarizedGroup_def]; refine ⟨hS2, ?_⟩
    cases hpi : risElementPolarization N i <;> cases hpj : risElementPolarization N j <;>
      first | exact (hne (hpi.trans hpj.symm)).elim |
        exact ⟨i, by rw [hpair]; simp, j, by rw [hpair]; simp, hpi, hpj⟩ |
        exact ⟨j, by rw [hpair]; simp, i, by rw [hpair]; simp, hpj, hpi⟩
  have hsum (pol : Polarization) (h : Fin N → ℂ) (hh : IsLoSChannel h) :
      ∑ k ∈ S, ‖ch N pol χ h k‖ ^ 2 = 2 * (if risElementPolarization N i = pol then 1 else χ) := by
    rw [hpair, Finset.sum_pair hij, norm_sq_polarizedChannel _ hχ,
      norm_sq_polarizedChannel _ hχ, hh.norm_sq_eq_one i, hh.norm_sq_eq_one j, ← hsame]; ring
  rw [groupNorm_def, groupNorm_def, hsum _ hR hhR, hsum _ hT hhT,
    ← Real.sqrt_mul (by split_ifs <;> positivity),
    show (2 * (if risElementPolarization N i = polT.opposite then 1 else χ)) *
      (2 * (if risElementPolarization N i = polT then 1 else χ)) = (2 * Real.sqrt χ) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hχ]; cases risElementPolarization N i <;> cases polT <;>
        simp <;> ring, Real.sqrt_sq (by positivity)]

/-- **Proposition 2 (`\label{pro:2}`, characterization)**: for `N - n ≤ P.parts.card` and
`0 ≤ χ < 1`, `groupReceivedPower P ... = paretoReceivedPower N n χ ↔
  IsOptimalParetoPartition P n`. -/
theorem groupReceivedPower_eq_paretoReceivedPower_iff {N n : ℕ} (hn : n ≤ N / 2)
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hG : N - n ≤ P.parts.card)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ)
    (hχ₁ : χ < 1) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ ↔ IsOptimalParetoPartition P n := by
  refine ⟨?_, fun hP ↦ groupReceivedPower_eq_paretoReceivedPower_of_isOptimalParetoPartition
    hP hpol hχ₀ hhR hhT⟩
  intro heq; rw [groupReceivedPower_def, paretoReceivedPower_def] at heq
  have h2n : 2 * n ≤ N := by omega
  have hbase : ∑ S ∈ P.parts, groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S =
      (n : ℝ) * (1 + χ) + ((N : ℝ) - 2 * (n : ℝ)) * Real.sqrt χ := by
    have h0 := congr_arg Real.sqrt heq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun S _ ↦ mul_nonneg (groupNorm_nonneg _ S)
      (groupNorm_nonneg _ S)), Real.sqrt_sq (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by linarith)) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h2n))
          (Real.sqrt_nonneg _)))] at h0
  set S₁ := P.parts.filter (·.card = 1); set S₂ := P.parts.filter (¬ ·.card = 1)
  have hsq_pos : 0 < (1 - Real.sqrt χ) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hχ₀ hχ₁))
  have hdefect := sum_mul_le_defect n P hpol hχ₀ hhR hhT; rw [hbase] at hdefect
  have hS₁_card : S₁.card = N - 2 * n := by
    have hge := (Nat.cast_le (α := ℝ)).mpr (card_singleton_parts_ge P hG)
    rw [Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat] at hge
    have hr : (S₁.card : ℝ) = (N : ℝ) - 2 * (n : ℝ) := by nlinarith
    exact_mod_cast (by rw [Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat, hr] :
      (S₁.card : ℝ) = ((N - 2 * n : ℕ) : ℝ))
  have hS₁₂ := Finset.card_filter_add_card_filter_not (s := P.parts) (fun S ↦ S.card = 1)
  have hS₂_sum := sum_nonSing_add_sing P; change (∑ S ∈ S₂, S.card) + S₁.card = N at hS₂_sum
  have hS₂_ge := two_mul_le_sum_nonSing P; change 2 * S₂.card ≤ ∑ S ∈ S₂, S.card at hS₂_ge
  have hS₂_card : S₂.card = n := by change S₁.card + S₂.card = P.parts.card at hS₁₂; omega
  have hS₂_two : ∀ S ∈ S₂, S.card = 2 := fun S hS ↦
    ((Finset.sum_eq_sum_iff_of_le (f := fun _ ↦ 2) fun S' hS' ↦ by
      have := one_le_card_of_mem_parts P (Finset.mem_filter.mp hS').1
      have := (Finset.mem_filter.mp hS').2; omega).mp
      (by rw [Finset.sum_const, smul_eq_mul, hS₂_card]; omega) S hS).symm
  have hS₂_val : ∑ S ∈ S₂, groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S =
      ∑ _S ∈ S₂, (1 + χ) := by
    have hS₁_sum := sum_sing_mul S₁ (fun _ h ↦ (Finset.mem_filter.mp h).2) hpol hχ₀ hhR hhT
    rw [hS₁_card, Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat] at hS₁_sum
    have hsp := (Finset.sum_filter_add_sum_filter_not P.parts (·.card = 1)
      (fun S ↦ groupNorm (ch N polR χ hR) S * groupNorm (ch N polT χ hT) S)).symm
    rw [hbase] at hsp; simp only [Finset.sum_const, hS₂_card, nsmul_eq_mul]
    change _ + _ = _ at hsp; linarith [hsp, hS₁_sum]
  have hS₂_opp : ∀ S ∈ S₂, IsOppositePolarizedGroup N S := fun S hS ↦ by
    by_contra hnot
    have hteq := (Finset.sum_eq_sum_iff_of_le fun S' hS' ↦ by
      simpa [hS₂_two S' hS'] using sum_mul_le_half P {S'}
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hS').1) hpol hχ₀ hhR hhT).mp
      hS₂_val S hS
    have htnot := mul_size_two_not_opp (hS₂_two S hS) hnot hpol hχ₀ hhR hhT
    linarith [hteq, htnot, show 1 + χ - 2 * Real.sqrt χ = (1 - Real.sqrt χ) ^ 2 by
      rw [sub_sq, Real.sq_sqrt hχ₀]; ring, hsq_pos]
  rw [isOptimalParetoPartition_def]
  exact ⟨by rw [show P.parts.filter (IsOppositePolarizedGroup N) = S₂ from Finset.ext fun S ↦ by
    simp only [S₂, Finset.mem_filter, and_congr_right_iff]; exact fun hS ↦
      ⟨fun hg ↦ by rw [((isOppositePolarizedGroup_def N S).mp hg).1]; decide,
       fun hne ↦ hS₂_opp S (Finset.mem_filter.mpr ⟨hS, hne⟩)⟩, hS₂_card], hS₁_card⟩

/-- Existence of an optimal Pareto `Finpartition` for even `N`, `n ≤ N / 2`, `0 ≤ χ`, LoS. -/
theorem exists_optimalParetoFinpartition {N n : ℕ} (hN : Even N) (hn : n ≤ N / 2)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin N)),
      IsOptimalParetoPartition P n ∧ groupCircuitComplexity P = N + n ∧
        groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
          paretoReceivedPower N n χ :=
  ⟨canonicalParetoFinpartition N n hN hn, isOptimalParetoPartition_canonicalParetoFinpartition N n
    hN hn, groupCircuitComplexity_canonicalParetoFinpartition N n hN hn,
    groupReceivedPower_eq_paretoReceivedPower_of_isOptimalParetoPartition
      (isOptimalParetoPartition_canonicalParetoFinpartition N n hN hn) hpol hχ hhR hhT⟩

/-- Forest circuit complexity lower-bounds group circuit complexity for any partition `P`. -/
theorem forestCircuitComplexity_le_groupCircuitComplexity {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    forestCircuitComplexity N P.parts.card ≤ groupCircuitComplexity P := by
  rw [← sum_card_sub_one_add_eq P, groupCircuitComplexity_def]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun S hS ↦ ?_) N
  have h1 : 1 ≤ S.card := one_le_card_of_mem_parts P hS
  rcases eq_or_lt_of_le h1 with h1' | h2
  · rw [← h1']
  · have hle : 2 * (S.card - 1) ≤ S.card * (S.card - 1) :=
      Nat.mul_le_mul_right (S.card - 1) h2
    omega

/-- If `groupCircuitComplexity P ≤ N + n`, then `N - n ≤ P.parts.card`. -/
theorem sub_le_card_parts_of_groupCircuitComplexity_le {N n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hC : groupCircuitComplexity P ≤ N + n) :
    N - n ≤ P.parts.card := by
  have hle := forestCircuitComplexity_le_groupCircuitComplexity P
  rw [forestCircuitComplexity_def] at hle
  have hp : P.parts.card ≤ N := card_parts_le P
  omega

/-- **Proposition 2 (`\label{pro:2}`, partition complexity upper bound)**: if
`groupCircuitComplexity P ≤ N + n`, then `groupReceivedPower P ... ≤ paretoReceivedPower N n χ`. -/
theorem groupReceivedPower_le_paretoReceivedPower_of_circuitComplexity_le {N n : ℕ} (hn : n ≤ N / 2)
    (P : Finpartition (Finset.univ : Finset (Fin N))) (hC : groupCircuitComplexity P ≤ N + n)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) ≤
      paretoReceivedPower N n χ :=
  groupReceivedPower_le_paretoReceivedPower hn P
    (sub_le_card_parts_of_groupCircuitComplexity_le P hC) hpol hχ hhR hhT

/-- **Proposition 2 (`\label{pro:2}`, partition complexity characterization)**: for
`groupCircuitComplexity P ≤ N + n` and `0 ≤ χ < 1`,
`groupReceivedPower P ... = paretoReceivedPower N n χ ↔
  IsOptimalParetoPartition P n ∧ groupCircuitComplexity P = N + n`. -/
theorem groupReceivedPower_eq_paretoReceivedPower_iff_of_circuitComplexity_le {N n : ℕ}
    (hn : n ≤ N / 2) (P : Finpartition (Finset.univ : Finset (Fin N)))
    (hC : groupCircuitComplexity P ≤ N + n) {polR polT : Polarization}
    (hpol : polR = polT.opposite) {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    groupReceivedPower P (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      paretoReceivedPower N n χ ↔
      IsOptimalParetoPartition P n ∧ groupCircuitComplexity P = N + n := by
  rw [groupReceivedPower_eq_paretoReceivedPower_iff hn P
    (sub_le_card_parts_of_groupCircuitComplexity_le P hC) hpol hχ₀ hχ₁ hhR hhT]
  exact ⟨fun hP ↦ ⟨hP, groupCircuitComplexity_of_isOptimalParetoPartition hP⟩, fun h ↦ h.1⟩

end Papers.arxiv_2412_16097
