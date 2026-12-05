module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Pretentious.Convergence
public import «Papers».arxiv_2404_04981.UpperBound21

import Mathlib.Data.Nat.ChineseRemainder

/-!
# Pretentiousness and Bounded Prime Deviations for Length-$k$ Functions (Corollary 1.4)

Formalizes Corollary 1.4 of Yichen You,
*On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`, lines 199–210 and 365–392):

* **Corollary 1.4(a) (`corollary_1_4_a`)**: Assuming Elliott's conjecture (`ElliottConjecture`),
  every length-$k$ function $f \in \mathcal{M}'$ is pretentious to a real Dirichlet character
  $\chi_q$ of modulus $q > 1$ (with Archimedean parameter $t = 0$).
* **Corollary 1.4(b) (`corollary_1_4_b`)**: Whenever a length-$k$ function $f \in \mathcal{M}'$ is
  pretentious to a real Dirichlet character $\chi_q$ modulo $q > 1$, the set of large unramified
  disagreement primes
  $\mathcal{J}(k) = \{p \in \mathcal{P} : f(p) \ne \chi_q(p),\, p \nmid q,\, p > k\}$
  is finite and satisfies $|\mathcal{J}(k)| \le \lfloor k / 2 \rfloor$.

## Main declarations

* `Papers.«arxiv-2404.04981».corollary_1_4_a`
* `Papers.«arxiv-2404.04981».corollary_1_4_b`

## Source correspondence

* `main.tex` (Section 1, lines 199–209; Section 2, lines 365–392):
  * Corollary 1.4(a) (`\label{cor1.4}`, lines 202 and 365–387): `corollary_1_4_a`.
  * Corollary 1.4(b) (`\label{cor1.4}`, lines 203–208 and 387–391): `corollary_1_4_b`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2404_04981

/-! ### Part (a): Elliott's conjecture implies real-character pretentiousness -/

section Corollary14a

private lemma prod_one_add_Icc_eq_zero {f : ArithmeticFunction ℂ} {k : ℕ}
    (hf : IsLengthFunction f k) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (k + 1), (1 + f (n + j)) = 0 := by
  have hex : ∃ j ∈ Finset.Icc 1 (k + 1), f (n + j) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hf.2.2.2 ⟨n, hall⟩
  obtain ⟨j₀, hj₀, hne1⟩ := hex
  have hj₀_pos : 1 ≤ n + j₀ := by
    have := (Finset.mem_Icc.mp hj₀).1; omega
  have hneg1 : f (n + j₀) = -1 := (hf.1.ne_one_iff_eq_neg_one hj₀_pos).mp hne1
  exact Finset.prod_eq_zero hj₀ (by rw [hneg1]; norm_num)

private lemma sum_powerset_erase_empty_eq_neg_one {f : ArithmeticFunction ℂ} {k : ℕ}
    (hf : IsLengthFunction f k) (n : ℕ) :
    1 + ∑ I ∈ (Finset.Icc 1 (k + 1)).powerset.erase ∅, ∏ j ∈ I, f (n + j) = 0 := by
  have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), (1 + f (n + j)) =
      ∑ I ∈ (Finset.Icc 1 (k + 1)).powerset, ∏ j ∈ I, f (n + j) :=
    Finset.prod_one_add (Finset.Icc 1 (k + 1))
  have hemp : (∅ : Finset ℕ) ∈ (Finset.Icc 1 (k + 1)).powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hemp, Finset.prod_empty] at hprod
  rw [← hprod]
  exact prod_one_add_Icc_eq_zero hf n

private lemma tendsto_floor_natCast_div_real :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℂ) / (x : ℂ)) atTop (nhds 1) := by
  have hreal : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop (max 1 (2 / ε))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have h2ε : 2 / ε ≤ x := (le_max_right _ _).trans hx
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have habs : |(⌊x⌋₊ : ℝ) / x - 1| ≤ 1 / x := by
      have heq : (⌊x⌋₊ : ℝ) / x - 1 = ((⌊x⌋₊ : ℝ) - x) / x := by field_simp
      rw [heq, abs_div, abs_of_pos hx_pos]
      refine div_le_div_of_nonneg_right ?_ hx_pos.le
      rw [abs_le]
      constructor <;> linarith
    have h1x_lt : 1 / x < ε := by
      rw [div_lt_iff₀ hx_pos]
      have h2 : 2 ≤ x * ε := (div_le_iff₀ hε).mp h2ε
      linarith
    rw [Real.dist_eq]
    exact habs.trans_lt h1x_lt
  have hcast : Tendsto (fun x : ℝ ↦ (((⌊x⌋₊ : ℝ) / x : ℝ) : ℂ)) atTop (nhds ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hreal
  simpa [Complex.ofReal_div] using hcast

private lemma not_isNonPretentious_of_isLengthFunction (hElliott : ElliottConjecture)
    {f : ArithmeticFunction ℂ} {k : ℕ} (hf : IsLengthFunction f k) :
    ¬ IsNonPretentious f := by
  intro hnonpret
  let P_ne := (Finset.Icc 1 (k + 1)).powerset.erase ∅
  have hterm_tendsto : ∀ I ∈ P_ne,
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ))
        atTop (nhds 0) := by
    intro I hI
    have hmem := Finset.mem_erase.mp hI
    have hI_ne : I ≠ ∅ := hmem.1
    have hI_sub : I ⊆ Finset.Icc 1 (k + 1) := Finset.mem_powerset.mp hmem.2
    let N := I.card
    have hN_pos : 1 ≤ N := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_ne)
    let e : Fin N ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    let a : Fin N → ℕ := fun _ ↦ 1
    let b : Fin N → ℕ := fun i ↦ (e i).1
    have ha : ∀ i, 1 ≤ a i := fun _ ↦ le_rfl
    have hb : ∀ i, 1 ≤ b i := fun i ↦ (Finset.mem_Icc.mp (hI_sub (e i).2)).1
    have hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i := by
      intro i j hij heq
      dsimp only [a, b] at heq
      simp only [one_mul] at heq
      exact hij (e.injective (Subtype.ext heq.symm))
    have hlim := hElliott N hN_pos a b ha hb hab f hf.1 hnonpret
    have hfun_eq : (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ i : Fin N, f (a i * n + b i)) / (x : ℂ)) =
        (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) := by
      ext x
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hprod_eq : (∏ i : Fin N, f (a i * n + b i)) = ∏ j : I, f (n + j.1) := by
        refine Fintype.prod_equiv e (fun i ↦ f (a i * n + b i)) (fun j ↦ f (n + j.1)) fun i ↦ ?_
        dsimp only [a, b]
        rw [one_mul, add_comm]
      rw [hprod_eq]
      exact Finset.prod_coe_sort I (fun j ↦ f (n + j))
    rwa [hfun_eq] at hlim
  have hfin_sum_tendsto : ∀ S : Finset (Finset ℕ),
      (∀ I ∈ S, Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) atTop (nhds 0)) →
      Tendsto (fun x : ℝ ↦
        ∑ I ∈ S, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) atTop (nhds 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hS
      have h1 : (fun x : ℝ ↦
            ∑ I ∈ insert a S, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) =
          (fun x : ℝ ↦
            ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ a, f (n + j)) / (x : ℂ)) +
              ∑ I ∈ S, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      simpa only [add_zero] using
        (hS a (Finset.mem_insert_self a S)).add (ih fun I hI ↦ hS I (Finset.mem_insert_of_mem hI))
  have hsum_tendsto :
      Tendsto (fun x : ℝ ↦
        ((⌊x⌋₊ : ℂ) / (x : ℂ)) +
          ∑ I ∈ P_ne, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ))
        atTop (nhds 1) := by
    simpa only [add_zero] using
      tendsto_floor_natCast_div_real.add (hfin_sum_tendsto P_ne hterm_tendsto)
  have hev_zero : (fun x : ℝ ↦
        ((⌊x⌋₊ : ℂ) / (x : ℂ)) +
          ∑ I ∈ P_ne, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ I, f (n + j)) / (x : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hcard_Icc : ((Finset.Icc 1 ⌊x⌋₊).card : ℂ) = (⌊x⌋₊ : ℂ) := by simp
    have hzero_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (1 + ∑ I ∈ P_ne, ∏ j ∈ I, f (n + j)) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ sum_powerset_erase_empty_eq_neg_one hf n
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_Icc,
      Finset.sum_comm] at hzero_sum
    have hdiv := congrArg (fun z : ℂ ↦ z / (x : ℂ)) hzero_sum
    rw [zero_div, add_div, Finset.sum_div] at hdiv
    exact hdiv
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev_zero.symm)
    hsum_tendsto
  norm_num at h01

private lemma isQuadratic_and_zero_param_of_isPretentious_pmOne
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {t : ℝ}
    (hpret : Pretentious.IsPretentious f (Pretentious.dirichletTwist χ t)) :
    χ.IsQuadratic ∧ t = 0 := by
  have hbdd := (Pretentious.isPretentious_iff_bddAbove_distance
    (fun p _ ↦ hf.norm_apply_le_one p)
    (fun p _ ↦ Pretentious.norm_dirichletTwist_le_one χ t p)).mp hpret
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hdist_le : ∀ x : ℝ,
      Pretentious.distance (fun _ ↦ 1) (Pretentious.dirichletTwist (χ ^ 2) (2 * t)) x ≤
        2 * R := by
    intro x
    have hsq_eq : Pretentious.distance (fun _ ↦ 1) (Pretentious.dirichletTwist (χ ^ 2) (2 * t)) x =
        Pretentious.distance (fun n ↦ f n * f n)
          (fun n ↦ Pretentious.dirichletTwist χ t n * Pretentious.dirichletTwist χ t n) x := by
      rw [Pretentious.distance_def, Pretentious.distance_def,
        Pretentious.distanceOn_def, Pretentious.distanceOn_def]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hprime : p.Prime := (Pretentious.mem_primesInRange.mp hp).1
      have hff : f p * f p = 1 := by rw [← sq]; exact hf.apply_sq hprime.one_lt.le
      have hgg : Pretentious.dirichletTwist χ t p * Pretentious.dirichletTwist χ t p =
          Pretentious.dirichletTwist (χ ^ 2) (2 * t) p := by
        rw [Pretentious.dirichletTwist_apply_of_ne_zero χ t hprime.ne_zero,
          Pretentious.dirichletTwist_apply_of_ne_zero (χ ^ 2) (2 * t) hprime.ne_zero,
          sq, MulChar.mul_apply]
        have hcpow : ((p : ℂ) ^ (Complex.I * (t : ℂ))) * ((p : ℂ) ^ (Complex.I * (t : ℂ))) =
            (p : ℂ) ^ (Complex.I * ((2 * t : ℝ) : ℂ)) := by
          rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hprime.ne_zero)]
          congr 1; push_cast; ring
        calc
          (χ (p : ZMod q) * (p : ℂ) ^ (Complex.I * (t : ℂ))) *
              (χ (p : ZMod q) * (p : ℂ) ^ (Complex.I * (t : ℂ))) =
              (χ (p : ZMod q) * χ (p : ZMod q)) *
                (((p : ℂ) ^ (Complex.I * (t : ℂ))) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))) := by ring
          _ = (χ (p : ZMod q) * χ (p : ZMod q)) * (p : ℂ) ^ (Complex.I * ((2 * t : ℝ) : ℂ)) := by
                rw [hcpow]
      dsimp only
      rw [hff, hgg]
    rw [hsq_eq]
    have hmul := Pretentious.distanceOn_mul_le (y := 0) (x := x)
      (fun p _ ↦ hf.norm_apply_le_one p) (fun p _ ↦ hf.norm_apply_le_one p)
      (fun p _ ↦ Pretentious.norm_dirichletTwist_le_one χ t p)
      (fun p _ ↦ Pretentious.norm_dirichletTwist_le_one χ t p)
    have hfx : Pretentious.distance f (Pretentious.dirichletTwist χ t) x ≤ R :=
      (hR₀ ⟨x, rfl⟩).trans (le_max_left _ _)
    rw [Pretentious.distance_def] at hfx ⊢
    linarith
  obtain ⟨X₀, hX₀, C, hC, hrep⟩ :=
    Pretentious.exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le
      (Q := q) (R := 2 * R) (B := |2 * t| + 1) (a := 0)
      (by linarith [abs_nonneg (2 * t)]) le_rfl
  let X₁ := max X₀ (|2 * t| + 1)
  have hX₁_ge : X₀ ≤ X₁ := le_max_left _ _
  have h2t_le1 : |2 * t| ≤ (|2 * t| + 1) * X₁ ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, mul_one]
    linarith
  have ⟨hχ_sq, _⟩ := hrep (χ ^ 2) (2 * t) hX₁_ge h2t_le1 (hdist_le X₁)
  have hχ_quad : χ.IsQuadratic := by
    intro a
    by_cases hu : IsUnit a
    · have h1 : (χ a) ^ 2 = 1 := by
        have h := congrFun (congrArg DFunLike.coe hχ_sq) a
        change (χ ^ 2) a = (1 : DirichletCharacter ℂ q) a at h
        rw [sq, MulChar.mul_apply, ← sq, MulChar.one_apply hu] at h
        exact h
      rcases sq_eq_one_iff.mp h1 with hpos | hneg
      · exact Or.inr (Or.inl hpos)
      · exact Or.inr (Or.inr hneg)
    · exact Or.inl (MulChar.map_nonunit χ hu)
  have ht_zero : t = 0 := by
    have htend : Tendsto (fun x : ℝ ↦ C / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hev_le : ∀ᶠ x : ℝ in atTop, |2 * t| ≤ C / Real.log x := by
      filter_upwards [Filter.eventually_ge_atTop X₁] with x hx
      have h2t_x : |2 * t| ≤ (|2 * t| + 1) * x ^ (0 : ℝ) := by
        simp only [Real.rpow_zero, mul_one]
        linarith
      exact (hrep (χ ^ 2) (2 * t) (hX₁_ge.trans hx) h2t_x (hdist_le x)).2
    have hle0 : |2 * t| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend hev_le
    have h2t0 : 2 * t = 0 := abs_nonpos_iff.mp hle0
    linarith
  exact ⟨hχ_quad, ht_zero⟩

/-- **Corollary 1.4(a)** (`main.tex` line 202): Assuming Elliott's conjecture (`ElliottConjecture`),
if $f \in \mathcal{M}'$ is a length-$k$ function, then there exist $q > 1$ and a real Dirichlet
character $\chi_q$ modulo $q$ such that $f$ is pretentious to $\chi_q$. -/
theorem corollary_1_4_a (hElliott : ElliottConjecture)
    {f : ArithmeticFunction ℂ} {k : ℕ} (hf : IsLengthFunction f k) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      1 < q ∧ χ.IsQuadratic ∧ Pretentious.IsPretentious f (Pretentious.dirichletTwist χ 0) := by
  have hnot_nonpret := not_isNonPretentious_of_isLengthFunction hElliott hf
  rw [isNonPretentious_iff] at hnot_nonpret
  push Not at hnot_nonpret
  obtain ⟨q₀, hq₀_nz, χ₀, t, hpret⟩ := hnot_nonpret
  obtain ⟨hχ₀_quad, rfl⟩ := isQuadratic_and_zero_param_of_isPretentious_pmOne hf.1 hpret
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (NeZero.pos q₀)) with hq₀_gt | hq₀_eq
  · exact ⟨q₀, hq₀_nz, χ₀, hq₀_gt, hχ₀_quad, hpret⟩
  · have hq₀_1 : q₀ = 1 := hq₀_eq.symm
    subst hq₀_1
    refine ⟨2, ⟨by decide⟩, (1 : DirichletCharacter ℂ 2), by decide, ?_, ?_⟩
    · intro a
      by_cases hu : IsUnit a
      · exact Or.inr (Or.inl (MulChar.one_apply hu))
      · exact Or.inl (MulChar.map_nonunit _ hu)
    · refine (Pretentious.isPretentious_iff_of_eq_of_not_dvd (by decide : (2 : ℕ) ≠ 0) ?_).mp hpret
      intro p hp hp2
      have hunit2 : IsUnit (p : ZMod 2) :=
        (ZMod.isUnit_iff_coprime p 2).mpr (hp.coprime_iff_not_dvd.mpr hp2)
      rw [Pretentious.dirichletTwist_apply_of_ne_zero _ 0 hp.ne_zero,
        Pretentious.dirichletTwist_apply_of_ne_zero _ 0 hp.ne_zero,
        MulChar.one_apply hunit2]
      have hz1 : (p : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hz1, map_one]

end Corollary14a

/-! ### Part (b): Bounded number of large unramified prime deviations -/

section Corollary14b

private lemma summable_bad_prime_inv {f : ArithmeticFunction ℂ}
    (hf : IsPmOneCompletelyMultiplicative f) {q : ℕ}
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic)
    (hpret : Pretentious.IsPretentious f (Pretentious.dirichletTwist χ 0)) :
    Summable (fun n : ℕ ↦
      if n.Prime ∧ ¬ n ∣ q ∧ f n ≠ χ (n : ZMod q) then (1 : ℝ) / (n : ℝ) else 0) := by
  have hsum :=
    (Pretentious.isPretentious_iff_summable_ite f (Pretentious.dirichletTwist χ 0)).mp hpret
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hsum
  split_ifs with hbad hprime
  · obtain ⟨hp, hpq, hne⟩ := hbad
    have hunit : IsUnit (n : ZMod q) :=
      (ZMod.isUnit_iff_coprime n q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
    have hχ_ne0 : χ (n : ZMod q) ≠ 0 := by
      have hmul : χ (n : ZMod q) * χ ((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← map_mul]; simp
      exact left_ne_zero_of_mul_eq_one hmul
    have hχ_pm : χ (n : ZMod q) = 1 ∨ χ (n : ZMod q) = -1 := by
      rcases hχ (n : ZMod q) with h0 | h1 | hneg1
      · exact absurd h0 hχ_ne0
      · exact Or.inl h1
      · exact Or.inr hneg1
    have hf_pm : f n = 1 ∨ f n = -1 := hf.2 n hp.one_lt.le
    have hre_neg1 : (f n * starRingEnd ℂ (Pretentious.dirichletTwist χ 0 n)).re = -1 := by
      rw [Pretentious.dirichletTwist_apply_of_ne_zero χ 0 hp.ne_zero,
        Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
      rcases hf_pm with h1 | h1 <;> rcases hχ_pm with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; simp
      · rw [h1, h2]; simp
      · exact absurd (h1.trans h2.symm) hne
    rw [hre_neg1]
    refine div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · exact absurd hbad.1 hprime
  · refine div_nonneg ?_ (Nat.cast_nonneg n)
    have h1 := hf.norm_apply_le_one n
    have h2 := Pretentious.norm_dirichletTwist_le_one χ 0 n
    have hre : (f n * starRingEnd ℂ (Pretentious.dirichletTwist χ 0 n)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      simpa only [mul_one] using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    linarith
  · exact le_rfl

private lemma card_filter_mod_eq_zero_le {T M p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime M p) (a : ℕ) :
    ((Finset.range T).filter (fun t ↦ (a + t * M) % p = 0)).card ≤ T / p + 1 := by
  have : NeZero p := ⟨hp.ne'⟩
  calc
    ((Finset.range T).filter (fun t ↦ (a + t * M) % p = 0)).card
        ≤ (Finset.range (T / p + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun t ↦ t / p) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
            exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
          · intro t₁ ht₁ t₂ ht₂ hdiv
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
            dsimp only at hdiv
            have hunit : IsUnit (M : ZMod p) := (ZMod.isUnit_iff_coprime M p).mpr hcop
            have hz1 : ((a + t₁ * M : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero ht₁.2)
            have hz2 : ((a + t₂ * M : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero ht₂.2)
            push_cast at hz1 hz2
            have hsub : ((t₁ : ZMod p) - (t₂ : ZMod p)) * (M : ZMod p) = 0 := by
              linear_combination hz1 - hz2
            have hzeq : (t₁ : ZMod p) = (t₂ : ZMod p) :=
              sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hsub)
            have hmod : t₁ % p = t₂ % p := (ZMod.natCast_eq_natCast_iff' t₁ t₂ p).mp hzeq
            calc
              t₁ = p * (t₁ / p) + t₁ % p := (Nat.div_add_mod t₁ p).symm
              _ = p * (t₂ / p) + t₂ % p := by rw [hdiv, hmod]
              _ = t₂ := Nat.div_add_mod t₂ p
    _ = T / p + 1 := Finset.card_range _

private lemma exists_residue_avoiding_Icc {k p : ℕ} (hp : k + 1 < p) :
    ∃ c : ℕ, ∀ j ∈ Finset.Icc 1 (k + 1), ¬ p ∣ c + j := by
  let bad := (Finset.Icc 1 (k + 1)).image (fun j ↦ (p - j % p) % p)
  have hcard_lt : bad.card < (Finset.range p).card := by
    calc
      bad.card ≤ (Finset.Icc 1 (k + 1)).card := Finset.card_image_le
      _ = k + 1 := by simp
      _ < p := hp
      _ = (Finset.range p).card := (Finset.card_range p).symm
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hc_lt : c < p := Finset.mem_range.mp hc_mem
  refine ⟨c, fun j hj hdvd ↦ hc_not ?_⟩
  dsimp only [bad]
  refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
  have hj_mem := Finset.mem_Icc.mp hj
  have hmod0 : (c + j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hj_lt_p : j < p := lt_of_le_of_lt hj_mem.2 hp
  rw [Nat.mod_eq_of_lt hj_lt_p]
  have hcj_eq : c + j = p := by
    have hdm := Nat.div_add_mod (c + j) p
    have hne0 : (c + j) / p ≠ 0 := by
      intro h0
      rw [h0, mul_zero, hmod0, add_zero] at hdm
      omega
    have hlt2 : (c + j) / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hdiv1 : (c + j) / p = 1 := by
      generalize (c + j) / p = d at hne0 hlt2
      omega
    rw [hdiv1, mul_one, hmod0, add_zero] at hdm
    exact hdm.symm
  rw [show p - j = c by omega, Nat.mod_eq_of_lt hc_lt]

private lemma exists_crt_arith_prog_of_lengthFunction
    {f : ArithmeticFunction ℂ} {k q : ℕ} [NeZero q]
    (hf : IsLengthFunction f k) {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic)
    (P₀ : Finset ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k < p)
    (hgt : k / 2 < P₀.card) (B₀ : ℕ)
    (hB₀_gt_q : q < B₀) (hB₀_gt_k1 : k + 1 < B₀) (hB₀_gt_P₀ : ∀ p ∈ P₀, p < B₀) :
    ∃ n' M : ℕ, 0 < M ∧ (∀ p : ℕ, p.Prime → p ∣ M → p < B₀) ∧
      ∀ (t j : ℕ), j ∈ Finset.Icc 1 (k + 1) →
        (∀ p : ℕ, p.Prime → B₀ ≤ p → p ∣ n' + t * M + j → f p = χ (p : ZMod q)) →
        f (n' + t * M + j) = 1 := by
  by_cases hk1 : k = 1
  · subst hk1; exact absurd hf (not_isLengthFunction_one f)
  have hk2 : 2 ≤ k := by have := hf.2.1; omega
  let P₁ : Finset ℕ := P₀.erase (k + 1)
  have hP₁_prop : ∀ p ∈ P₁, p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k + 1 < p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hP₀ p hmem.2
    exact ⟨hp1, hp2, hp3, by omega⟩
  have hP₁_card : (k + 1) / 2 ≤ P₁.card := by
    by_cases hk1_mem : k + 1 ∈ P₀
    · have hk1_prime : (k + 1).Prime := (hP₀ (k + 1) hk1_mem).1
      have hk1_odd : Odd (k + 1) := hk1_prime.odd_of_ne_two (by omega)
      have hk_even : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk1_odd)
      have hcard_er : P₁.card = P₀.card - 1 := Finset.card_erase_of_mem hk1_mem
      rcases hk_even with ⟨m, rfl⟩
      omega
    · have hcard_er : P₁.card = P₀.card := congrArg Finset.card (Finset.erase_eq_of_notMem hk1_mem)
      omega
  let S_aux : Finset ℕ :=
    (Finset.range B₀).filter (fun p ↦ p.Prime ∧ ¬ p ∣ q ∧ f p ≠ χ (p : ZMod q) ∧ p ∉ P₁)
  let q' : ℕ := q * ∏ p ∈ S_aux, p
  have hq'_pos : 0 < q' := Nat.mul_pos (NeZero.pos q)
    (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.1.pos)
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  have hqq' : q ∣ q' := dvd_mul_right q _
  let χ' : DirichletCharacter ℂ q' := DirichletCharacter.changeLevel hqq' χ
  have hχ'_quad : χ'.IsQuadratic := by
    intro a
    by_cases hu : IsUnit a
    · rcases hu with ⟨u, rfl⟩
      dsimp only [χ']
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ hqq' u]
      exact hχ _
    · exact Or.inl (MulChar.map_nonunit χ' hu)
  let η' : ℕ → ℂ := fun p ↦ if p.Prime ∧ p ∣ q' then f p else 1
  have hη'_pm : ∀ p : ℕ, p.Prime → p ∣ q' → η' p = 1 ∨ η' p = -1 := by
    intro p hp hpq'
    dsimp only [η']
    rw [ite_eq_left ⟨hp, hpq'⟩]
    exact hf.1.2 p hp.one_lt.le
  let g' : ArithmeticFunction ℂ := modifiedCharacter χ' η'
  have hg'_mem : IsPmOneCompletelyMultiplicative g' :=
    isPmOneCompletelyMultiplicative_modifiedCharacter hχ'_quad hη'_pm
  have hprime_dvd_prod : ∀ {α : Type} [DecidableEq α] {p : ℕ} {S : Finset α} {g : α → ℕ},
      p.Prime → p ∣ ∏ r ∈ S, g r → ∃ r ∈ S, p ∣ g r := by
    intro α _ p S g hp hdvd
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpS
      · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
      · obtain ⟨r, hr, hpr⟩ := ih hpS
        exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
  have hP₁_not_dvd_q' : ∀ p ∈ P₁, ¬ p ∣ q' := by
    intro p hp hpq'
    obtain ⟨hp_prime, _, hpq, _⟩ := hP₁_prop p hp
    rcases hp_prime.dvd_mul.mp hpq' with h1 | h2
    · exact hpq h1
    · obtain ⟨r, hr, hpr⟩ := hprime_dvd_prod hp_prime h2
      have hreq : p = r :=
        (Nat.prime_dvd_prime_iff_eq hp_prime (Finset.mem_filter.mp hr).2.1).mp hpr
      subst hreq
      exact (Finset.mem_filter.mp hr).2.2.2.2 hp
  have hδ_le : minModifiedPrimes χ' η' (k + 1) ≤ (k + 1) / 2 :=
    minModifiedPrimes_le_half (by omega) hχ'_quad hη'_pm
  obtain ⟨R_set, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (hδ_le.trans hP₁_card)
  have hR_valid : IsValidModifiedPrimeSet q' (k + 1) R_set := fun p hp ↦
    ⟨(hP₁_prop p (hR_sub hp)).1, (hP₁_prop p (hR_sub hp)).2.2.2, hP₁_not_dvd_q' p (hR_sub hp)⟩
  have hmin_mem : minModifiedPrimes χ' η' (k + 1) ∈
      {r : ℕ | ∃ S : Finset ℕ, S.card = r ∧ IsValidModifiedPrimeSet q' (k + 1) S ∧
        HasPlusOneRun (g'.pmul (primeFlip (S : Set ℕ))) (k + 1)} := by
    refine Nat.sInf_mem ?_
    obtain ⟨P_w, hPw_card, hPw_gt⟩ := exists_distinct_primes_gt
      ((Finset.Icc 1 (k + 1)).filter (fun j ↦ g' (0 + j) = -1)).card (max (k + 1) q')
    have hPw_val : IsValidModifiedPrimeSet q' (k + 1) P_w := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hPw_gt p hp
      refine ⟨hp1, lt_of_le_of_lt (le_max_left _ _) hp2, fun hdvd ↦ ?_⟩
      have hle := Nat.le_of_dvd hq'_pos hdvd
      have hqlt : q' < p := lt_of_le_of_lt (le_max_right _ _) hp2
      omega
    exact ⟨_, P_w, hPw_card, hPw_val, lemma_2_1 (by omega) hχ'_quad hη'_pm 0 hPw_card hPw_val⟩
  obtain ⟨S_opt, hS_opt_card, hS_opt_val, ⟨n₀, hn₀_run⟩⟩ := hmin_mem
  let J₀ := (Finset.Icc 1 (k + 1)).filter (fun j ↦ g' (n₀ + j) = -1)
  have hJ₀_le_S : J₀.card ≤ S_opt.card := by
    have hmap : ∀ j ∈ J₀, ∃ p ∈ S_opt, p ∣ n₀ + j := by
      intro j hj
      by_contra hno
      push Not at hno
      have hj1 : 1 ≤ n₀ + j := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega
      have hfl1 : primeFlip (S_opt : Set ℕ) (n₀ + j) = 1 :=
        primeFlip_eq_one_of_forall_not_dvd hj1 fun p hpS _ ↦ hno p hpS
      have hpr1 := hn₀_run j (Finset.mem_filter.mp hj).1
      rw [ArithmeticFunction.pmul_apply, (Finset.mem_filter.mp hj).2, hfl1] at hpr1
      norm_num at hpr1
    choose φ hφS hφdvd using hmap
    refine Finset.card_le_card_of_injOn (fun j ↦ if hj : j ∈ J₀ then φ j hj else 0)
      (fun j hj ↦ by
        have hj' : j ∈ J₀ := hj
        simp only [hj', ↓reduceDIte]; exact hφS j hj')
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    dsimp only at heq
    have hj₁' : j₁ ∈ J₀ := hj₁
    have hj₂' : j₂ ∈ J₀ := hj₂
    simp only [hj₁', hj₂', ↓reduceDIte] at heq
    let p := φ j₁ hj₁'
    have hp_gt : k + 1 < p := (hS_opt_val p (hφS j₁ hj₁')).2.1
    have hd1 : p ∣ n₀ + j₁ := hφdvd j₁ hj₁'
    have hd2 : p ∣ n₀ + j₂ := by simpa only [p, heq] using hφdvd j₂ hj₂'
    have hj1_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁').1
    have hj2_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂').1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt'
    · have hsub : p ∣ (n₀ + j₂) - (n₀ + j₁) := Nat.dvd_sub hd2 hd1
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
    · rfl
    · have hsub : p ∣ (n₀ + j₁) - (n₀ + j₂) := Nat.dvd_sub hd1 hd2
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
  have hJ₀_le_R : J₀.card ≤ R_set.card := by omega
  obtain ⟨R₀, hR₀_sub_R, hR₀_card⟩ := Finset.exists_subset_card_eq hJ₀_le_R
  have hR₀_sub_P₁ : R₀ ⊆ P₁ := hR₀_sub_R.trans hR_sub
  have hR₀_valid : IsValidModifiedPrimeSet q' (k + 1) R₀ := fun p hp ↦
    hR_valid p (hR₀_sub_R hp)
  obtain ⟨n₁, hn₁_run⟩ :=
    lemma_2_1 (by omega) hχ'_quad hη'_pm n₀ hR₀_card hR₀_valid
  let h : ArithmeticFunction ℂ := g'.pmul (primeFlip (R₀ : Set ℕ))
  have hh_mem : IsPmOneCompletelyMultiplicative h :=
    hg'_mem.pmul (isPmOneCompletelyMultiplicative_primeFlip (R₀ : Set ℕ))
  let E_set : Finset ℕ := P₁ \ R₀
  have hh_eq_f_of_lt_B₀ : ∀ p : ℕ, p.Prime → p < B₀ → p ∉ E_set → h p = f p := by
    intro p hp hpB₀ hpE
    dsimp only [h, g', ArithmeticFunction.pmul_apply]
    by_cases hpR₀ : p ∈ R₀
    · have hpP₁ : p ∈ P₁ := hR₀_sub_P₁ hpR₀
      obtain ⟨_, hne_χ, hpq, _⟩ := hP₁_prop p hpP₁
      have hpq' : ¬ p ∣ q' := hP₁_not_dvd_q' p hpP₁
      have hg'p : modifiedCharacter χ' η' p = χ (p : ZMod q) := by
        rw [modifiedCharacter_prime_of_not_dvd _ _ hp hpq']
        dsimp only [χ']
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hqq'
          (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpq'))
      have hflp : primeFlip (R₀ : Set ℕ) p = -1 := by
        classical
        rw [primeFlip_prime _ hp, ite_eq_left (Finset.mem_coe.mpr hpR₀)]
      have hunit : IsUnit (p : ZMod q) :=
        (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
      have hχ_ne0 : χ (p : ZMod q) ≠ 0 := by
        have hmul : χ (p : ZMod q) * χ ((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [← map_mul]; simp
        exact left_ne_zero_of_mul_eq_one hmul
      have hχ_pm : χ (p : ZMod q) = 1 ∨ χ (p : ZMod q) = -1 := by
        rcases hχ (p : ZMod q) with h0 | h1 | hneg1
        · exact absurd h0 hχ_ne0
        · exact Or.inl h1
        · exact Or.inr hneg1
      rw [hg'p, hflp]
      rcases hf.1.2 p hp.one_lt.le with hf1 | hfn1 <;> rcases hχ_pm with hc1 | hc2
      · exact absurd (hf1.trans hc1.symm) hne_χ
      · rw [hf1, hc2]; norm_num
      · rw [hfn1, hc1]; norm_num
      · exact absurd (hfn1.trans hc2.symm) hne_χ
    · have hpP₁ : p ∉ P₁ := fun hp1 ↦ hpE (Finset.mem_sdiff.mpr ⟨hp1, hpR₀⟩)
      have hflp : primeFlip (R₀ : Set ℕ) p = 1 := by
        classical
        rw [primeFlip_prime _ hp, ite_eq_right (by simpa using hpR₀)]
      rw [hflp, mul_one]
      by_cases hpq' : p ∣ q'
      · rw [modifiedCharacter_prime_of_dvd _ _ hp hpq']
        dsimp only [η']
        rw [ite_eq_left ⟨hp, hpq'⟩]
      · have hpq : ¬ p ∣ q := fun hd ↦ hpq' (hd.trans hqq')
        have hnot_aux : p ∉ S_aux := fun hmem ↦
          hpq' (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) q)
        have hfeq : f p = χ (p : ZMod q) := by
          by_contra hne
          exact hnot_aux (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hpB₀, hp, hpq, hne, hpP₁⟩)
        rw [modifiedCharacter_prime_of_not_dvd _ _ hp hpq', hfeq]
        dsimp only [χ']
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hqq'
          (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpq'))
  let Q₀ : ℕ :=
    (∏ p ∈ q'.primeFactors,
      p ^ ((k + 1) + q'.factorization p +
        (Finset.Icc 1 (k + 1)).sup (fun j ↦ (n₁ + j).factorization p))) *
    (∏ p ∈ R₀,
      p ^ (1 + (Finset.Icc 1 (k + 1)).sup (fun j ↦ (n₁ + j).factorization p)))
  have hQ₀_pos : 0 < Q₀ := Nat.mul_pos
    (Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    (Finset.prod_pos fun p hp ↦ pow_pos (hR₀_valid p hp).1.pos _)
  have hq'_dvd_Q₀ : q' ∣ Q₀ := by
    refine dvd_mul_of_dvd_left ?_ _
    rw [← Nat.factorization_le_iff_dvd (NeZero.ne q')
      (Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne']
    intro p
    by_cases hpq' : p ∣ q'
    · by_cases hprime : p.Prime
      · have hp_mem : p ∈ q'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hprime, hpq', NeZero.ne q'⟩
        have hdvd_p := Finset.dvd_prod_of_mem
          (fun r : ℕ ↦ r ^ ((k + 1) + q'.factorization r +
            (Finset.Icc 1 (k + 1)).sup (fun j ↦ (n₁ + j).factorization r))) hp_mem
        exact (hprime.pow_dvd_iff_le_factorization
          (Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors hr).pos _).ne').mp
          ((Nat.pow_dvd_pow p (by omega)).trans hdvd_p)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpq']
  have hQ₀_exp_q' : ∀ j ∈ Finset.Icc 1 (k + 1), ∀ p : ℕ, p.Prime → p ∣ q' →
      p ^ ((n₁ + j).factorization p + q'.factorization p) ∣ Q₀ := by
    intro j hj p hprime hpq'
    refine dvd_mul_of_dvd_left ?_ _
    have hp_mem : p ∈ q'.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpq', NeZero.ne q'⟩
    have hdvd_p := Finset.dvd_prod_of_mem
      (fun r : ℕ ↦ r ^ ((k + 1) + q'.factorization r +
        (Finset.Icc 1 (k + 1)).sup (fun i ↦ (n₁ + i).factorization r))) hp_mem
    have hsup : (n₁ + j).factorization p ≤
        (Finset.Icc 1 (k + 1)).sup (fun i ↦ (n₁ + i).factorization p) :=
      Finset.le_sup (f := fun i ↦ (n₁ + i).factorization p) hj
    exact (Nat.pow_dvd_pow p (by omega)).trans hdvd_p
  have hQ₀_exp_R₀ : ∀ j ∈ Finset.Icc 1 (k + 1), ∀ p ∈ R₀,
      p ^ ((n₁ + j).factorization p + 1) ∣ Q₀ := by
    intro j hj p hp
    refine dvd_mul_of_dvd_right ?_ _
    have hdvd_p := Finset.dvd_prod_of_mem
      (fun r : ℕ ↦ r ^ (1 + (Finset.Icc 1 (k + 1)).sup (fun i ↦ (n₁ + i).factorization r))) hp
    have hsup : (n₁ + j).factorization p ≤
        (Finset.Icc 1 (k + 1)).sup (fun i ↦ (n₁ + i).factorization p) :=
      Finset.le_sup (f := fun i ↦ (n₁ + i).factorization p) hj
    exact (Nat.pow_dvd_pow p (by omega)).trans hdvd_p
  have hc_E : ∀ p : E_set, ∃ c : ℕ, ∀ j ∈ Finset.Icc 1 (k + 1), ¬ p.1 ∣ c + j := fun p ↦
    exists_residue_avoiding_Icc (hP₁_prop p.1 (Finset.mem_sdiff.mp p.2).1).2.2.2
  choose c_E hc_E_prop using hc_E
  let ι := Unit ⊕ E_set
  let mod_s : ι → ℕ := Sum.elim (fun _ ↦ Q₀) (fun p ↦ p.1)
  let tgt_s : ι → ℕ := Sum.elim (fun _ ↦ n₁) c_E
  have hmod_ne0 : ∀ i ∈ (Finset.univ : Finset ι), mod_s i ≠ 0 := by
    intro i _
    rcases i with _ | p
    · exact hQ₀_pos.ne'
    · exact (hP₁_prop p.1 (Finset.mem_sdiff.mp p.2).1).1.ne_zero
  have hmod_pp : Set.Pairwise (Finset.univ : Finset ι) (Function.onFun Nat.Coprime mod_s) := by
    intro i _ j _ hij
    have hcop_Q₀ : ∀ p : E_set, Nat.Coprime Q₀ p.1 := by
      intro p
      have hpP₁ := (Finset.mem_sdiff.mp p.2).1
      have hp_notR₀ := (Finset.mem_sdiff.mp p.2).2
      have hp_prime := (hP₁_prop p.1 hpP₁).1
      refine Nat.coprime_of_dvd fun r hr hrQ hrp ↦ ?_
      have hr_eq : r = p.1 := (Nat.prime_dvd_prime_iff_eq hr hp_prime).mp hrp
      subst hr_eq
      rcases hp_prime.dvd_mul.mp hrQ with h1 | h2
      · obtain ⟨u, hu, hud⟩ := hprime_dvd_prod hp_prime h1
        have hu_eq : p.1 = u :=
          Nat.prime_eq_prime_of_dvd_pow hp_prime (Nat.prime_of_mem_primeFactors hu) hud
        exact hP₁_not_dvd_q' p.1 hpP₁ (hu_eq ▸ (Nat.mem_primeFactors.mp hu).2.1)
      · obtain ⟨u, hu, hud⟩ := hprime_dvd_prod hp_prime h2
        have hu_eq : p.1 = u :=
          Nat.prime_eq_prime_of_dvd_pow hp_prime (hR₀_valid u hu).1 hud
        exact hp_notR₀ (hu_eq ▸ hu)
    rcases i with _ | a <;> rcases j with _ | b
    · exact absurd rfl hij
    · exact hcop_Q₀ b
    · exact (hcop_Q₀ a).symm
    · have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inr h)
      have hp_ne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      exact (Nat.coprime_primes (hP₁_prop a.1 (Finset.mem_sdiff.mp a.2).1).1
        (hP₁_prop b.1 (Finset.mem_sdiff.mp b.2).1).1).mpr hp_ne
  obtain ⟨n_crt, hn_crt⟩ := Nat.chineseRemainderOfFinset tgt_s mod_s Finset.univ hmod_ne0 hmod_pp
  let M : ℕ := ∏ i ∈ (Finset.univ : Finset ι), mod_s i
  have hM_pos : 0 < M := Finset.prod_pos fun i hi ↦ Nat.pos_of_ne_zero (hmod_ne0 i hi)
  let n' : ℕ := n_crt + M
  have hM_prime_lt_B₀ : ∀ p : ℕ, p.Prime → p ∣ M → p < B₀ := by
    intro p hp hpM
    dsimp only [M] at hpM
    obtain ⟨i, _, hpi⟩ := hprime_dvd_prod hp hpM
    rcases i with _ | r
    · dsimp only [mod_s, Sum.elim_inl, Q₀] at hpi
      rcases hp.dvd_mul.mp hpi with h1 | h2
      · obtain ⟨u, hu, hud⟩ := hprime_dvd_prod hp h1
        have hu_eq : p = u :=
          Nat.prime_eq_prime_of_dvd_pow hp (Nat.prime_of_mem_primeFactors hu) hud
        subst hu_eq
        rcases hp.dvd_mul.mp (Nat.mem_primeFactors.mp hu).2.1 with hq1 | haux
        · exact (Nat.le_of_dvd (NeZero.pos q) hq1).trans_lt hB₀_gt_q
        · obtain ⟨v, hv, hpv⟩ := hprime_dvd_prod hp haux
          have hv_eq : p = v :=
            (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hv).2.1).mp hpv
          subst hv_eq
          exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      · obtain ⟨u, hu, hud⟩ := hprime_dvd_prod hp h2
        have hu_eq : p = u := Nat.prime_eq_prime_of_dvd_pow hp (hR₀_valid u hu).1 hud
        subst hu_eq
        exact hB₀_gt_P₀ p (Finset.mem_of_mem_erase (hR₀_sub_P₁ hu))
    · dsimp only [mod_s, Sum.elim_inr] at hpi
      have hr_eq : p = r.1 :=
        (Nat.prime_dvd_prime_iff_eq hp (hP₁_prop r.1 (Finset.mem_sdiff.mp r.2).1).1).mp hpi
      rw [hr_eq]
      exact hB₀_gt_P₀ r.1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp r.2).1)
  have hh_shift : ∀ (t : ℕ) (j : ℕ), j ∈ Finset.Icc 1 (k + 1) →
      h (n' + t * M + j) = 1 := by
    intro t j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hQ₀_dvd_M : Q₀ ∣ M := Finset.dvd_prod_of_mem mod_s (Finset.mem_univ (Sum.inl ()))
    have hmod_Q₀ : n' + t * M + j ≡ n₁ + j [MOD Q₀] := by
      have h1 := hn_crt (Sum.inl ()) (Finset.mem_univ _)
      simp only [mod_s, tgt_s, Sum.elim_inl] at h1
      have hdiv_Q₀ : Q₀ ∣ M + t * M := dvd_add hQ₀_dvd_M (dvd_mul_of_dvd_right hQ₀_dvd_M t)
      rw [Nat.ModEq, Nat.add_mod, show (n' + t * M) % Q₀ = n₁ % Q₀ by
        rw [show n' + t * M = n_crt + (M + t * M) by dsimp only [n']; ring,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv_Q₀, add_zero, Nat.mod_mod]
        exact h1, ← Nat.add_mod]
    have hg'_eq : g' (n' + t * M + j) = g' (n₁ + j) :=
      modifiedCharacter_eq_of_modEq χ' η' (by omega) (by omega) hq'_dvd_Q₀
        (hQ₀_exp_q' j hj) hmod_Q₀
    have hfl_eq : primeFlip (R₀ : Set ℕ) (n' + t * M + j) =
        primeFlip (R₀ : Set ℕ) (n₁ + j) := by
      rw [primeFlip_eq_neg_one_pow_sum_factorization (fun p hp ↦ (hR₀_valid p hp).1) (by omega),
        primeFlip_eq_neg_one_pow_sum_factorization (fun p hp ↦ (hR₀_valid p hp).1) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hprime := (hR₀_valid p hp).1
      have hpow_dvd_Q₀ := hQ₀_exp_R₀ j hj p hp
      have hdiv_iff : ∀ e : ℕ, e ≤ (n₁ + j).factorization p + 1 →
          (p ^ e ∣ n' + t * M + j ↔ p ^ e ∣ n₁ + j) := by
        intro e he
        have he_dvd : p ^ e ∣ Q₀ := (Nat.pow_dvd_pow p he).trans hpow_dvd_Q₀
        rcases le_total (n₁ + j) (n' + t * M + j) with hle | hle
        · have hd1 : p ^ e ∣ (n' + t * M + j) - (n₁ + j) :=
            he_dvd.trans ((Nat.modEq_iff_dvd' hle).mp hmod_Q₀.symm)
          exact ⟨fun h1 ↦ by have := Nat.dvd_sub h1 hd1; rwa [Nat.sub_sub_self hle] at this,
            fun h1 ↦ by have := Nat.dvd_add h1 hd1; rwa [Nat.add_sub_of_le hle] at this⟩
        · have hd1 : p ^ e ∣ (n₁ + j) - (n' + t * M + j) :=
            he_dvd.trans ((Nat.modEq_iff_dvd' hle).mp hmod_Q₀)
          exact ⟨fun h1 ↦ by have := Nat.dvd_add h1 hd1; rwa [Nat.add_sub_of_le hle] at this,
            fun h1 ↦ by have := Nat.dvd_sub h1 hd1; rwa [Nat.sub_sub_self hle] at this⟩
      have hle_fac : p ^ (n₁ + j).factorization p ∣ n' + t * M + j :=
        (hdiv_iff _ (Nat.le_succ _)).mpr (Nat.ordProj_dvd (n₁ + j) p)
      have hnot_succ : ¬ p ^ ((n₁ + j).factorization p + 1) ∣ n' + t * M + j := fun hd ↦
        Nat.pow_succ_factorization_not_dvd (by omega) hprime ((hdiv_iff _ le_rfl).mp hd)
      have hlt_succ : (n' + t * M + j).factorization p < (n₁ + j).factorization p + 1 := by
        by_contra hge; push Not at hge
        exact hnot_succ ((hprime.pow_dvd_iff_le_factorization (by omega)).mpr hge)
      exact le_antisymm (Nat.lt_succ_iff.mp hlt_succ)
        ((hprime.pow_dvd_iff_le_factorization (by omega)).mp hle_fac)
    dsimp only [h]
    rw [ArithmeticFunction.pmul_apply, hg'_eq, hfl_eq]
    simpa [ArithmeticFunction.pmul_apply] using hn₁_run j hj
  have hE_not_dvd : ∀ (t : ℕ) (j : ℕ), j ∈ Finset.Icc 1 (k + 1) →
      ∀ p ∈ E_set, ¬ p ∣ n' + t * M + j := by
    intro t j hj p hp hp_dvd
    let pe : E_set := ⟨p, hp⟩
    have hpe_dvd_M : p ∣ M := Finset.dvd_prod_of_mem mod_s (Finset.mem_univ (Sum.inr pe))
    have h1 := hn_crt (Sum.inr pe) (Finset.mem_univ _)
    simp only [mod_s, tgt_s, Sum.elim_inr] at h1
    have hmod_c : n' + t * M + j ≡ c_E pe + j [MOD p] := by
      have hdiv_p : p ∣ M + t * M := dvd_add hpe_dvd_M (dvd_mul_of_dvd_right hpe_dvd_M t)
      rw [Nat.ModEq, Nat.add_mod, show (n' + t * M) % p = c_E pe % p by
        rw [show n' + t * M = n_crt + (M + t * M) by dsimp only [n']; ring,
          Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv_p, add_zero, Nat.mod_mod]
        exact h1, ← Nat.add_mod]
    have hdvd_c : p ∣ c_E pe + j := by
      rw [Nat.ModEq] at hmod_c
      exact Nat.dvd_iff_mod_eq_zero.mpr (hmod_c.symm.trans (Nat.mod_eq_zero_of_dvd hp_dvd))
    exact hc_E_prop pe j hj hdvd_c
  refine ⟨n', M, hM_pos, hM_prime_lt_B₀, fun t j hj hlarge ↦ ?_⟩
  have hj_mem := Finset.mem_Icc.mp hj
  have hval_pos : 1 ≤ n' + t * M + j := by omega
  have hfeq_h : f (n' + t * M + j) = h (n' + t * M + j) := by
    have hfac : ∏ p ∈ (n' + t * M + j).primeFactors, p ^ (n' + t * M + j).factorization p =
        n' + t * M + j := (Nat.prod_primeFactors_pow_factorization (by omega)).symm
    have h1 : f (n' + t * M + j) = ∏ p ∈ (n' + t * M + j).primeFactors,
        f p ^ (n' + t * M + j).factorization p := by
      conv_lhs => rw [← hfac]
      rw [hf.1.1.map_prod]
      exact Finset.prod_congr rfl fun p _ ↦ hf.1.1.map_pow p _
    have h2 : h (n' + t * M + j) = ∏ p ∈ (n' + t * M + j).primeFactors,
        h p ^ (n' + t * M + j).factorization p := by
      conv_lhs => rw [← hfac]
      rw [hh_mem.1.map_prod]
      exact Finset.prod_congr rfl fun p _ ↦ hh_mem.1.map_pow p _
    rw [h1, h2]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ n' + t * M + j := Nat.dvd_of_mem_primeFactors hp
    congr 1
    by_cases hpB₀ : p < B₀
    · refine (hh_eq_f_of_lt_B₀ p hprime hpB₀ fun hpE ↦ ?_).symm
      exact hE_not_dvd t j hj p hpE hpdvd
    · push Not at hpB₀
      have hpq' : ¬ p ∣ q' := by
        intro hd
        rcases hprime.dvd_mul.mp hd with h1 | h2
        · exact absurd ((Nat.le_of_dvd (NeZero.pos q) h1).trans_lt hB₀_gt_q) (by omega)
        · obtain ⟨r, hr, hpr⟩ := hprime_dvd_prod hprime h2
          have hreq : p = r :=
            (Nat.prime_dvd_prime_iff_eq hprime (Finset.mem_filter.mp hr).2.1).mp hpr
          subst hreq
          exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (by omega)
      have hpR₀ : p ∉ R₀ := fun hr ↦
        absurd (hB₀_gt_P₀ p (Finset.mem_of_mem_erase (hR₀_sub_P₁ hr))) (by omega)
      dsimp only [h, g', ArithmeticFunction.pmul_apply]
      have hflp : primeFlip (R₀ : Set ℕ) p = 1 := by
        classical
        rw [primeFlip_prime _ hprime, ite_eq_right (by simpa using hpR₀)]
      rw [hlarge p hprime hpB₀ hpdvd, modifiedCharacter_prime_of_not_dvd _ _ hprime hpq',
        hflp, mul_one]
      dsimp only [χ']
      simpa using (DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hqq'
        (Nat.isCoprime_iff_coprime.mpr (hprime.coprime_iff_not_dvd.mpr hpq'))).symm
  rw [hfeq_h]
  exact hh_shift t j hj

private lemma exists_shift_avoiding_bad_primes {f : ArithmeticFunction ℂ} {k q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hsum_bad : Summable fun n : ℕ ↦
      if n.Prime ∧ ¬ n ∣ q ∧ f n ≠ χ (n : ZMod q) then (1 : ℝ) / (n : ℝ) else 0)
    {B₀ : ℕ} (hB₀_gt_q : q < B₀)
    (htail_B₀ : ∀ N : ℕ, B₀ ≤ N →
      ∑ n ∈ Finset.Ico B₀ N,
        (if n.Prime ∧ ¬ n ∣ q ∧ f n ≠ χ (n : ZMod q) then (1 : ℝ) / (n : ℝ) else 0) ≤
        1 / (4 * ((k + 1 : ℕ) : ℝ)))
    {n' M : ℕ} (hM_pos : 0 < M) (hM_prime_lt_B₀ : ∀ p : ℕ, p.Prime → p ∣ M → p < B₀) :
    ∃ t₀ : ℕ, ∀ j ∈ Finset.Icc 1 (k + 1),
      ∀ p : ℕ, p.Prime → B₀ ≤ p → p ∣ n' + t₀ * M + j → f p = χ (p : ZMod q) := by
  let badTerm : ℕ → ℝ := fun n ↦
    if n.Prime ∧ ¬ n ∣ q ∧ f n ≠ χ (n : ZMod q) then (1 : ℝ) / (n : ℝ) else 0
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsum_bad.hasSum.tendsto_sum_nat
    (1 / (16 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))) (by positivity)
  let B₁ : ℕ := max B₀ (N₂ + 1)
  have htail_B₁ : ∀ N : ℕ, B₁ ≤ N →
      ∑ n ∈ Finset.Ico B₁ N, badTerm n ≤
        1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
    intro N hBN
    have hd1 := hN₂ B₁ (by have := le_max_right B₀ (N₂ + 1); omega)
    have hd2 := hN₂ N (by have := le_max_right B₀ (N₂ + 1); omega)
    rw [Real.dist_eq] at hd1 hd2
    have hsplit : ∑ n ∈ Finset.range N, badTerm n =
        (∑ n ∈ Finset.range B₁, badTerm n) + ∑ n ∈ Finset.Ico B₁ N, badTerm n :=
      (Finset.sum_range_add_sum_Ico badTerm hBN).symm
    have h1 : ∑' n, badTerm n - ∑ n ∈ Finset.range B₁, badTerm n ≤
        1 / (16 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by linarith [(abs_lt.mp hd1).1]
    have h2 : ∑ n ∈ Finset.range N, badTerm n - ∑' n, badTerm n ≤
        1 / (16 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by linarith [(abs_lt.mp hd2).2]
    have h3 : 1 / (16 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) +
        1 / (16 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) =
        1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by ring
    linarith
  have hB₀_pos : 0 < B₀ := lt_of_le_of_lt (Nat.zero_le q) hB₀_gt_q
  have hB₀_le_B₁ : B₀ ≤ B₁ := le_max_left B₀ (N₂ + 1)
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le hB₀_pos hB₀_le_B₁
  let T : ℕ := max (n' + k + 2) (8 * (k + 1) * (B₁ + 1) + 1)
  have hT_pos : 0 < T := by
    have := le_max_left (n' + k + 2) (8 * (k + 1) * (B₁ + 1) + 1); omega
  have hB₁_le_T : B₁ ≤ T := by
    have h1 := le_max_right (n' + k + 2) (8 * (k + 1) * (B₁ + 1) + 1)
    have h2 : B₁ ≤ 8 * (k + 1) * (B₁ + 1) + 1 := by nlinarith
    exact h2.trans h1
  have hB₁_le_ub : B₁ ≤ (M + 1) * T + 1 := by
    have h1 : T ≤ (M + 1) * T := Nat.le_mul_of_pos_left T (by omega)
    omega
  let P_all := (Finset.Ico B₀ ((M + 1) * T + 1)).filter
    (fun p ↦ p.Prime ∧ ¬ p ∣ q ∧ f p ≠ χ (p : ZMod q))
  let badT := (Finset.Icc 1 (k + 1)).biUnion fun j ↦
    P_all.biUnion fun p ↦ (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)
  have hcop_Mp : ∀ p ∈ P_all, Nat.Coprime M p := by
    intro p hp
    obtain ⟨hpB₀, _⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    exact (hp_pr.coprime_iff_not_dvd.mpr fun hd ↦ by have := hM_prime_lt_B₀ p hp_pr hd; omega).symm
  have hbad_card_lt : (badT.card : ℝ) < (T : ℝ) := by
    let P_lo := P_all.filter (fun p ↦ p < B₁)
    let P_mid := P_all.filter (fun p ↦ B₁ ≤ p ∧ p ≤ T)
    let P_hi := P_all.filter (fun p ↦ T < p)
    have hP_cov : P_all ⊆ P_lo ∪ (P_mid ∪ P_hi) := by
      intro p hp
      simp only [P_lo, P_mid, P_hi, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p < B₁
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p ≤ T
        · exact Or.inr (Or.inl ⟨hp, Nat.not_lt.mp h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, Nat.not_le.mp h2⟩)
    have hbi_le : ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ),
        ((S.biUnion F).card : ℝ) ≤ ∑ x ∈ S, ((F x).card : ℝ) := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 : ((F a ∪ S.biUnion F).card : ℝ) ≤ ((F a).card : ℝ) + ((S.biUnion F).card : ℝ) := by
          exact_mod_cast Finset.card_union_le (F a) (S.biUnion F)
        linarith
    have hinner_le : ∀ j ∈ Finset.Icc 1 (k + 1),
        ((P_all.biUnion fun p ↦
          (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) ≤
          ∑ p ∈ P_lo, (((T / p + 1 : ℕ) : ℝ)) +
          ∑ p ∈ P_mid, (((T / p + 1 : ℕ) : ℝ)) +
          ∑ p ∈ P_hi, (((T / p + 1 : ℕ) : ℝ)) := by
      intro j _
      have hsub_u : (P_all.biUnion fun p ↦
          (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)) ⊆
          ((P_lo ∪ (P_mid ∪ P_hi)).biUnion fun p ↦
            (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)) := by
        intro t ht
        simp only [Finset.mem_biUnion] at ht ⊢
        obtain ⟨p, hp, htp⟩ := ht
        exact ⟨p, hP_cov hp, htp⟩
      have h1 : (((P_all.biUnion fun p ↦
          (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ)) ≤
          ∑ p ∈ P_lo ∪ (P_mid ∪ P_hi),
            (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_u)).trans (hbi_le _ _)
      have h2 : ∑ p ∈ P_lo ∪ (P_mid ∪ P_hi),
          (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) ≤
          (∑ p ∈ P_lo, (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ)) +
          ((∑ p ∈ P_mid, (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ)) +
           ∑ p ∈ P_hi,
             (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ)) := by
        have hu1 := Finset.sum_union_inter (s₁ := P_lo) (s₂ := P_mid ∪ P_hi)
          (f := fun p ↦ (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ))
        have hu2 := Finset.sum_union_inter (s₁ := P_mid) (s₂ := P_hi)
          (f := fun p ↦ (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ))
        have hnn1 : 0 ≤ ∑ p ∈ P_lo ∩ (P_mid ∪ P_hi),
            (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hnn2 : 0 ≤ ∑ p ∈ P_mid ∩ P_hi,
            (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      have hbound_each : ∀ S : Finset ℕ, S ⊆ P_all →
          ∑ p ∈ S, (((Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) ≤
            ∑ p ∈ S, (((T / p + 1 : ℕ) : ℝ)) := by
        intro S hS
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpP := hS hp
        exact Nat.cast_le.mpr
          (card_filter_mod_eq_zero_le (Finset.mem_filter.mp hpP).2.1.pos (hcop_Mp p hpP) _)
      linarith [hbound_each P_lo (Finset.filter_subset _ _),
        hbound_each P_mid (Finset.filter_subset _ _),
        hbound_each P_hi (Finset.filter_subset _ _)]
    have hlo_sum : ∑ p ∈ P_lo, (((T / p + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) := by
      have hterm : ∀ p ∈ P_lo, (((T / p + 1 : ℕ) : ℝ)) ≤ (T : ℝ) * badTerm p + 1 := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_all := Finset.mem_filter.mp hp_mem.1
        have hbad_p : badTerm p = (1 : ℝ) / (p : ℝ) := by
          dsimp only [badTerm]; rw [ite_eq_left hp_all.2]
        rw [hbad_p, Nat.cast_add, Nat.cast_one, mul_one_div]
        have hdiv : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith
      have hsub_ico : P_lo ⊆ Finset.Ico B₀ B₁ := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem.1).1).1, hp_mem.2⟩
      have hcard_lo : (P_lo.card : ℝ) ≤ (B₁ : ℝ) := by
        have hsub_r : P_lo ⊆ Finset.range B₁ := fun p hp ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp (hsub_ico hp)).2
        calc
          (P_lo.card : ℝ) ≤ ((Finset.range B₁).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_r)
          _ = (B₁ : ℝ) := by simp
      have htail0 := mul_le_mul_of_nonneg_left
        (htail_B₀ B₁ (le_max_left B₀ (N₂ + 1))) (Nat.cast_nonneg T)
      calc
        ∑ p ∈ P_lo, (((T / p + 1 : ℕ) : ℝ))
            ≤ ∑ p ∈ P_lo, ((T : ℝ) * badTerm p + 1) := Finset.sum_le_sum hterm
        _ = (T : ℝ) * (∑ p ∈ P_lo, badTerm p) + (P_lo.card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (T : ℝ) * (∑ p ∈ Finset.Ico B₀ B₁, badTerm p) + (B₁ : ℝ) := by
              refine add_le_add (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by
                  dsimp only [badTerm]; split_ifs <;> positivity) (Nat.cast_nonneg T)) hcard_lo
        _ ≤ (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) := by
              linarith [show (T : ℝ) * (1 / (4 * ((k + 1 : ℕ) : ℝ))) =
                (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) by ring]
    have hmid_sum : ∑ p ∈ P_mid, (((T / p + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ p ∈ P_mid, (((T / p + 1 : ℕ) : ℝ)) ≤ 2 * (T : ℝ) * badTerm p := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_all := Finset.mem_filter.mp hp_mem.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_all.2.1.pos
        have hp_le_T : (p : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hp_mem.2.2
        have hbad_p : badTerm p = (1 : ℝ) / (p : ℝ) := by
          dsimp only [badTerm]; rw [ite_eq_left hp_all.2]
        rw [hbad_p, Nat.cast_add, Nat.cast_one]
        have h1_le : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_T
        have hdiv_le : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := Nat.cast_div_le
        linarith [show 2 * (T : ℝ) * (1 / (p : ℝ)) = 2 * ((T : ℝ) / (p : ℝ)) by ring]
      have hsub_ico : P_mid ⊆ Finset.Ico B₁ ((M + 1) * T + 1) := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        exact Finset.mem_Ico.mpr ⟨hp_mem.2.1,
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem.1).1).2⟩
      calc
        ∑ p ∈ P_mid, (((T / p + 1 : ℕ) : ℝ))
            ≤ ∑ p ∈ P_mid, 2 * (T : ℝ) * badTerm p := Finset.sum_le_sum hterm
        _ = 2 * (T : ℝ) * ∑ p ∈ P_mid, badTerm p := by rw [← Finset.mul_sum]
        _ ≤ 2 * (T : ℝ) * ∑ p ∈ Finset.Ico B₁ ((M + 1) * T + 1), badTerm p :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by
                  dsimp only [badTerm]; split_ifs <;> positivity) (by positivity)
        _ ≤ 2 * (T : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (htail_B₁ _ hB₁_le_ub) (by positivity)
        _ ≤ (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) := by
              have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
                simp
              have hden_le : 4 * ((k + 1 : ℕ) : ℝ) ≤
                  4 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by nlinarith
              calc
                2 * (T : ℝ) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))) =
                    (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by ring
                _ ≤ (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity) hden_le
    have hhi_sum : ∑ p ∈ P_hi, (((T / p + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ p ∈ P_hi, (((T / p + 1 : ℕ) : ℝ)) ≤
          ((M + 1 : ℕ) : ℝ) * (T : ℝ) * badTerm p := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_all := Finset.mem_filter.mp hp_mem.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_all.2.1.pos
        have hp_le : (p : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (T : ℝ) := by
          have h1 : p ≤ (M + 1) * T :=
            Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hp_all.1).2
          simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr h1
        have hdiv0 : T / p = 0 := Nat.div_eq_of_lt hp_mem.2
        have hbad_p : badTerm p = (1 : ℝ) / (p : ℝ) := by
          dsimp only [badTerm]; rw [ite_eq_left hp_all.2]
        rw [hdiv0, zero_add, Nat.cast_one, hbad_p]
        have h1_le : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (T : ℝ) / (p : ℝ) :=
          (one_le_div hp_pos).mpr hp_le
        linarith [show ((M + 1 : ℕ) : ℝ) * (T : ℝ) * (1 / (p : ℝ)) =
          ((M + 1 : ℕ) : ℝ) * (T : ℝ) / (p : ℝ) by ring]
      have hsub_ico : P_hi ⊆ Finset.Ico B₁ ((M + 1) * T + 1) := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        exact Finset.mem_Ico.mpr ⟨hB₁_le_T.trans (le_of_lt hp_mem.2),
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem.1).1).2⟩
      calc
        ∑ p ∈ P_hi, (((T / p + 1 : ℕ) : ℝ))
            ≤ ∑ p ∈ P_hi, ((M + 1 : ℕ) : ℝ) * (T : ℝ) * badTerm p := Finset.sum_le_sum hterm
        _ = ((M + 1 : ℕ) : ℝ) * (T : ℝ) * ∑ p ∈ P_hi, badTerm p := by rw [← Finset.mul_sum]
        _ ≤ ((M + 1 : ℕ) : ℝ) * (T : ℝ) * ∑ p ∈ Finset.Ico B₁ ((M + 1) * T + 1), badTerm p :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ ↦ by
                  dsimp only [badTerm]; split_ifs <;> positivity) (by positivity)
        _ ≤ ((M + 1 : ℕ) : ℝ) * (T : ℝ) *
              (1 / (8 * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (htail_B₁ _ hB₁_le_ub) (by positivity)
        _ = (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ)) := by field_simp
    have htotal : (badT.card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) *
          ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) +
            (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) := by
      calc
        (badT.card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (k + 1),
            ((P_all.biUnion fun p ↦
              (Finset.range T).filter (fun t ↦ (n' + j + t * M) % p = 0)).card : ℝ) :=
          hbi_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 (k + 1),
              ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) +
                (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun j hj ↦ by linarith [hinner_le j hj]
        _ = ((k + 1 : ℕ) : ℝ) *
              ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) +
                (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) := by
              simp [nsmul_eq_mul]; ring
    have hT_big : 8 * ((k + 1 : ℕ) : ℝ) * (B₁ : ℝ) < (T : ℝ) := by
      have h1 : 8 * (k + 1) * (B₁ + 1) + 1 ≤ T :=
        le_max_right (n' + k + 2) (8 * (k + 1) * (B₁ + 1) + 1)
      have h2 : 8 * (k + 1) * B₁ < T := by
        have hstep : 8 * (k + 1) * B₁ < 8 * (k + 1) * (B₁ + 1) + 1 := by nlinarith
        exact lt_of_lt_of_le hstep h1
      simpa [Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr h2
    have hsimp_rhs : ((k + 1 : ℕ) : ℝ) *
        ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) +
          (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) =
        5 * (T : ℝ) / 8 + ((k + 1 : ℕ) : ℝ) * (B₁ : ℝ) := by
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      have hf1 : ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))) = (T : ℝ) / 4 := by
        field_simp
      have hf2 : ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) = (T : ℝ) / 8 := by
        field_simp
      calc
        ((k + 1 : ℕ) : ℝ) *
            ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (B₁ : ℝ) +
              (T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) + (T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) =
            ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))) +
              ((k + 1 : ℕ) : ℝ) * (B₁ : ℝ) +
              ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))) +
              ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (8 * ((k + 1 : ℕ) : ℝ))) := by ring
        _ = (T : ℝ) / 4 + ((k + 1 : ℕ) : ℝ) * (B₁ : ℝ) + (T : ℝ) / 4 + (T : ℝ) / 8 := by
              rw [hf1, hf2]
        _ = 5 * (T : ℝ) / 8 + ((k + 1 : ℕ) : ℝ) * (B₁ : ℝ) := by ring
    linarith
  have hbad_lt_nat : badT.card < (Finset.range T).card := by
    rw [Finset.card_range]
    exact (Nat.cast_lt (α := ℝ)).mp hbad_card_lt
  obtain ⟨t₀, ht₀_range, ht₀_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  have ht₀_lt : t₀ < T := Finset.mem_range.mp ht₀_range
  refine ⟨t₀, fun j hj p hprime hpB₀ hpdvd ↦ ?_⟩
  have hj_mem := Finset.mem_Icc.mp hj
  have hval_pos : 1 ≤ n' + t₀ * M + j := by omega
  have hp_le_ub : p ≤ (M + 1) * T := by
    have hT_gt_nk : n' + k + 2 ≤ T :=
      le_max_left (n' + k + 2) (8 * (k + 1) * (B₁ + 1) + 1)
    have h1 : p ≤ n' + t₀ * M + j := Nat.le_of_dvd hval_pos hpdvd
    nlinarith
  have hpq : ¬ p ∣ q := fun hd ↦
    absurd ((Nat.le_of_dvd (NeZero.pos q) hd).trans_lt hB₀_gt_q) (by omega)
  by_contra hne
  refine ht₀_not_bad (Finset.mem_biUnion.mpr ⟨j, hj,
    Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpB₀, Nat.lt_succ_of_le hp_le_ub⟩,
        hprime, hpq, hne⟩,
      Finset.mem_filter.mpr ⟨ht₀_range, ?_⟩⟩⟩)
  have hcomm : n' + j + t₀ * M = n' + t₀ * M + j := by ring
  rw [hcomm]
  exact Nat.mod_eq_zero_of_dvd hpdvd

private lemma card_subset_J_le {f : ArithmeticFunction ℂ} {k q : ℕ} [NeZero q]
    (hf : IsLengthFunction f k) {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic)
    (hpret : Pretentious.IsPretentious f (Pretentious.dirichletTwist χ 0))
    (P₀ : Finset ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k < p) :
    P₀.card ≤ k / 2 := by
  by_contra hgt
  push Not at hgt
  let badTerm : ℕ → ℝ := fun n ↦
    if n.Prime ∧ ¬ n ∣ q ∧ f n ≠ χ (n : ZMod q) then (1 : ℝ) / (n : ℝ) else 0
  have hsum_bad : Summable badTerm := summable_bad_prime_inv hf.1 hχ hpret
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum_bad.hasSum.tendsto_sum_nat
    (1 / (8 * ((k + 1 : ℕ) : ℝ))) (by positivity)
  let B₀ : ℕ := max (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1))
  have hB₀_gt_q : q < B₀ := by
    have h1 := le_trans (le_max_left (q + k + 2) (P₀.sup id + 1))
      (le_max_right (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1)))
    omega
  have hB₀_gt_k1 : k + 1 < B₀ := by
    have h1 := le_trans (le_max_left (q + k + 2) (P₀.sup id + 1))
      (le_max_right (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1)))
    omega
  have hB₀_gt_P₀ : ∀ p ∈ P₀, p < B₀ := by
    intro p hp
    have h1 : p ≤ P₀.sup id := Finset.le_sup (f := id) hp
    have h2 : P₀.sup id + 1 ≤ B₀ :=
      le_trans (le_max_right (q + k + 2) (P₀.sup id + 1))
        (le_max_right (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1)))
    omega
  have htail_B₀ : ∀ N : ℕ, B₀ ≤ N →
      ∑ n ∈ Finset.Ico B₀ N, badTerm n ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
    intro N hBN
    have hd1 := hN₁ B₀ (by have := le_max_left (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1)); omega)
    have hd2 := hN₁ N (by have := le_max_left (N₁ + 1) (max (q + k + 2) (P₀.sup id + 1)); omega)
    rw [Real.dist_eq] at hd1 hd2
    have hsplit : ∑ n ∈ Finset.range N, badTerm n =
        (∑ n ∈ Finset.range B₀, badTerm n) + ∑ n ∈ Finset.Ico B₀ N, badTerm n :=
      (Finset.sum_range_add_sum_Ico badTerm hBN).symm
    have h1 : ∑' n, badTerm n - ∑ n ∈ Finset.range B₀, badTerm n ≤
        1 / (8 * ((k + 1 : ℕ) : ℝ)) := by linarith [(abs_lt.mp hd1).1]
    have h2 : ∑ n ∈ Finset.range N, badTerm n - ∑' n, badTerm n ≤
        1 / (8 * ((k + 1 : ℕ) : ℝ)) := by linarith [(abs_lt.mp hd2).2]
    have h3 : 1 / (8 * ((k + 1 : ℕ) : ℝ)) + 1 / (8 * ((k + 1 : ℕ) : ℝ)) =
        1 / (4 * ((k + 1 : ℕ) : ℝ)) := by ring
    linarith
  obtain ⟨n', M, hM_pos, hM_prime_lt_B₀, hprog⟩ :=
    exists_crt_arith_prog_of_lengthFunction hf hχ P₀ hP₀ hgt B₀ hB₀_gt_q hB₀_gt_k1 hB₀_gt_P₀
  obtain ⟨t₀, ht₀⟩ :=
    exists_shift_avoiding_bad_primes hsum_bad hB₀_gt_q htail_B₀ hM_pos hM_prime_lt_B₀
  exact hf.2.2.2 ⟨n' + t₀ * M, fun j hj ↦ hprog t₀ j hj (ht₀ j hj)⟩

/-- **Corollary 1.4(b)** (`main.tex` lines 203–208): Suppose $f \in \mathcal{M}'$ is a length-$k$
function pretentious to a real Dirichlet character $\chi_q$ modulo $q > 1$. Then the set
$\mathcal{J}(k) = \{p \in \mathcal{P} : f(p) \ne \chi_q(p),\, p \nmid q,\, p > k\}$
is finite and satisfies $|\mathcal{J}(k)| \le \lfloor k / 2 \rfloor$. -/
theorem corollary_1_4_b {f : ArithmeticFunction ℂ} {k q : ℕ} [NeZero q]
    (hf : IsLengthFunction f k) (_hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic)
    (hpret : Pretentious.IsPretentious f (Pretentious.dirichletTwist χ 0)) :
    {p : ℕ | p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k < p}.Finite ∧
      Set.ncard {p : ℕ | p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k < p} ≤ k / 2 := by
  let J_set : Set ℕ := {p : ℕ | p.Prime ∧ f p ≠ χ (p : ZMod q) ∧ ¬ p ∣ q ∧ k < p}
  change J_set.Finite ∧ J_set.ncard ≤ k / 2
  have hfin : J_set.Finite := by
    by_contra hinf
    obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k / 2 + 1)
    have hle := card_subset_J_le hf hχ hpret P₀ fun p hp ↦ hP₀_sub hp
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact card_subset_J_le hf hχ hpret hfin.toFinset fun p hp ↦ hfin.mem_toFinset.mp hp

end Corollary14b

end Papers.arxiv_2404_04981

