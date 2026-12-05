module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Emma Hogan, Freddie
   Illingworth, Lukas Michel, Julien Portier, Jun Yan, "Exponential odd-distance sets under the
   Manhattan metric", arXiv:2410.18281 (v1), https://arxiv.org/abs/2410.18281. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18281.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rational and Dyadic Coordinate Reductions for Manhattan Odd-Distance Sets

Coordinate spacing, rational linear-system perturbation, and odd-integer denominator clearing for
Manhattan odd-distance sets in $\mathbb{R}^n$, following Alberto Espuny Díaz, Emma Hogan,
Freddie Illingworth, Lukas Michel, Julien Portier, and Jun Yan, *Exponential Odd-Distance Sets
under the Manhattan Metric* (`main.tex`).

## Main declarations

* `PiLp.exists_isOddDistanceSet_ncard_eq_and_two_le_abs_sub`: every Manhattan odd-distance set
  $P \subseteq \mathbb{R}^n$ admits a Manhattan odd-distance set $P' \subseteq \mathbb{R}^n$ of the
  same cardinality in which $|p_i - q_i| \ge 2$ for all distinct $p, q \in P'$ and all coordinates
  $i$.
* `PiLp.exists_ratGrid_isOddDistanceSet_ncard_eq`: every Manhattan odd-distance set
  $P \subseteq \mathbb{R}^n$ admits a rational Manhattan odd-distance set
  $Q \subseteq \mathbb{Q}^n$ of the same cardinality.
* `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq`: every Manhattan odd-distance set
  $P \subseteq \mathbb{R}^n$ admits a dyadic rational Manhattan odd-distance set
  $Q \subseteq \mathcal{T}^n$ of the same cardinality.
* `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber`: in every dimension
  $n$, the extremal cardinality $\mathrm{odd}_1(n)$ is attained by a Manhattan odd-distance subset
  of the dyadic rational grid $\mathcal{T}^n$.
* `PiLp.planarNonDyadicRatPair`, `PiLp.planarNonDyadicRatPair_def`,
  `PiLp.mem_planarNonDyadicRatPair`, `PiLp.planarNonDyadicRatPair_spec`: explicit non-dyadic
  rational Manhattan odd-distance pair in $\mathbb{R}^2$ whose odd-integer dilation by $3$ lies
  in the dyadic rational grid $\mathcal{T}^2$.

## Source correspondence

* `main.tex`:
  - Lemma 5 (`lem:rational`, lines 533–573):
    `PiLp.exists_isOddDistanceSet_ncard_eq_and_two_le_abs_sub`,
    `PiLp.exists_ratGrid_isOddDistanceSet_ncard_eq`.
  - Proposition 3 (`prop:powerof2`, lines 428–431, 577–582):
    `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq`,
    `PiLp.exists_dyadicGrid_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber`,
    `PiLp.planarNonDyadicRatPair`, `PiLp.planarNonDyadicRatPair_spec`.
-/

public section

namespace Papers.arxiv_2410_18281

namespace PiLp

/-! ### Section 1: All-Coordinates Spacing of Manhattan Odd-Distance Sets -/

/-- Single-coordinate spacing step: given a Manhattan odd-distance set `P` and a coordinate `i₀`,
sorting `P` along `i₀` and adding even-integer shifts `2 * a` to coordinate `i₀` produces a
bijective Manhattan odd-distance set `P'` that leaves all coordinates `j ≠ i₀` unchanged and
enforces `2 ≤ |p i₀ - q i₀|` for all distinct `p, q ∈ P'`. -/
private lemma exists_isOddDistanceSet_two_le_abs_sub_at {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) (i₀ : Fin n) :
    ∃ (P' : Set (PiLp 1 fun _ : Fin n ↦ ℝ)) (φ : P' ≃ P),
      Set.IsOddDistanceSet P' ∧
      (∀ x : P', ∀ j : Fin n, j ≠ i₀ → x.val j = (φ x).val j) ∧
      ∀ ⦃p : PiLp 1 fun _ : Fin n ↦ ℝ⦄, p ∈ P' →
      ∀ ⦃q : PiLp 1 fun _ : Fin n ↦ ℝ⦄, q ∈ P' →
      p ≠ q → 2 ≤ |p i₀ - q i₀| := by
  classical
  have hfin : P.Finite := hP.finite
  let m := hfin.toFinset.card
  let e₀ : Fin m ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  let e₁ : Fin m ≃ P := e₀.trans (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset)
  let f : Fin m → ℝ := fun a ↦ (e₁ a).val i₀
  let e : Fin m ≃ P := (Tuple.sort f).trans e₁
  let p : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun a ↦ (e a).val
  have hp_mem : ∀ a : Fin m, p a ∈ P := fun a ↦ (e a).property
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hmono : Monotone (fun a : Fin m ↦ p a i₀) := Tuple.monotone_sort f
  let q : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun a ↦
    WithLp.toLp 1 fun j ↦ p a j + if j = i₀ then 2 * (a.val : ℝ) else 0
  have hq_lt_sep : ∀ {a b : Fin m}, a < b → 2 ≤ q b i₀ - q a i₀ := by
    intro a b hab
    have hle : p a i₀ ≤ p b i₀ := hmono hab.le
    have hab_nat : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    change 2 ≤ (p b i₀ + if i₀ = i₀ then 2 * (b.val : ℝ) else 0) -
      (p a i₀ + if i₀ = i₀ then 2 * (a.val : ℝ) else 0)
    simp only [↓reduceIte]
    linarith
  have hq_abs_sep : ∀ {a b : Fin m}, a ≠ b → 2 ≤ |q a i₀ - q b i₀| := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsep := hq_lt_sep hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hsep
    · exact (hab rfl).elim
    · have hsep := hq_lt_sep hgt
      rw [abs_of_nonneg (by linarith)]
      exact hsep
  have hq_inj : Function.Injective q := by
    intro a b heq
    by_contra hab
    have h2 := hq_abs_sep hab
    rw [heq, sub_self, abs_zero] at h2
    linarith
  have hq_dist_lt : ∀ {a b : Fin m}, a < b →
      dist (q b) (q a) = dist (p b) (p a) + 2 * ((b.val : ℝ) - (a.val : ℝ)) := by
    intro a b hab
    rw [manhattan_dist_eq_sum, manhattan_dist_eq_sum]
    have hite_sum : (2 * ((b.val : ℝ) - (a.val : ℝ))) =
        ∑ j : Fin n, if j = i₀ then 2 * ((b.val : ℝ) - (a.val : ℝ)) else 0 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hite_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      have hle : p a j ≤ p b j := hmono hab.le
      have hsep := hq_lt_sep hab
      change |(p b j + if j = j then 2 * (b.val : ℝ) else 0) -
          (p a j + if j = j then 2 * (a.val : ℝ) else 0)| =
        |p b j - p a j| + if j = j then 2 * ((b.val : ℝ) - (a.val : ℝ)) else 0
      change 2 ≤ (p b j + if j = j then 2 * (b.val : ℝ) else 0) -
          (p a j + if j = j then 2 * (a.val : ℝ) else 0) at hsep
      simp only [↓reduceIte] at hsep ⊢
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · change |(p b j + if j = i₀ then 2 * (b.val : ℝ) else 0) -
          (p a j + if j = i₀ then 2 * (a.val : ℝ) else 0)| =
        |p b j - p a j| + if j = i₀ then 2 * ((b.val : ℝ) - (a.val : ℝ)) else 0
      simp only [hj, ↓reduceIte, add_zero]
  have hq_odd_lt : ∀ {a b : Fin m}, a < b →
      ∃ k : ℤ, Odd k ∧ dist (q b) (q a) = (k : ℝ) := by
    intro a b hab
    obtain ⟨k, hk, hdist⟩ :=
      Set.isOddDistanceSet_def.mp hP (hp_mem b) (hp_mem a) (hp_inj.ne hab.ne')
    refine ⟨k + 2 * ((b.val : ℤ) - (a.val : ℤ)), ?_, ?_⟩
    · rcases hk with ⟨r, rfl⟩
      exact ⟨r + (b.val : ℤ) - (a.val : ℤ), by ring⟩
    · rw [hq_dist_lt hab, hdist]
      push_cast
      ring
  have hP'_odd : Set.IsOddDistanceSet (Set.range q) := by
    rw [Set.isOddDistanceSet_range_iff hq_inj]
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [dist_comm]
      exact hq_odd_lt hlt
    · exact (hab rfl).elim
    · exact hq_odd_lt hgt
  let e' : Fin m ≃ Set.range q := Equiv.ofInjective q hq_inj
  refine ⟨Set.range q, e'.symm.trans e, hP'_odd, ?_, ?_⟩
  · intro x j hj
    have hx : q (e'.symm x) = x.val := congrArg Subtype.val (e'.apply_symm_apply x)
    rw [← hx]
    change p (e'.symm x) j + (if j = i₀ then 2 * ((e'.symm x).val : ℝ) else 0) = p (e'.symm x) j
    simp only [hj, ↓reduceIte, add_zero]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    exact hq_abs_sep fun h ↦ hne (congrArg q h)

/-- Prefix induction spacing the first `k` coordinates of a Manhattan odd-distance set. -/
private lemma exists_isOddDistanceSet_two_le_abs_sub_lt {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    ∀ k : ℕ, k ≤ n →
      ∃ (P' : Set (PiLp 1 fun _ : Fin n ↦ ℝ)) (_ : P' ≃ P),
        Set.IsOddDistanceSet P' ∧
        ∀ ⦃p : PiLp 1 fun _ : Fin n ↦ ℝ⦄, p ∈ P' →
        ∀ ⦃q : PiLp 1 fun _ : Fin n ↦ ℝ⦄, q ∈ P' →
        p ≠ q → ∀ i : Fin n, i.val < k → 2 ≤ |p i - q i|
  | 0, _ =>
    ⟨P, Equiv.refl P, hP, fun _ _ _ _ _ i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
  | k + 1, hk => by
    obtain ⟨Pk, φk, hPk_odd, hPk_sep⟩ :=
      exists_isOddDistanceSet_two_le_abs_sub_lt hP k (Nat.le_of_succ_le hk)
    let i₀ : Fin n := ⟨k, hk⟩
    obtain ⟨P', ψ, hP'_odd, hother, hsep_i₀⟩ :=
      exists_isOddDistanceSet_two_le_abs_sub_at hPk_odd i₀
    refine ⟨P', ψ.trans φk, hP'_odd, ?_⟩
    intro p hp q hq hpq i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hij : i ≠ i₀ := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
      let x : P' := ⟨p, hp⟩
      let y : P' := ⟨q, hq⟩
      have hxy : x ≠ y := fun h ↦ hpq (congrArg Subtype.val h)
      have hψ_ne : (ψ x).val ≠ (ψ y).val := fun h ↦ hxy (ψ.injective (Subtype.ext h))
      rw [show p i = x.val i from rfl, show q i = y.val i from rfl, hother x i hij, hother y i hij]
      exact hPk_sep (ψ x).property (ψ y).property hψ_ne i hlt
    · have hi_eq : i = i₀ := Fin.ext heq
      rw [hi_eq]
      exact hsep_i₀ hp hq hpq

/-- Every Manhattan odd-distance set `P ⊆ ℝⁿ` admits a Manhattan odd-distance set `P' ⊆ ℝⁿ` of the
same cardinality in which `2 ≤ |p i - q i|` holds for all distinct points `p, q ∈ P'` and every
coordinate `i : Fin n`. -/
theorem exists_isOddDistanceSet_ncard_eq_and_two_le_abs_sub {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    ∃ P' : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      Set.IsOddDistanceSet P' ∧ Nonempty (P' ≃ P) ∧ P'.ncard = P.ncard ∧ P'.encard = P.encard ∧
      ∀ ⦃p : PiLp 1 fun _ : Fin n ↦ ℝ⦄, p ∈ P' →
      ∀ ⦃q : PiLp 1 fun _ : Fin n ↦ ℝ⦄, q ∈ P' →
      p ≠ q → ∀ i : Fin n, 2 ≤ |p i - q i| := by
  obtain ⟨P', φ, hP'_odd, hsep⟩ := exists_isOddDistanceSet_two_le_abs_sub_lt hP n le_rfl
  have henc : P'.encard = P.encard := ENat.card_congr φ
  have hnc : P'.ncard = P.ncard := by rw [Set.ncard_def, Set.ncard_def, henc]
  exact ⟨P', hP'_odd, ⟨φ⟩, hnc, henc, fun p hp q hq hpq i ↦ hsep hp hq hpq i i.isLt⟩

/-! ### Section 2: Rational Coordinate Reduction -/

/-- Any finite system of linear equations with rational coefficients and rational right-hand sides
that admits a real solution admits an arbitrarily close rational solution on the active variable
set `s`. -/
private lemma exists_rat_sol_approx_of_real_sol {κ : Type*} :
    ∀ (m : ℕ) (s : Finset κ) (A : Fin m → κ → ℚ) (b : Fin m → ℚ) (x : κ → ℝ),
      (∀ r : Fin m, ∑ j ∈ s, (A r j : ℝ) * x j = (b r : ℝ)) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ y : κ → ℚ,
          (∀ r : Fin m, ∑ j ∈ s, A r j * y j = b r) ∧
          ∀ j ∈ s, |(y j : ℝ) - x j| < ε := by
  classical
  intro m
  induction m with
  | zero =>
    intro s _ _ x _ ε hε
    have hrat : ∀ j : κ, ∃ q : ℚ, |(q : ℝ) - x j| < ε := fun j ↦ by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x j - ε < x j + ε by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose y hy using hrat
    exact ⟨y, fun r ↦ Fin.elim0 r, fun j _ ↦ hy j⟩
  | succ m ih =>
    intro s A b x hx ε hε
    by_cases h0 : ∀ j ∈ s, A 0 j = 0
    · have hb0R : (b 0 : ℝ) = 0 := by
        rw [← hx 0]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [h0 j hj]
      have hb0 : b 0 = 0 := Rat.cast_eq_zero.mp hb0R
      obtain ⟨y, hy_sol, hy_close⟩ :=
        ih s (fun i ↦ A i.succ) (fun i ↦ b i.succ) x (fun i ↦ hx i.succ) hε
      refine ⟨y, fun r ↦ Fin.cases ?_ (fun i ↦ hy_sol i) r, hy_close⟩
      rw [hb0]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [h0 j hj]
    · push Not at h0
      obtain ⟨p, hp_mem, hp_ne⟩ := h0
      let c : ℚ := A 0 p
      have hc : c ≠ 0 := hp_ne
      have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
      let s' : Finset κ := s.erase p
      let A' : Fin m → κ → ℚ := fun i j ↦ A i.succ j - A i.succ p * (A 0 j / c)
      let b' : Fin m → ℚ := fun i ↦ b i.succ - A i.succ p * (b 0 / c)
      have hx0_split : (c : ℝ) * x p + ∑ j ∈ s', (A 0 j : ℝ) * x j = (b 0 : ℝ) := by
        rw [← hx 0, ← Finset.add_sum_erase s _ hp_mem]
      have hxp : x p = (b 0 : ℝ) / (c : ℝ) - ∑ j ∈ s', ((A 0 j : ℝ) / (c : ℝ)) * x j := by
        have hsub : (c : ℝ) * x p = (b 0 : ℝ) - ∑ j ∈ s', (A 0 j : ℝ) * x j :=
          eq_sub_of_add_eq hx0_split
        calc
          x p = ((c : ℝ) * x p) / (c : ℝ) := (mul_div_cancel_left₀ (x p) hcR).symm
          _ = ((b 0 : ℝ) - ∑ j ∈ s', (A 0 j : ℝ) * x j) / (c : ℝ) := by rw [hsub]
          _ = (b 0 : ℝ) / (c : ℝ) - (∑ j ∈ s', (A 0 j : ℝ) * x j) / (c : ℝ) := sub_div _ _ _
          _ = (b 0 : ℝ) / (c : ℝ) - ∑ j ∈ s', ((A 0 j : ℝ) / (c : ℝ)) * x j := by
            rw [Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      have hx' : ∀ i : Fin m, ∑ j ∈ s', (A' i j : ℝ) * x j = (b' i : ℝ) := by
        intro i
        have hxi : (A i.succ p : ℝ) * x p + ∑ j ∈ s', (A i.succ j : ℝ) * x j = (b i.succ : ℝ) := by
          rw [← hx i.succ, ← Finset.add_sum_erase s _ hp_mem]
        have hident : ∑ j ∈ s', (A' i j : ℝ) * x j =
            ∑ j ∈ s', (A i.succ j : ℝ) * x j -
              (A i.succ p : ℝ) * ∑ j ∈ s', ((A 0 j : ℝ) / (c : ℝ)) * x j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [A', Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
          ring
        have hmul_xp : (A i.succ p : ℝ) * x p =
            (A i.succ p : ℝ) * ((b 0 : ℝ) / (c : ℝ)) -
              (A i.succ p : ℝ) * ∑ j ∈ s', ((A 0 j : ℝ) / (c : ℝ)) * x j := by
          rw [hxp, mul_sub]
        rw [hident]
        simp only [b', Rat.cast_sub, Rat.cast_mul, Rat.cast_div]
        linarith
      let M : ℝ := 1 + ∑ j ∈ s', |((A 0 j / c : ℚ) : ℝ)|
      have hsum_nonneg : 0 ≤ ∑ j ∈ s', |((A 0 j / c : ℚ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hM_pos : 0 < M := by linarith
      let δ : ℝ := min (ε / 2) (ε / (2 * M))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hε (by positivity))
      obtain ⟨y₀, hy₀_sol, hy₀_close⟩ := ih s' A' b' x hx' hδ_pos
      let yp : ℚ := b 0 / c - ∑ j ∈ s', (A 0 j / c) * y₀ j
      let y : κ → ℚ := Function.update y₀ p yp
      have hy_split : ∀ f : κ → ℚ,
          ∑ j ∈ s, f j * y j = f p * yp + ∑ j ∈ s', f j * y₀ j := by
        intro f
        rw [← Finset.add_sum_erase s _ hp_mem]
        congr 1
        · simp [y]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [y, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      refine ⟨y, ?_, ?_⟩
      · intro r
        refine Fin.cases ?_ (fun i ↦ ?_) r
        · rw [hy_split (A 0)]
          have h0_eq : c * yp + ∑ j ∈ s', A 0 j * y₀ j = b 0 := by
            simp only [yp, mul_sub, Finset.mul_sum]
            have hc_sum : ∑ j ∈ s', c * (A 0 j / c * y₀ j) = ∑ j ∈ s', A 0 j * y₀ j :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← mul_assoc, mul_div_cancel₀ _ hc]
            rw [mul_div_cancel₀ _ hc, hc_sum, sub_add_cancel]
          exact h0_eq
        · rw [hy_split (A i.succ)]
          have hi_ident : ∑ j ∈ s', A' i j * y₀ j =
              ∑ j ∈ s', A i.succ j * y₀ j - A i.succ p * ∑ j ∈ s', (A 0 j / c) * y₀ j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [A']
            ring
          have hsol_i := hy₀_sol i
          rw [hi_ident] at hsol_i
          simp only [yp, b'] at hsol_i ⊢
          linarith
      · intro j hj
        by_cases hjp : j = p
        · subst hjp
          have hyp_val : y j = yp := Function.update_self j yp y₀
          rw [hyp_val]
          have hdiff : (yp : ℝ) - x j =
              -(∑ u ∈ s', ((A 0 u / c : ℚ) : ℝ) * ((y₀ u : ℝ) - x u)) := by
            rw [hxp]
            simp only [yp, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_div]
            rw [← sub_sub_sub_comm, sub_self, zero_sub, neg_inj, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            ring
          rw [hdiff, abs_neg]
          calc
            |∑ u ∈ s', ((A 0 u / c : ℚ) : ℝ) * ((y₀ u : ℝ) - x u)|
              ≤ ∑ u ∈ s', |((A 0 u / c : ℚ) : ℝ) * ((y₀ u : ℝ) - x u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ u ∈ s', |((A 0 u / c : ℚ) : ℝ)| * |(y₀ u : ℝ) - x u| :=
                Finset.sum_congr rfl fun u _ ↦ abs_mul _ _
            _ ≤ ∑ u ∈ s', |((A 0 u / c : ℚ) : ℝ)| * δ :=
                Finset.sum_le_sum fun u hu ↦
                  mul_le_mul_of_nonneg_left (hy₀_close u hu).le (abs_nonneg _)
            _ = (∑ u ∈ s', |((A 0 u / c : ℚ) : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
            _ < M * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
            _ ≤ M * (ε / (2 * M)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
            _ = ε / 2 := by
                have hM_ne : M ≠ 0 := hM_pos.ne'
                field_simp
            _ < ε := half_lt_self hε
        · have hj_s' : j ∈ s' := Finset.mem_erase.mpr ⟨hjp, hj⟩
          simp only [y, Function.update_of_ne hjp]
          exact (hy₀_close j hj_s').trans_le ((min_le_left _ _).trans (half_lt_self hε).le)

/-- Bilinear evaluation identity expressing `∑ i, s i * (z (a, i) - z (b, i))` as a single sum over
`Fin m × Fin n`. -/
private lemma sum_prod_ite_sub_mul {R : Type*} [CommRing R] {m n : ℕ} (a b : Fin m)
    (s : Fin n → R) (z : Fin m × Fin n → R) :
    (∑ u : Fin m × Fin n,
        ((if u.1 = a then s u.2 else 0) - (if u.1 = b then s u.2 else 0)) * z u) =
      ∑ i : Fin n, s i * (z (a, i) - z (b, i)) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Every Manhattan odd-distance set `P ⊆ ℝⁿ` admits a Manhattan odd-distance set `Q ⊆ ℚⁿ` inside
`PiLp.ratGrid n` of the same cardinality. -/
theorem exists_ratGrid_isOddDistanceSet_ncard_eq {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    ∃ Q : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      Q ⊆ PiLp.ratGrid n ∧ Set.IsOddDistanceSet Q ∧ Nonempty (Q ≃ P) ∧
      Q.ncard = P.ncard ∧ Q.encard = P.encard := by
  classical
  obtain ⟨P', hP', ⟨eP⟩, _, _, hsep⟩ :=
    exists_isOddDistanceSet_ncard_eq_and_two_le_abs_sub hP
  have hfin : P'.Finite := hP'.finite
  let m := hfin.toFinset.card
  let e₀ : Fin m ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  let e : Fin m ≃ P' := e₀.trans (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset)
  let p : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun a ↦ (e a).val
  have hp_mem : ∀ a : Fin m, p a ∈ P' := fun a ↦ (e a).property
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  let sgn : Fin m → Fin m → Fin n → ℚ := fun a b i ↦ if p b i ≤ p a i then 1 else -1
  have hP'_def := Set.isOddDistanceSet_def.mp hP'
  let dInt : Fin m → Fin m → ℤ := fun a b ↦
    if hab : a = b then 0 else (hP'_def (hp_mem a) (hp_mem b) (hp_inj.ne hab)).choose
  have hdInt_odd : ∀ {a b : Fin m}, a ≠ b → Odd (dInt a b) := by
    intro a b hab
    simp only [dInt, hab, ↓reduceDIte]
    exact (hP'_def (hp_mem a) (hp_mem b) (hp_inj.ne hab)).choose_spec.1
  have hdInt_eq : ∀ a b : Fin m, dist (p a) (p b) = (dInt a b : ℝ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [dInt]
    · simp only [dInt, hab, ↓reduceDIte]
      exact (hP'_def (hp_mem a) (hp_mem b) (hp_inj.ne hab)).choose_spec.2
  let pair : Fin (m * m) → Fin m × Fin m := finProdFinEquiv.symm
  let A_eq : Fin (m * m) → Fin m × Fin n → ℚ := fun r u ↦
    (if u.1 = (pair r).1 then sgn (pair r).1 (pair r).2 u.2 else 0) -
      (if u.1 = (pair r).2 then sgn (pair r).1 (pair r).2 u.2 else 0)
  let b_eq : Fin (m * m) → ℚ := fun r ↦ (dInt (pair r).1 (pair r).2 : ℚ)
  let x : Fin m × Fin n → ℝ := fun u ↦ p u.1 u.2
  have hx : ∀ r : Fin (m * m),
      ∑ u ∈ (Finset.univ : Finset (Fin m × Fin n)), (A_eq r u : ℝ) * x u = (b_eq r : ℝ) := by
    intro r
    let a := (pair r).1
    let b := (pair r).2
    have hcast : (∑ u : Fin m × Fin n, (A_eq r u : ℝ) * x u) =
        ∑ u : Fin m × Fin n,
          ((if u.1 = a then (sgn a b u.2 : ℝ) else 0) -
            (if u.1 = b then (sgn a b u.2 : ℝ) else 0)) * x u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [A_eq, a, b, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]
    rw [hcast, sum_prod_ite_sub_mul a b (fun i ↦ (sgn a b i : ℝ)) x]
    have hsgn_abs : ∀ i : Fin n, (sgn a b i : ℝ) * (p a i - p b i) = |p a i - p b i| := by
      intro i
      by_cases hle : p b i ≤ p a i
      · simp only [sgn, hle, ↓reduceIte, Rat.cast_one, one_mul]
        exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
      · push Not at hle
        have hnle : ¬ p b i ≤ p a i := hle.not_ge
        simp only [sgn, hnle, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_one_mul]
        exact (abs_of_neg (sub_neg.mpr hle)).symm
    have hsum_eq : (∑ i : Fin n, (sgn a b i : ℝ) * (x (a, i) - x (b, i))) = dist (p a) (p b) := by
      rw [manhattan_dist_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hsgn_abs i
    rw [hsum_eq, hdInt_eq a b]
    simp [b_eq, a, b]
  obtain ⟨y, hy_sol, hy_close⟩ :=
    exists_rat_sol_approx_of_real_sol (m * m) Finset.univ A_eq b_eq x hx zero_lt_one
  let q : Fin m → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun a ↦ WithLp.toLp 1 fun i ↦ (y (a, i) : ℝ)
  have hq_sign : ∀ {a b : Fin m}, a ≠ b → ∀ i : Fin n,
      |q a i - q b i| = (sgn a b i : ℝ) * ((y (a, i) : ℝ) - (y (b, i) : ℝ)) := by
    intro a b hab i
    have h2 : 2 ≤ |p a i - p b i| := hsep (hp_mem a) (hp_mem b) (hp_inj.ne hab) i
    have hya := abs_lt.mp (hy_close (a, i) (Finset.mem_univ _))
    have hyb := abs_lt.mp (hy_close (b, i) (Finset.mem_univ _))
    change |(y (a, i) : ℝ) - (y (b, i) : ℝ)| = _
    by_cases hle : p b i ≤ p a i
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      have hpos : 0 ≤ (y (a, i) : ℝ) - (y (b, i) : ℝ) := by
        change -1 < (y (a, i) : ℝ) - p a i ∧ (y (a, i) : ℝ) - p a i < 1 at hya
        change -1 < (y (b, i) : ℝ) - p b i ∧ (y (b, i) : ℝ) - p b i < 1 at hyb
        linarith
      simp only [sgn, hle, ↓reduceIte, Rat.cast_one, one_mul]
      exact abs_of_nonneg hpos
    · push Not at hle
      rw [abs_of_neg (sub_neg.mpr hle)] at h2
      have hneg : (y (a, i) : ℝ) - (y (b, i) : ℝ) < 0 := by
        change -1 < (y (a, i) : ℝ) - p a i ∧ (y (a, i) : ℝ) - p a i < 1 at hya
        change -1 < (y (b, i) : ℝ) - p b i ∧ (y (b, i) : ℝ) - p b i < 1 at hyb
        linarith
      have hnle : ¬ p b i ≤ p a i := hle.not_ge
      simp only [sgn, hnle, ↓reduceIte, Rat.cast_neg, Rat.cast_one, neg_one_mul]
      exact abs_of_neg hneg
  have hq_inj : Function.Injective q := by
    intro a b heq
    by_contra hab
    have hp_ne : p a ≠ p b := hp_inj.ne hab
    have hex_i : ∃ i : Fin n, p a i ≠ p b i := by
      by_contra hall
      push Not at hall
      exact hp_ne (PiLp.ext hall)
    obtain ⟨i, _⟩ := hex_i
    have h2 : 2 ≤ |p a i - p b i| := hsep (hp_mem a) (hp_mem b) hp_ne i
    have hya := abs_lt.mp (hy_close (a, i) (Finset.mem_univ _))
    have hyb := abs_lt.mp (hy_close (b, i) (Finset.mem_univ _))
    have hy_eq : (y (a, i) : ℝ) = (y (b, i) : ℝ) := congrArg (fun v : PiLp 1 _ ↦ v i) heq
    change -1 < (y (a, i) : ℝ) - p a i ∧ (y (a, i) : ℝ) - p a i < 1 at hya
    change -1 < (y (b, i) : ℝ) - p b i ∧ (y (b, i) : ℝ) - p b i < 1 at hyb
    rcases le_or_gt 0 (p a i - p b i) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at h2
      linarith
    · rw [abs_of_neg hneg] at h2
      linarith
  have hQ_rat : Set.range q ⊆ PiLp.ratGrid n := by
    rintro _ ⟨a, rfl⟩
    rw [PiLp.mem_ratGrid]
    intro i
    exact ⟨y (a, i), rfl⟩
  have hQ_odd : Set.IsOddDistanceSet (Set.range q) := by
    rw [Set.isOddDistanceSet_range_iff hq_inj]
    intro a b hab
    refine ⟨dInt a b, hdInt_odd hab, ?_⟩
    let r : Fin (m * m) := finProdFinEquiv (a, b)
    have hpair : pair r = (a, b) := finProdFinEquiv.symm_apply_apply (a, b)
    have hsol_r : (∑ i : Fin n, sgn a b i * (y (a, i) - y (b, i))) = (dInt a b : ℚ) := by
      have hr := hy_sol r
      simp only [A_eq, b_eq, hpair] at hr
      rwa [sum_prod_ite_sub_mul a b (sgn a b) y] at hr
    rw [manhattan_dist_eq_sum]
    calc
      (∑ i : Fin n, |q a i - q b i|)
        = ∑ i : Fin n, (sgn a b i : ℝ) * ((y (a, i) : ℝ) - (y (b, i) : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ hq_sign hab i
      _ = ((∑ i : Fin n, sgn a b i * (y (a, i) - y (b, i)) : ℚ) : ℝ) := by push_cast; rfl
      _ = ((dInt a b : ℚ) : ℝ) := congrArg (Rat.cast : ℚ → ℝ) hsol_r
      _ = (dInt a b : ℝ) := Rat.cast_intCast _
  let eQ : Fin m ≃ Set.range q := Equiv.ofInjective q hq_inj
  let φ : Set.range q ≃ P := eQ.symm.trans (e.trans eP)
  have henc : (Set.range q).encard = P.encard := ENat.card_congr φ
  have hnc : (Set.range q).ncard = P.ncard := by rw [Set.ncard_def, Set.ncard_def, henc]
  exact ⟨Set.range q, hQ_rat, hQ_odd, ⟨φ⟩, hnc, henc⟩

/-! ### Section 3: Dyadic Rational Coordinate Reduction -/

/-- Every positive natural number factors as a power of `2` times an odd natural number. -/
private lemma exists_eq_two_pow_mul_odd :
    ∀ d : ℕ, 0 < d → ∃ k u : ℕ, Odd u ∧ d = 2 ^ k * u := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | hodd
    · have hm_pos : 0 < m := by omega
      have hm_lt : m < m + m := by omega
      obtain ⟨k, u, hu, rfl⟩ := ih m hm_lt hm_pos
      exact ⟨k + 1, u, hu, by ring⟩
    · exact ⟨0, d, hodd, by simp⟩

/-- A finite product of odd natural numbers is odd. -/
private lemma odd_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact odd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Scaling a rational `q` with `q.den = 2 ^ k * u` by an integer multiple `C` of `u` produces a
dyadic rational. -/
private lemma mul_mem_dyadicSet_of_den_eq_two_pow_mul {q : ℚ} {k u : ℕ}
    (hden : q.den = 2 ^ k * u) {C : ℤ} (hdvd : (u : ℤ) ∣ C) :
    (C : ℚ) * q ∈ Rat.dyadicSet := by
  have hu0 : u ≠ 0 := by
    intro h
    have h0 : q.den = 0 := by simp [hden, h]
    exact q.den_nz h0
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  obtain ⟨t, rfl⟩ := hdvd
  rw [Rat.mem_dyadicSet_iff_exists_int_div_two_pow]
  refine ⟨t * q.num, k, ?_⟩
  calc
    (((u : ℤ) * t : ℤ) : ℚ) * q
      = ((u : ℚ) * (t : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
          push_cast
          exact congrArg (((u : ℚ) * (t : ℚ)) * ·) q.num_div_den.symm
    _ = ((u : ℚ) * (t : ℚ)) * ((q.num : ℚ) / (2 ^ k * (u : ℚ))) := by
          rw [hden]
          push_cast
          rfl
    _ = ((t : ℚ) * (q.num : ℚ) * (u : ℚ)) / (2 ^ k * (u : ℚ)) := by ring
    _ = ((t * q.num : ℤ) : ℚ) / 2 ^ k := by
          rw [mul_div_mul_right _ _ huQ]
          push_cast
          rfl

/-- Every Manhattan odd-distance set `P ⊆ ℝⁿ` admits a Manhattan odd-distance set `Q ⊆ 𝒯ⁿ` inside
`PiLp.dyadicGrid n` of the same cardinality. -/
theorem exists_dyadicGrid_isOddDistanceSet_ncard_eq {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    ∃ Q : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      Q ⊆ PiLp.dyadicGrid n ∧ Set.IsOddDistanceSet Q ∧ Nonempty (Q ≃ P) ∧
      Q.ncard = P.ncard ∧ Q.encard = P.encard := by
  classical
  obtain ⟨Q₀, hQ₀_rat, hQ₀_odd, ⟨e₀⟩, hncard₀, hencard₀⟩ :=
    exists_ratGrid_isOddDistanceSet_ncard_eq hP
  have hfin : Q₀.Finite := hQ₀_odd.finite
  have hrat_mem : ∀ (x : hfin.toFinset) (i : Fin n), ∃ q : ℚ, x.val i = (q : ℝ) := fun x i ↦
    PiLp.mem_ratGrid.mp (hQ₀_rat (hfin.mem_toFinset.mp x.property)) i
  choose coord hcoord using hrat_mem
  have hfac : ∀ u : hfin.toFinset × Fin n,
      ∃ k oddPart : ℕ, Odd oddPart ∧ (coord u.1 u.2).den = 2 ^ k * oddPart := fun u ↦
    exists_eq_two_pow_mul_odd _ (coord u.1 u.2).den_pos
  choose exp oddPart hoddPart hden using hfac
  let CNat : ℕ := ∏ u : hfin.toFinset × Fin n, oddPart u
  have hCNat_odd : Odd CNat := odd_prod_finset Finset.univ oddPart fun u _ ↦ hoddPart u
  let C : ℤ := (CNat : ℤ)
  have hC_odd : Odd C := by
    rcases hCNat_odd with ⟨r, hr⟩
    refine ⟨(r : ℤ), ?_⟩
    dsimp only [C]
    rw [hr]
    push_cast
    ring
  have hC_ne : (C : ℝ) ≠ 0 := by
    intro h
    have h0 : C = 0 := Int.cast_eq_zero.mp h
    rcases hC_odd with ⟨r, hr⟩
    omega
  let Q : Set (PiLp 1 fun _ : Fin n ↦ ℝ) := ((C : ℝ) • ·) '' Q₀
  have hQ_dyad : Q ⊆ PiLp.dyadicGrid n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [PiLp.mem_dyadicGrid]
    intro i
    let x' : hfin.toFinset := ⟨x, hfin.mem_toFinset.mpr hx⟩
    have hdvd_nat : oddPart (x', i) ∣ CNat :=
      Finset.dvd_prod_of_mem oddPart (Finset.mem_univ (x', i))
    have hdvd_int : (oddPart (x', i) : ℤ) ∣ C := Int.natCast_dvd_natCast.mpr hdvd_nat
    refine ⟨(C : ℚ) * coord x' i,
      mul_mem_dyadicSet_of_den_eq_two_pow_mul (hden (x', i)) hdvd_int, ?_⟩
    have hxi : x i = (coord x' i : ℝ) := hcoord x' i
    simp [hxi]
  have heqQ : Q ≃ P :=
    (Equiv.Set.image ((C : ℝ) • ·) Q₀ (MulAction.injective₀ hC_ne)).symm.trans e₀
  refine ⟨Q, hQ_dyad, hQ₀_odd.image_odd_smul hC_odd, ⟨heqQ⟩, ?_, ?_⟩
  · rw [Set.ncard_image_odd_smul Q₀ hC_odd, hncard₀]
  · rw [Set.encard_image_odd_smul Q₀ hC_odd, hencard₀]

/-- For every dimension `n`, there exists a Manhattan odd-distance set `Q ⊆ 𝒯ⁿ` inside
`PiLp.dyadicGrid n` attaining the maximum Manhattan odd-distance cardinality
`PiLp.manhattanOddDistanceNumber n`. -/
theorem exists_dyadicGrid_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber (n : ℕ) :
    ∃ Q : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      Q ⊆ PiLp.dyadicGrid n ∧ Set.IsOddDistanceSet Q ∧
      Q.ncard = PiLp.manhattanOddDistanceNumber n := by
  obtain ⟨P, hP, hcard⟩ := exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber n
  obtain ⟨Q, hQ_dyad, hQ_odd, _, hQ_ncard, _⟩ := exists_dyadicGrid_isOddDistanceSet_ncard_eq hP
  exact ⟨Q, hQ_dyad, hQ_odd, hQ_ncard.trans hcard⟩

/-! ### Section 4: Non-Vacuity Witness for Denominator Clearing -/

/-- Explicit two-point rational Manhattan odd-distance set `{(0, 0), (1/3, 2/3)}` in `ℝ²` whose
coordinates are not dyadic rationals prior to odd-integer dilation by `3`. -/
noncomputable def planarNonDyadicRatPair : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ) :=
  {0, WithLp.toLp 1 ![1 / 3, 2 / 3]}

/-- Definitional equality for `PiLp.planarNonDyadicRatPair`. -/
theorem planarNonDyadicRatPair_def :
    planarNonDyadicRatPair = {0, WithLp.toLp 1 ![1 / 3, 2 / 3]} := by
  rw [planarNonDyadicRatPair]

/-- Membership characterization for `PiLp.planarNonDyadicRatPair`. -/
@[simp, grind =]
theorem mem_planarNonDyadicRatPair {x : PiLp 1 fun _ : Fin 2 ↦ ℝ} :
    x ∈ planarNonDyadicRatPair ↔ x = 0 ∨ x = WithLp.toLp 1 ![1 / 3, 2 / 3] := by
  rw [planarNonDyadicRatPair_def]
  simp

/-- The benchmark pair `PiLp.planarNonDyadicRatPair` lies in `PiLp.ratGrid 2` outside
`PiLp.dyadicGrid 2`, forms a two-point Manhattan odd-distance set, and maps under dilation by the
odd integer `3` into a Manhattan odd-distance subset of `PiLp.dyadicGrid 2`. -/
theorem planarNonDyadicRatPair_spec :
    planarNonDyadicRatPair ⊆ PiLp.ratGrid 2 ∧
      ¬ planarNonDyadicRatPair ⊆ PiLp.dyadicGrid 2 ∧
      Set.IsOddDistanceSet planarNonDyadicRatPair ∧
      planarNonDyadicRatPair.ncard = 2 ∧
      (((3 : ℝ) • ·) '' planarNonDyadicRatPair) ⊆ PiLp.dyadicGrid 2 ∧
      Set.IsOddDistanceSet (((3 : ℝ) • ·) '' planarNonDyadicRatPair) := by
  let v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1 / 3, 2 / 3]
  have hv0 : v 0 = 1 / 3 := rfl
  have hv1 : v 1 = 2 / 3 := rfl
  have h0v_ne : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) ≠ v := by
    intro h
    have h0 : (0 : ℝ) = 1 / 3 := by
      simpa [hv0] using congrArg (fun x : PiLp 1 _ ↦ x 0) h
    norm_num at h0
  have hrat : planarNonDyadicRatPair ⊆ PiLp.ratGrid 2 := by
    rw [planarNonDyadicRatPair_def]
    rintro x (rfl | rfl)
    · exact zero_mem_ratGrid 2
    · rw [PiLp.mem_ratGrid, Fin.forall_fin_two]
      exact ⟨⟨1 / 3, by norm_num [hv0]⟩, ⟨2 / 3, by norm_num [hv1]⟩⟩
  have hnot_dyad : ¬ planarNonDyadicRatPair ⊆ PiLp.dyadicGrid 2 := by
    intro hsub
    have hv_mem : v ∈ planarNonDyadicRatPair := by
      rw [planarNonDyadicRatPair_def]
      exact Set.mem_insert_of_mem _ rfl
    obtain ⟨q, hq_dyad, hq_eq⟩ := PiLp.mem_dyadicGrid.mp (hsub hv_mem) 0
    have hq_val : q = 1 / 3 := by
      apply Rat.cast_injective (α := ℝ)
      rw [← hq_eq, hv0]
      norm_num
    rw [hq_val, Rat.mem_dyadicSet] at hq_dyad
    obtain ⟨k, hk⟩ := hq_dyad
    have hden3 : (1 / 3 : ℚ).den = 3 := by norm_num
    rw [hden3] at hk
    rcases k with _ | k
    · omega
    · have heven : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
      rw [← hk] at heven
      omega
  have hodd : Set.IsOddDistanceSet planarNonDyadicRatPair := by
    rw [planarNonDyadicRatPair_def, Set.isOddDistanceSet_pair_iff]
    right
    refine ⟨1, odd_one, ?_⟩
    rw [manhattan_dist_eq_sum, Fin.sum_univ_two]
    simp only [PiLp.zero_apply]
    change |0 - (1 / 3 : ℝ)| + |0 - (2 / 3 : ℝ)| = (1 : ℤ)
    norm_num
  have hncard : planarNonDyadicRatPair.ncard = 2 := by
    rw [planarNonDyadicRatPair_def]
    exact Set.ncard_pair h0v_ne
  have hsmul_dyad : (((3 : ℝ) • ·) '' planarNonDyadicRatPair) ⊆ PiLp.dyadicGrid 2 := by
    rw [planarNonDyadicRatPair_def]
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · simpa using zero_mem_dyadicGrid 2
    · rw [PiLp.mem_dyadicGrid, Fin.forall_fin_two]
      refine ⟨⟨1, Rat.one_mem_dyadicSet, ?_⟩, ⟨2, Rat.natCast_mem_dyadicSet 2, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change (3 : ℝ) * (1 / 3 : ℝ) = (1 : ℚ)
        norm_num
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change (3 : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℚ)
        norm_num
  have hsmul_odd : Set.IsOddDistanceSet (((3 : ℝ) • ·) '' planarNonDyadicRatPair) := by
    simpa using hodd.image_odd_smul (m := 3) (by decide)
  exact ⟨hrat, hnot_dyad, hodd, hncard, hsmul_dyad, hsmul_odd⟩

end PiLp

end Papers.arxiv_2410_18281

end
