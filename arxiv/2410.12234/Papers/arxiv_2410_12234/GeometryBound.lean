module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12234.AnatomicReduction

import PaperLib.NumberTheory.GeometryOfNumbers.TernaryLinear
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry-of-Numbers Bound for Monomial Equations

This module formalizes Section 4 (`\section{Geometry of numbers}`, Proposition 4.1) of Bernert,
Browning, Lichtman, and Teräväinen (`arXiv:2410.12234`).

By partitioning $\{1, \dots, d\}$ via three subsets $I, I', I'' \subseteq \mathrm{Fin}\;d$,
fixing the complementary coordinates $(a_i)_{i \notin I}$, $(b_i)_{i \notin I'}$,
$(c_i)_{i \notin I''}$, and grouping $x = \prod_{i \in I} a_i^i$, $y = \prod_{i \in I'} b_i^i$,
$z = \prod_{i \in I''} c_i^i$, each solution counted by
$B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ yields a primitive positive solution to
$a' x + b' y = c' z$ in rectangular boxes bounded by Heath-Brown's ternary linear bound
(`Nat.card_ternaryPrimitivePosFinset_le`). Reconstructing $(a_i)_{i \in I}$, $(b_i)_{i \in I'}$,
$(c_i)_{i \in I''}$ from $(x, y, z)$ loses at most a sub-polynomial divisor factor
(`Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`).

## Main declarations

- `Papers.arxiv_2410_12234.monomialCount_geometry_bound`:
  Proposition 4.1.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

private lemma card_subset_monomial_fiber_le {d : ℕ} (S : Finset (Fin d)) (V : Fin d → ℕ)
    {M : ℕ} (hM : 1 ≤ M) :
    ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
      (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)).card ≤
      (M.divisors.card) ^ S.card := by
  classical
  have hsub : ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
      (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)) ⊆
      Fintype.piFinset (fun _ : {i : Fin d // i ∈ S} ↦ M.divisors) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Fintype.mem_piFinset]
    intro i
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hdvd1 : u i ∣ (u i) ^ (i.1.1 + 1) := dvd_pow_self (u i) (by omega)
    have hdvd2 : (u i) ^ (i.1.1 + 1) ∣ ∏ j : {j : Fin d // j ∈ S}, (u j) ^ (j.1.1 + 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hdvd1.trans (hu.2 ▸ hdvd2)
  calc ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
        (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)).card
      ≤ (Fintype.piFinset (fun _ : {i : Fin d // i ∈ S} ↦ M.divisors)).card :=
        Finset.card_le_card hsub
    _ = M.divisors.card ^ S.card := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **Proposition 4.1**: For any $\varepsilon_0 > 0$, with
$d = \mathrm{anatomicDegree}(\varepsilon_0 / 4)$, there exists $C_{\mathrm{geom}} > 0$ depending
only on $\varepsilon_0$ such that for all $\lambda \ge 0$, $X \ge 1$, admissible parameters
`IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C`, and subsets
$I, I', I'' \subseteq \mathrm{Fin}\;d$,
$$B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C}) \le C_{\mathrm{geom}}
  \left(\frac{X^{\lambda + 4\varepsilon_0}}{\prod_{i \in I} A_i \prod_{i \in I'} B_i
  \prod_{i \in I''} C_i}
  + X^{\lambda - 1 + 6\varepsilon_0} \prod_{i \in I} A_i^i \prod_{i \in I'} B_i^i
  \prod_{i \in I''} C_i^i\right)$$
(where index `i : Fin d` represents $i.1 + 1 \in \{1, \dots, d\}$, so the exponent $(i.1 + 1) - 1$
is `i.1`). -/
theorem monomialCount_geometry_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let d := anatomicDegree (ε₀ / 4)
    ∃ C_geom > (0 : ℝ), ∀ (lam X : ℝ) (a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ)
      (I I' I'' : Finset (Fin d)),
      0 ≤ lam → 1 ≤ X →
      IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C →
      (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
        C_geom * (X ^ (lam + 4 * ε₀) /
            ((∏ i ∈ I, (A i : ℝ)) * (∏ i ∈ I', (B i : ℝ)) * (∏ i ∈ I'', (C i : ℝ))) +
          X ^ (lam - 1 + 6 * ε₀) *
            ((∏ i ∈ I, (A i : ℝ) ^ i.1) * (∏ i ∈ I', (B i : ℝ) ^ i.1) *
              (∏ i ∈ I'', (C i : ℝ) ^ i.1))) := by
  classical
  set d := anatomicDegree (ε₀ / 4)
  have hd6 : 6 ≤ d := six_le_anatomicDegree (ε₀ / 4)
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < d := by positivity
  -- Divisor exponent `δ = ε₀ / (6 * d) > 0` so `(M.divisors.card) ^ d ≤ C_div^d * M ^ (ε₀ / 6)`.
  let δ : ℝ := ε₀ / (6 * d)
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let C_div : ℝ := max 1 (Nat.divisorRpowBoundConst δ)
  have hC_div_ge1 : 1 ≤ C_div := le_max_left _ _
  have hC_div_pos : 0 < C_div := by positivity
  let K_box : ℕ := 2 ^ (d * (d + 1))
  have hK_box_pos : 1 ≤ K_box := Nat.one_le_two_pow
  let C_tau : ℝ := (C_div ^ (3 * d)) * ((K_box : ℝ) ^ (ε₀ / 2))
  let C_geom : ℝ := C_tau * (24 * ((K_box : ℝ) ^ 3))
  have hC_geom_pos : 0 < C_geom := by positivity
  refine ⟨C_geom, hC_geom_pos, fun lam X a₀ b₀ c₀ A B C I I' I'' _ hX1 hadm ↦ ?_⟩
  have hX_pos : 0 < X := by positivity
  -- Complement finsets `Ic, I'c, I''c`.
  let Ic : Finset (Fin d) := Finset.univ \ I
  let I'c : Finset (Fin d) := Finset.univ \ I'
  let I''c : Finset (Fin d) := Finset.univ \ I''
  let OuterBox := (Fintype.piFinset fun i : {i : Fin d // i ∈ Ic} ↦ dyadicBox (A i.1)) ×ˢ
    ((Fintype.piFinset fun i : {i : Fin d // i ∈ I'c} ↦ dyadicBox (B i.1)) ×ˢ
      (Fintype.piFinset fun i : {i : Fin d // i ∈ I''c} ↦ dyadicBox (C i.1)))
  let InnerBox := (Fintype.piFinset fun i : {i : Fin d // i ∈ I} ↦ dyadicBox (A i.1)) ×ˢ
    ((Fintype.piFinset fun i : {i : Fin d // i ∈ I'} ↦ dyadicBox (B i.1)) ×ˢ
      (Fintype.piFinset fun i : {i : Fin d // i ∈ I''} ↦ dyadicBox (C i.1)))
  -- Project each solution `p ∈ monomialFinset` to `outerProj p ∈ OuterBox`.
  let outerProj : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) →
      ({i : Fin d // i ∈ Ic} → ℕ) ×
        (({i : Fin d // i ∈ I'c} → ℕ) × ({i : Fin d // i ∈ I''c} → ℕ)) :=
    fun p ↦ (fun i ↦ p.1 i.1, (fun i ↦ p.2.1 i.1, fun i ↦ p.2.2 i.1))
  let innerProj : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) →
      ({i : Fin d // i ∈ I} → ℕ) ×
        (({i : Fin d // i ∈ I'} → ℕ) × ({i : Fin d // i ∈ I''} → ℕ)) :=
    fun p ↦ (fun i ↦ p.1 i.1, (fun i ↦ p.2.1 i.1, fun i ↦ p.2.2 i.1))
  have houter_maps : ∀ p ∈ monomialFinset d a₀ b₀ c₀ A B C, outerProj p ∈ OuterBox := by
    intro p hp
    rw [mem_monomialFinset_iff] at hp
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ hp.1 i.1),
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ hp.2.1 i.1),
        Fintype.mem_piFinset.mpr (fun i ↦ hp.2.2.1 i.1)⟩⟩
  -- Box upper bounds `X_box, Y_box, Z_box : ℕ`.
  let X_box : ℕ := ∏ i ∈ I, (2 * A i) ^ (i.1 + 1)
  let Y_box : ℕ := ∏ i ∈ I', (2 * B i) ^ (i.1 + 1)
  let Z_box : ℕ := ∏ i ∈ I'', (2 * C i) ^ (i.1 + 1)
  have hsum_exp_le : ∀ S : Finset (Fin d), ∑ i ∈ S, (i.1 + 1) ≤ d * (d + 1) := fun S ↦
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun i _ ↦ (by omega : i.1 + 1 ≤ d + 1))).trans_eq (by simp)
  have hbox_pos_and_le : ∀ (S : Finset (Fin d)) (V : Fin d → ℕ),
      (∀ i, 1 ≤ V i) → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X →
      1 ≤ (∏ i ∈ S, (2 * V i) ^ (i.1 + 1)) ∧
        ((∏ i ∈ S, (2 * V i) ^ (i.1 + 1) : ℕ) : ℝ) ≤
          (K_box : ℝ) * (∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1)) ∧
        ((∏ i ∈ S, (2 * V i) ^ (i.1 + 1) : ℕ) : ℝ) ≤ (K_box : ℝ) * X := by
    intro S V hV1 hVpow
    have h1 : 1 ≤ ∏ i ∈ S, (2 * V i) ^ (i.1 + 1) :=
      Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (by have := hV1 i; omega)
    have h2 : ((∏ i ∈ S, (2 * V i) ^ (i.1 + 1) : ℕ) : ℝ) ≤
        (K_box : ℝ) * (∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1)) := by
      push_cast
      have heq : (∏ i ∈ S, (2 * (V i : ℝ)) ^ (i.1 + 1)) =
          (2 : ℝ) ^ (∑ i ∈ S, (i.1 + 1)) * ∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
      rw [heq]
      have hpow2 : (2 : ℝ) ^ (∑ i ∈ S, (i.1 + 1)) ≤ (K_box : ℝ) := by
        dsimp [K_box]; push_cast
        exact pow_le_pow_right₀ (by norm_num) (hsum_exp_le S)
      exact mul_le_mul_of_nonneg_right hpow2 (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have h3 : (∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1)) ≤ X := by
      have h3_nat : ∏ i ∈ S, (V i) ^ (i.1 + 1) ≤ ∏ i : Fin d, (V i) ^ (i.1 + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun i _ _ ↦
          Nat.one_le_pow _ _ (hV1 i)
      exact (by exact_mod_cast h3_nat : (∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1)) ≤ _).trans hVpow
    exact ⟨h1, h2, h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))⟩
  have hX_box_bds := hbox_pos_and_le I A (fun i ↦ (hadm.A_bounds i).1) hadm.prod_A_pow
  have hY_box_bds := hbox_pos_and_le I' B (fun i ↦ (hadm.B_bounds i).1) hadm.prod_B_pow
  have hZ_box_bds := hbox_pos_and_le I'' C (fun i ↦ (hadm.C_bounds i).1) hadm.prod_C_pow_high
  -- Divisor bound on any `(x, y, z) ∈ [1, X_box] × [1, Y_box] × [1, Z_box]`:
  have htau_xyz : ∀ {x y z : ℕ}, x ≤ X_box → y ≤ Y_box → z ≤ Z_box →
      ((x.divisors.card ^ I.card * y.divisors.card ^ I'.card *
        z.divisors.card ^ I''.card : ℕ) : ℝ) ≤ C_tau * X ^ (ε₀ / 2) := by
    intro x y z hx hy hz
    have hsingle : ∀ {m : ℕ} (S : Finset (Fin d)), (m : ℝ) ≤ (K_box : ℝ) * X →
        (m.divisors.card : ℝ) ^ S.card ≤ (C_div ^ d) * ((K_box : ℝ) * X) ^ (ε₀ / 6) := by
      intro m S hm
      have hcard_le_d : S.card ≤ d :=
        (Finset.card_le_card (Finset.subset_univ S)).trans_eq (by simp)
      have h1 : (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ δ :=
        (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ m).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have h2 : (m.divisors.card : ℝ) ≤ C_div * ((K_box : ℝ) * X) ^ δ :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm hδ.le)
          hC_div_pos.le)
      have hbase_ge1 : 1 ≤ C_div * ((K_box : ℝ) * X) ^ δ := by
        have hKX1 : 1 ≤ (K_box : ℝ) * X := by
          have : (1 : ℝ) ≤ K_box := by exact_mod_cast hK_box_pos
          nlinarith
        exact one_le_mul_of_one_le_of_one_le hC_div_ge1 (Real.one_le_rpow hKX1 hδ.le)
      calc (m.divisors.card : ℝ) ^ S.card
          ≤ (C_div * ((K_box : ℝ) * X) ^ δ) ^ S.card :=
            pow_le_pow_left₀ (by positivity) h2 S.card
        _ ≤ (C_div * ((K_box : ℝ) * X) ^ δ) ^ d :=
            pow_le_pow_right₀ hbase_ge1 hcard_le_d
        _ = (C_div ^ d) * ((K_box : ℝ) * X) ^ (ε₀ / 6) := by
            rw [mul_pow, ← Real.rpow_natCast (((K_box : ℝ) * X) ^ δ) d,
              ← Real.rpow_mul (by positivity)]
            congr 2; dsimp [δ]; field_simp [hd_rpos.ne']
    have htx := hsingle I ((Nat.cast_le.mpr hx).trans hX_box_bds.2.2)
    have hty := hsingle I' ((Nat.cast_le.mpr hy).trans hY_box_bds.2.2)
    have htz := hsingle I'' ((Nat.cast_le.mpr hz).trans hZ_box_bds.2.2)
    push_cast
    calc (x.divisors.card : ℝ) ^ I.card * (y.divisors.card : ℝ) ^ I'.card *
          (z.divisors.card : ℝ) ^ I''.card
        ≤ ((C_div ^ d) * ((K_box : ℝ) * X) ^ (ε₀ / 6)) *
            ((C_div ^ d) * ((K_box : ℝ) * X) ^ (ε₀ / 6)) *
            ((C_div ^ d) * ((K_box : ℝ) * X) ^ (ε₀ / 6)) :=
          mul_le_mul (mul_le_mul htx hty (by positivity) (by positivity)) htz
            (by positivity) (by positivity)
      _ = (C_div ^ (3 * d)) * (((K_box : ℝ) * X) ^ (ε₀ / 6) *
            ((K_box : ℝ) * X) ^ (ε₀ / 6) * ((K_box : ℝ) * X) ^ (ε₀ / 6)) := by
          have : C_div ^ d * C_div ^ d * C_div ^ d = C_div ^ (3 * d) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [← this]; ring
      _ = (C_div ^ (3 * d)) * ((K_box : ℝ) * X) ^ (ε₀ / 2) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 2; ring
      _ = C_tau * X ^ (ε₀ / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C_tau]; ring
  -- Split product over `Fin d` into `S` and `univ \ S`.
  have hsplit_prod : ∀ {M : Type} [CommMonoid M] (S : Finset (Fin d)) (g : Fin d → M),
      (∏ i : Fin d, g i) = (∏ i ∈ Finset.univ \ S, g i) * (∏ i ∈ S, g i) := by
    intro M _ S g
    have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
    have hunion : (Finset.univ \ S) ∪ S = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ S)
    rw [← Finset.prod_union hdisj, hunion]
  -- Bound each outer fiber `fib_out` over `w ∈ OuterBox`:
  have houter_fiber_le : ∀ w ∈ OuterBox,
      (((monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ outerProj p = w)).card : ℝ) ≤
        (C_tau * X ^ (ε₀ / 2)) *
          (2 + 24 * (K_box : ℝ) ^ 3 *
            ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
              (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2)) := by
    intro w hw
    set fib_out := (monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ outerProj p = w)
    by_cases hne : fib_out.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_m := (Finset.mem_filter.mp hp₀).1
      rw [mem_monomialFinset_iff] at hp₀_m
      -- Define `a', b', c'` from `w`:
      let a' : ℕ := a₀ * ∏ i : {i : Fin d // i ∈ Ic}, (w.1 i) ^ (i.1.1 + 1)
      let b' : ℕ := b₀ * ∏ i : {i : Fin d // i ∈ I'c}, (w.2.1 i) ^ (i.1.1 + 1)
      let c' : ℕ := c₀ * ∏ i : {i : Fin d // i ∈ I''c}, (w.2.2 i) ^ (i.1.1 + 1)
      -- Positivity of `a', b', c'`:
      have hwA : ∀ i : {i : Fin d // i ∈ Ic}, w.1 i ∈ dyadicBox (A i.1) :=
        Fintype.mem_piFinset.mp (Finset.mem_product.mp hw).1
      have hwB : ∀ i : {i : Fin d // i ∈ I'c}, w.2.1 i ∈ dyadicBox (B i.1) :=
        Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hw).2).1
      have hwC : ∀ i : {i : Fin d // i ∈ I''c}, w.2.2 i ∈ dyadicBox (C i.1) :=
        Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hw).2).2
      have ha'_pos : 0 < a' := Nat.mul_pos hadm.a₀_pos (Finset.one_le_prod fun i _ ↦
        Nat.one_le_pow _ _ (by
          have := (mem_dyadicBox_iff.mp (hwA i)).1; have := (hadm.A_bounds i.1).1; omega))
      have hb'_pos : 0 < b' := Nat.mul_pos hadm.b₀_pos (Finset.one_le_prod fun i _ ↦
        Nat.one_le_pow _ _ (by
          have := (mem_dyadicBox_iff.mp (hwB i)).1; have := (hadm.B_bounds i.1).1; omega))
      have hc'_pos : 0 < c' := Nat.mul_pos hadm.c₀_pos (Finset.one_le_prod fun i _ ↦
        Nat.one_le_pow _ _ (by
          have := (mem_dyadicBox_iff.mp (hwC i)).1; have := (hadm.C_bounds i.1).1; omega))
      -- Helper connecting `∏ i : {i // i ∈ S}, f i` with `∏ i ∈ S, f i`.
      have hprod_attach : ∀ (S : Finset (Fin d)) (g : Fin d → ℕ),
          (∏ i : {i : Fin d // i ∈ S}, g i.1) = ∏ i ∈ S, g i := fun S g ↦ by
        simpa using Finset.prod_coe_sort S g
      let xyzMap : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) → ℕ × ℕ × ℕ :=
        fun p ↦ (∏ i ∈ I, (p.1 i) ^ (i.1 + 1),
          (∏ i ∈ I', (p.2.1 i) ^ (i.1 + 1), ∏ i ∈ I'', (p.2.2 i) ^ (i.1 + 1)))
      have hrad_dvd_lin : ∀ {v₀ : ℕ} {S : Finset (Fin d)} {v : Fin d → ℕ} {q : ℕ},
          q.Prime → q ∣ v₀ * ∏ i ∈ S, (v i) ^ (i.1 + 1) → q ∣ v₀ * ∏ i : Fin d, v i := by
        intro v₀ S v q hq hdvd
        rcases hq.dvd_mul.mp hdvd with hq0 | hqprod
        · exact dvd_mul_of_dvd_left hq0 _
        · rcases Prime.exists_mem_finset_dvd hq.prime hqprod with ⟨i, _, hqi⟩
          exact dvd_mul_of_dvd_right
            ((hq.dvd_of_dvd_pow hqi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
      have ha'_eq_p : ∀ p ∈ fib_out,
          a' = a₀ * ∏ i ∈ Ic, (p.1 i) ^ (i.1 + 1) ∧
          b' = b₀ * ∏ i ∈ I'c, (p.2.1 i) ^ (i.1 + 1) ∧
          c' = c₀ * ∏ i ∈ I''c, (p.2.2 i) ^ (i.1 + 1) := by
        intro p hp
        have hpw : outerProj p = w := (Finset.mem_filter.mp hp).2
        have hw1 : ∀ i : {i : Fin d // i ∈ Ic}, w.1 i = p.1 i.1 :=
          fun i ↦ (congr_fun (congr_arg Prod.fst hpw) i).symm
        have hw2 : ∀ i : {i : Fin d // i ∈ I'c}, w.2.1 i = p.2.1 i.1 :=
          fun i ↦ (congr_fun (congr_arg Prod.fst (congr_arg Prod.snd hpw)) i).symm
        have hw3 : ∀ i : {i : Fin d // i ∈ I''c}, w.2.2 i = p.2.2 i.1 :=
          fun i ↦ (congr_fun (congr_arg Prod.snd (congr_arg Prod.snd hpw)) i).symm
        refine ⟨?_, ?_, ?_⟩
        · change a₀ * ∏ i : {i : Fin d // i ∈ Ic}, (w.1 i) ^ (i.1.1 + 1) = _
          rw [Finset.prod_congr rfl (fun i _ ↦ by rw [hw1 i]),
            hprod_attach Ic (fun i ↦ (p.1 i) ^ (i.1 + 1))]
        · change b₀ * ∏ i : {i : Fin d // i ∈ I'c}, (w.2.1 i) ^ (i.1.1 + 1) = _
          rw [Finset.prod_congr rfl (fun i _ ↦ by rw [hw2 i]),
            hprod_attach I'c (fun i ↦ (p.2.1 i) ^ (i.1 + 1))]
        · change c₀ * ∏ i : {i : Fin d // i ∈ I''c}, (w.2.2 i) ^ (i.1.1 + 1) = _
          rw [Finset.prod_congr rfl (fun i _ ↦ by rw [hw3 i]),
            hprod_attach I''c (fun i ↦ (p.2.2 i) ^ (i.1 + 1))]
      have hcop_abc' : Nat.gcd a' (Nat.gcd b' c') = 1 := by
        by_contra hne1
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
        have hqa' : q ∣ a' := hq_dvd.trans (Nat.gcd_dvd_left _ _)
        have hqb' : q ∣ b' := hq_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
        have hqc' : q ∣ c' := hq_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
        rcases ha'_eq_p p₀ hp₀ with ⟨ha0_eq, hb0_eq, hc0_eq⟩
        have hqa := hrad_dvd_lin hq_prime (ha0_eq ▸ hqa')
        have hqb := hrad_dvd_lin hq_prime (hb0_eq ▸ hqb')
        have hqc := hrad_dvd_lin hq_prime (hc0_eq ▸ hqc')
        have hq1 : q ∣ Nat.gcd (a₀ * ∏ i : Fin d, p₀.1 i)
            (Nat.gcd (b₀ * ∏ i : Fin d, p₀.2.1 i) (c₀ * ∏ i : Fin d, p₀.2.2 i)) :=
          Nat.dvd_gcd hqa (Nat.dvd_gcd hqb hqc)
        rw [hp₀_m.2.2.2.2] at hq1
        exact hq_prime.not_dvd_one hq1
      -- Show `xyzMap` maps `fib_out` into `Nat.ternaryPrimitivePosFinset`:
      have hxyz_maps : ∀ p ∈ fib_out,
          xyzMap p ∈ Nat.ternaryPrimitivePosFinset a' b' c' X_box Y_box Z_box := by
        intro p hp
        have hp_m := (Finset.mem_filter.mp hp).1
        rw [mem_monomialFinset_iff] at hp_m
        rcases ha'_eq_p p hp with ⟨ha_eq, hb_eq, hc_eq⟩
        rw [Nat.mem_ternaryPrimitivePosFinset_iff]
        have hx1 : 1 ≤ (xyzMap p).1 := Finset.one_le_prod fun i _ ↦
          Nat.one_le_pow _ _ (by
            have := (mem_dyadicBox_iff.mp (hp_m.1 i)).1; have := (hadm.A_bounds i).1; omega)
        have hxX : (xyzMap p).1 ≤ X_box := Finset.prod_le_prod fun i _ ↦
          Nat.pow_le_pow_left (mem_dyadicBox_iff.mp (hp_m.1 i)).2.le _
        have hy1 : 1 ≤ (xyzMap p).2.1 := Finset.one_le_prod fun i _ ↦
          Nat.one_le_pow _ _ (by
            have := (mem_dyadicBox_iff.mp (hp_m.2.1 i)).1; have := (hadm.B_bounds i).1; omega)
        have hyY : (xyzMap p).2.1 ≤ Y_box := Finset.prod_le_prod fun i _ ↦
          Nat.pow_le_pow_left (mem_dyadicBox_iff.mp (hp_m.2.1 i)).2.le _
        have hz1 : 1 ≤ (xyzMap p).2.2 := Finset.one_le_prod fun i _ ↦
          Nat.one_le_pow _ _ (by
            have := (mem_dyadicBox_iff.mp (hp_m.2.2.1 i)).1; have := (hadm.C_bounds i).1; omega)
        have hzZ : (xyzMap p).2.2 ≤ Z_box := Finset.prod_le_prod fun i _ ↦
          Nat.pow_le_pow_left (mem_dyadicBox_iff.mp (hp_m.2.2.1 i)).2.le _
        have hlin_eq : a' * (xyzMap p).1 + b' * (xyzMap p).2.1 = c' * (xyzMap p).2.2 := by
          dsimp [xyzMap]
          rw [ha_eq, hb_eq, hc_eq, mul_assoc, mul_assoc, mul_assoc,
            ← hsplit_prod I (fun i ↦ (p.1 i) ^ (i.1 + 1)),
            ← hsplit_prod I' (fun i ↦ (p.2.1 i) ^ (i.1 + 1)),
            ← hsplit_prod I'' (fun i ↦ (p.2.2 i) ^ (i.1 + 1))]
          exact hp_m.2.2.2.1
        have hxyz_cop : Nat.gcd (xyzMap p).1 (Nat.gcd (xyzMap p).2.1 (xyzMap p).2.2) = 1 := by
          by_contra hne1
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hqx : q ∣ (1 : ℕ) * (xyzMap p).1 := by
            rw [one_mul]; exact hq_dvd.trans (Nat.gcd_dvd_left _ _)
          have hqy : q ∣ (1 : ℕ) * (xyzMap p).2.1 := by
            rw [one_mul]; exact hq_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
          have hqz : q ∣ (1 : ℕ) * (xyzMap p).2.2 := by
            rw [one_mul]; exact hq_dvd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
          have hqa : q ∣ a₀ * ∏ i : Fin d, p.1 i := by
            have := hrad_dvd_lin hq_prime hqx; rw [one_mul] at this
            exact dvd_mul_of_dvd_right this a₀
          have hqb : q ∣ b₀ * ∏ i : Fin d, p.2.1 i := by
            have := hrad_dvd_lin hq_prime hqy; rw [one_mul] at this
            exact dvd_mul_of_dvd_right this b₀
          have hqc : q ∣ c₀ * ∏ i : Fin d, p.2.2 i := by
            have := hrad_dvd_lin hq_prime hqz; rw [one_mul] at this
            exact dvd_mul_of_dvd_right this c₀
          have hq1 : q ∣ Nat.gcd (a₀ * ∏ i : Fin d, p.1 i)
              (Nat.gcd (b₀ * ∏ i : Fin d, p.2.1 i) (c₀ * ∏ i : Fin d, p.2.2 i)) :=
            Nat.dvd_gcd hqa (Nat.dvd_gcd hqb hqc)
          rw [hp_m.2.2.2.2] at hq1
          exact hq_prime.not_dvd_one hq1
        exact ⟨hx1, hxX, hy1, hyY, hz1, hzZ, hlin_eq, hxyz_cop⟩
      -- Bound fiber of `xyzMap` on `fib_out` over any `t ∈ ternaryPrimitivePosFinset`:
      set TSet := Nat.ternaryPrimitivePosFinset a' b' c' X_box Y_box Z_box
      rw [Finset.card_eq_sum_card_fiberwise hxyz_maps, Nat.cast_sum]
      have hxyz_fib_le : ∀ t ∈ TSet,
          ((fib_out.filter (fun p ↦ xyzMap p = t)).card : ℝ) ≤ C_tau * X ^ (ε₀ / 2) := by
        intro t ht
        rw [Nat.mem_ternaryPrimitivePosFinset_iff] at ht
        rcases ht with ⟨hx1, hxX, hy1, hyY, hz1, hzZ, _, _⟩
        set subfib := fib_out.filter (fun p ↦ xyzMap p = t)
        have hinj_in : Set.InjOn innerProj subfib := by
          intro p₁ hp₁ p₂ hp₂ hin
          have hw₁ : outerProj p₁ = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
          have hw₂ : outerProj p₂ = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
          have hout_eq := hw₁.trans hw₂.symm
          have hin1 := congr_arg Prod.fst hin
          have hin2 := congr_arg Prod.fst (congr_arg Prod.snd hin)
          have hin3 := congr_arg Prod.snd (congr_arg Prod.snd hin)
          have hout1 := congr_arg Prod.fst hout_eq
          have hout2 := congr_arg Prod.fst (congr_arg Prod.snd hout_eq)
          have hout3 := congr_arg Prod.snd (congr_arg Prod.snd hout_eq)
          refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
          · by_cases hi : i ∈ I
            · exact congr_fun hin1 ⟨i, hi⟩
            · exact congr_fun hout1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · by_cases hi : i ∈ I'
            · exact congr_fun hin2 ⟨i, hi⟩
            · exact congr_fun hout2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · by_cases hi : i ∈ I''
            · exact congr_fun hin3 ⟨i, hi⟩
            · exact congr_fun hout3 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let FA := (Fintype.piFinset fun i : {i : Fin d // i ∈ I} ↦ dyadicBox (A i.1)).filter
          (fun u ↦ ∏ i : {i : Fin d // i ∈ I}, (u i) ^ (i.1.1 + 1) = t.1)
        let FB := (Fintype.piFinset fun i : {i : Fin d // i ∈ I'} ↦ dyadicBox (B i.1)).filter
          (fun u ↦ ∏ i : {i : Fin d // i ∈ I'}, (u i) ^ (i.1.1 + 1) = t.2.1)
        let FC := (Fintype.piFinset fun i : {i : Fin d // i ∈ I''} ↦ dyadicBox (C i.1)).filter
          (fun u ↦ ∏ i : {i : Fin d // i ∈ I''}, (u i) ^ (i.1.1 + 1) = t.2.2)
        have himg_sub : subfib.image innerProj ⊆ FA ×ˢ (FB ×ˢ FC) := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
          have hp_m := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hp_t : xyzMap p = t := (Finset.mem_filter.mp hp).2
          rw [mem_monomialFinset_iff] at hp_m
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr (fun i ↦ hp_m.1 i.1), ?_⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr (fun i ↦ hp_m.2.1 i.1), ?_⟩,
              Finset.mem_filter.mpr
                ⟨Fintype.mem_piFinset.mpr (fun i ↦ hp_m.2.2.1 i.1), ?_⟩⟩⟩
          · rw [hprod_attach I (fun i ↦ (p.1 i) ^ (i.1 + 1))]
            exact congr_arg Prod.fst hp_t
          · rw [hprod_attach I' (fun i ↦ (p.2.1 i) ^ (i.1 + 1))]
            exact congr_arg Prod.fst (congr_arg Prod.snd hp_t)
          · rw [hprod_attach I'' (fun i ↦ (p.2.2 i) ^ (i.1 + 1))]
            exact congr_arg Prod.snd (congr_arg Prod.snd hp_t)
        have hcf : subfib.card ≤ t.1.divisors.card ^ I.card *
            t.2.1.divisors.card ^ I'.card * t.2.2.divisors.card ^ I''.card := by
          rw [← Finset.card_image_of_injOn hinj_in]
          calc (subfib.image innerProj).card
              ≤ (FA ×ˢ (FB ×ˢ FC)).card := Finset.card_le_card himg_sub
            _ = FA.card * FB.card * FC.card := by
                rw [Finset.card_product, Finset.card_product, mul_assoc]
            _ ≤ t.1.divisors.card ^ I.card * t.2.1.divisors.card ^ I'.card *
                  t.2.2.divisors.card ^ I''.card :=
                Nat.mul_le_mul (Nat.mul_le_mul
                  (card_subset_monomial_fiber_le I A hx1)
                  (card_subset_monomial_fiber_le I' B hy1))
                  (card_subset_monomial_fiber_le I'' C hz1)
        exact (Nat.cast_le.mpr hcf).trans (htau_xyz hxX hyY hzZ)
      -- Apply Heath-Brown's ternary bound `Nat.card_ternaryPrimitivePosFinset_le`:
      have hHB := Nat.card_ternaryPrimitivePosFinset_le ha'_pos hb'_pos hc'_pos hcop_abc'
        hX_box_bds.1 hY_box_bds.1 hZ_box_bds.1
      -- Lower bound `max (a' * X_box) (max (b' * Y_box) (c' * Z_box)) ≥ c' * Z_box`:
      have hc'Z_ge : X ^ (1 - ε₀ / 2) ≤ (c' : ℝ) * (Z_box : ℝ) := by
        have hwC_ge : ∀ i : {i : Fin d // i ∈ I''c}, C i.1 ≤ w.2.2 i :=
          fun i ↦ (mem_dyadicBox_iff.mp (hwC i)).1
        have hc'_ge : ∏ i ∈ I''c, (C i) ^ (i.1 + 1) ≤ c' := by
          dsimp [c']
          calc ∏ i ∈ I''c, (C i) ^ (i.1 + 1)
              = ∏ i : {i : Fin d // i ∈ I''c}, (C i.1) ^ (i.1.1 + 1) :=
                (hprod_attach I''c (fun i ↦ (C i) ^ (i.1 + 1))).symm
            _ ≤ ∏ i : {i : Fin d // i ∈ I''c}, (w.2.2 i) ^ (i.1.1 + 1) :=
                Finset.prod_le_prod fun i _ ↦
                  Nat.pow_le_pow_left (hwC_ge i) _
            _ ≤ c₀ * ∏ i : {i : Fin d // i ∈ I''c}, (w.2.2 i) ^ (i.1.1 + 1) :=
                Nat.le_mul_of_pos_left _ hadm.c₀_pos
        have hZ_ge : ∏ i ∈ I'', (C i) ^ (i.1 + 1) ≤ Z_box :=
          Finset.prod_le_prod fun i _ ↦
            Nat.pow_le_pow_left (by omega) _
        have hprod_C_le : ∏ i : Fin d, (C i) ^ (i.1 + 1) ≤ c' * Z_box := by
          rw [hsplit_prod I'' (fun i ↦ (C i) ^ (i.1 + 1))]
          exact Nat.mul_le_mul hc'_ge hZ_ge
        exact hadm.prod_C_pow_low.trans (by exact_mod_cast hprod_C_le)
      have hmax_ge : X ^ (1 - ε₀ / 2) ≤
          max ((a' : ℝ) * X_box) (max ((b' : ℝ) * Y_box) ((c' : ℝ) * Z_box)) :=
        hc'Z_ge.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hXYZ_le : (X_box : ℝ) * Y_box * Z_box ≤ (K_box : ℝ) ^ 3 *
          ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
            (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) := by
        calc (X_box : ℝ) * Y_box * Z_box
            ≤ ((K_box : ℝ) * ∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) *
                ((K_box : ℝ) * ∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                ((K_box : ℝ) * ∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1)) :=
              mul_le_mul (mul_le_mul hX_box_bds.2.1 hY_box_bds.2.1 (by positivity) (by positivity))
                hZ_box_bds.2.1 (by positivity) (by positivity)
          _ = (K_box : ℝ) ^ 3 *
                ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                  (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) := by ring
      have hTSet_le : (TSet.card : ℝ) ≤
          2 + 24 * (K_box : ℝ) ^ 3 *
            ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
              (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2) := by
        have hdiv1 : 24 * ((X_box : ℝ) * Y_box * Z_box) /
            max ((a' : ℝ) * X_box) (max ((b' : ℝ) * Y_box) ((c' : ℝ) * Z_box)) ≤
            24 * ((X_box : ℝ) * Y_box * Z_box) / X ^ (1 - ε₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmax_ge
        have hdiv2 : 24 * ((X_box : ℝ) * Y_box * Z_box) / X ^ (1 - ε₀ / 2) ≤
            24 * (K_box : ℝ) ^ 3 *
              ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hXYZ_le (by norm_num : (0 : ℝ) ≤ 24)]
        linarith [hHB, hdiv1, hdiv2]
      calc ∑ t ∈ TSet, ((fib_out.filter (fun p ↦ xyzMap p = t)).card : ℝ)
          ≤ ∑ _t ∈ TSet, (C_tau * X ^ (ε₀ / 2)) := Finset.sum_le_sum hxyz_fib_le
        _ = (C_tau * X ^ (ε₀ / 2)) * (TSet.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (C_tau * X ^ (ε₀ / 2)) *
              (2 + 24 * (K_box : ℝ) ^ 3 *
                ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                  (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2)) :=
            mul_le_mul_of_nonneg_left hTSet_le (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum over `w ∈ OuterBox` and simplify the two terms!
  have hOuter_card : (OuterBox.card : ℝ) =
      (∏ i ∈ Ic, (A i : ℝ)) * (∏ i ∈ I'c, (B i : ℝ)) * (∏ i ∈ I''c, (C i : ℝ)) := by
    have hcard_nat : OuterBox.card =
        (∏ i ∈ Ic, A i) * ((∏ i ∈ I'c, B i) * (∏ i ∈ I''c, C i)) := by
      change ((Fintype.piFinset fun i : {i : Fin d // i ∈ Ic} ↦ dyadicBox (A i.1)) ×ˢ
        ((Fintype.piFinset fun i : {i : Fin d // i ∈ I'c} ↦ dyadicBox (B i.1)) ×ˢ
          (Fintype.piFinset fun i : {i : Fin d // i ∈ I''c} ↦ dyadicBox (C i.1)))).card = _
      rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
        Fintype.card_piFinset]
      simp only [card_dyadicBox]
      rw [Finset.prod_coe_sort Ic A, Finset.prod_coe_sort I'c B, Finset.prod_coe_sort I''c C]
    rw [hcard_nat]
    push_cast
    ring
  --Relate `OuterBox.card` to `ABC / (∏_I A_i ∏_{I'} B_i ∏_{I''} C_i)`:
  set P_in : ℝ := (∏ i ∈ I, (A i : ℝ)) * (∏ i ∈ I', (B i : ℝ)) * (∏ i ∈ I'', (C i : ℝ))
  set P_out : ℝ := (∏ i ∈ Ic, (A i : ℝ)) * (∏ i ∈ I'c, (B i : ℝ)) * (∏ i ∈ I''c, (C i : ℝ))
  set P_all : ℝ := ∏ i : Fin d, ((A i : ℝ) * B i * C i)
  have hP_in_pos : 0 < P_in := by
    dsimp [P_in]
    refine mul_pos (mul_pos ?_ ?_) ?_
    · exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.A_bounds i).1
    · exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.B_bounds i).1
    · exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hadm.C_bounds i).1
  have hP_out_mul_in : P_out * P_in = P_all := by
    dsimp [P_out, P_in, P_all]
    have hA_sp := hsplit_prod I (fun i ↦ (A i : ℝ))
    have hB_sp := hsplit_prod I' (fun i ↦ (B i : ℝ))
    have hC_sp := hsplit_prod I'' (fun i ↦ (C i : ℝ))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA_sp, hB_sp, hC_sp]
    dsimp [Ic, I'c, I''c]; ring
  have hP_out_eq_div : P_out = P_all / P_in := eq_div_of_mul_eq hP_in_pos.ne' hP_out_mul_in
  have hpow_succ_prod : ∀ (S : Finset (Fin d)) (V : Fin d → ℕ),
      (∏ i ∈ S, (V i : ℝ) ^ (i.1 + 1)) = (∏ i ∈ S, (V i : ℝ)) * (∏ i ∈ S, (V i : ℝ) ^ i.1) := by
    intro S V
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']
  set Q_in : ℝ :=
    (∏ i ∈ I, (A i : ℝ) ^ i.1) * (∏ i ∈ I', (B i : ℝ) ^ i.1) * (∏ i ∈ I'', (C i : ℝ) ^ i.1)
  have hQ_nn : 0 ≤ Q_in := by dsimp [Q_in]; positivity
  have hsecond_prod_eq :
      P_out * ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
        (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) = P_all * Q_in := by
    rw [hpow_succ_prod I A, hpow_succ_prod I' B, hpow_succ_prod I'' C, ← hP_out_mul_in]
    dsimp [P_in, Q_in]; ring
  -- Now sum over `OuterBox`:
  rw [monomialCount_def, Finset.card_eq_sum_card_fiberwise houter_maps, Nat.cast_sum]
  set R_fib : ℝ := (C_tau * X ^ (ε₀ / 2)) *
    (2 + 24 * (K_box : ℝ) ^ 3 *
      ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
        (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2))
  have hsum_le : ∑ w ∈ OuterBox,
      (((monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ outerProj p = w)).card : ℝ) ≤
      P_out * R_fib := by
    calc ∑ w ∈ OuterBox,
          (((monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ outerProj p = w)).card : ℝ)
        ≤ ∑ _w ∈ OuterBox, R_fib := Finset.sum_le_sum houter_fiber_le
      _ = P_out * R_fib := by rw [Finset.sum_const, nsmul_eq_mul, hOuter_card]
  -- Expand `P_out * R_fib = Term1 + Term2` and bound each term!
  have hsplit_R : P_out * R_fib =
      (2 * C_tau) * (X ^ (ε₀ / 2) * P_all) / P_in +
      (C_tau * (24 * (K_box : ℝ) ^ 3)) *
        (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all) * Q_in := by
    dsimp [R_fib]
    have h1 : P_out * ((C_tau * X ^ (ε₀ / 2)) * 2) =
        (2 * C_tau) * (X ^ (ε₀ / 2) * P_all) / P_in := by
      rw [hP_out_eq_div]; ring
    have h2 : P_out * ((C_tau * X ^ (ε₀ / 2)) *
        (24 * (K_box : ℝ) ^ 3 *
          ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
            (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2))) =
        (C_tau * (24 * (K_box : ℝ) ^ 3)) *
          (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all) * Q_in := by
      calc P_out * ((C_tau * X ^ (ε₀ / 2)) *
            (24 * (K_box : ℝ) ^ 3 *
              ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) * (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1))) / X ^ (1 - ε₀ / 2)))
          = (C_tau * (24 * (K_box : ℝ) ^ 3)) * (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2)) *
              (P_out * ((∏ i ∈ I, (A i : ℝ) ^ (i.1 + 1)) *
                (∏ i ∈ I', (B i : ℝ) ^ (i.1 + 1)) *
                (∏ i ∈ I'', (C i : ℝ) ^ (i.1 + 1)))) := by ring
        _ = (C_tau * (24 * (K_box : ℝ) ^ 3)) *
              (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all) * Q_in := by
            rw [hsecond_prod_eq]; ring
    linarith
  have h2C_le_Cgeom : 2 * C_tau ≤ C_geom := by
    dsimp [C_geom]
    have hK3 : (1 : ℝ) ≤ (K_box : ℝ) ^ (3 : ℕ) :=
      one_le_pow₀ (by exact_mod_cast hK_box_pos)
    have h24 : (2 : ℝ) ≤ 24 * (K_box : ℝ) ^ (3 : ℕ) := by linarith
    exact mul_comm (2 : ℝ) C_tau ▸ mul_le_mul_of_nonneg_left h24 (by positivity)
  have hTerm1 : (2 * C_tau) * (X ^ (ε₀ / 2) * P_all) / P_in ≤
      C_geom * (X ^ (lam + 4 * ε₀) / P_in) := by
    have hX_all : X ^ (ε₀ / 2) * P_all ≤ X ^ (lam + 4 * ε₀) := by
      calc X ^ (ε₀ / 2) * P_all
          ≤ X ^ (ε₀ / 2) * X ^ (lam + 3 * ε₀ / 4) :=
            mul_le_mul_of_nonneg_left hadm.prod_ABC_high (by positivity)
        _ = X ^ (lam + 5 * ε₀ / 4) := by rw [← Real.rpow_add hX_pos]; ring_nf
        _ ≤ X ^ (lam + 4 * ε₀) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [mul_div_assoc]
    exact mul_le_mul h2C_le_Cgeom
      (div_le_div_of_nonneg_right hX_all hP_in_pos.le) (by positivity) hC_geom_pos.le
  have hTerm2 : (C_tau * (24 * (K_box : ℝ) ^ 3)) *
      (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all) * Q_in ≤
      C_geom * (X ^ (lam - 1 + 6 * ε₀) * Q_in) := by
    have hX_all2 : X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all ≤ X ^ (lam - 1 + 6 * ε₀) := by
      calc X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all
          = X ^ (ε₀ - 1) * P_all := by
            rw [← Real.rpow_sub hX_pos]; congr 2; ring
        _ ≤ X ^ (ε₀ - 1) * X ^ (lam + 3 * ε₀ / 4) :=
            mul_le_mul_of_nonneg_left hadm.prod_ABC_high (by positivity)
        _ = X ^ (lam - 1 + 7 * ε₀ / 4) := by rw [← Real.rpow_add hX_pos]; ring_nf
        _ ≤ X ^ (lam - 1 + 6 * ε₀) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    change C_geom * (X ^ (ε₀ / 2) / X ^ (1 - ε₀ / 2) * P_all) * Q_in ≤
      C_geom * (X ^ (lam - 1 + 6 * ε₀) * Q_in)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_all2 hQ_nn) hC_geom_pos.le
  linarith [hsum_le, hsplit_R, hTerm1, hTerm2]

end Papers.arxiv_2410_12234
