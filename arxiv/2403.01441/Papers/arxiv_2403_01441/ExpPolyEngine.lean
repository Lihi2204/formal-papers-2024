module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01441.BryanFulman
public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.IntExpPoly

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Memoized Scaled Exponential Polynomials for $g_\ell(k)$ and $N_\ell(n)$ ($0 \le n \le 21$)

`5040`-scaled subgroup-growth exponential polynomials (`gScaled5040Poly` for $1 \le k \le 21$) and
linear-step dynamic-programming polynomials (`nScaledPoly` for $0 \le n \le 21$) computing
$5040^n n! \, N_\ell(n)$ for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of
pairwise commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_01441.gPrimePowScaled`, `Papers.arxiv_2403_01441.gScaled5040Poly`,
  `Papers.arxiv_2403_01441.gScaled5040Poly_eval`,
  `Papers.arxiv_2403_01441.pairwise_gScaled5040Poly`,
  `Papers.arxiv_2403_01441.pos_bases_gScaled5040Poly`,
  `Papers.arxiv_2403_01441.nPolyScale`, `Papers.arxiv_2403_01441.gScaled5040Table`,
  `Papers.arxiv_2403_01441.nScaledPolyDot`, `Papers.arxiv_2403_01441.nScaledPolyRevAux`,
  `Papers.arxiv_2403_01441.nScaledPolyRev`, `Papers.arxiv_2403_01441.nScaledPoly`,
  `Papers.arxiv_2403_01441.pairwise_nScaledPoly`,
  `Papers.arxiv_2403_01441.nScaledPolyRev_spec`, `Papers.arxiv_2403_01441.nScaledPoly_eval`,
  `Papers.arxiv_2403_01441.nScaledBoundRev`, `Papers.arxiv_2403_01441.nScaledBoundLo`,
  `Papers.arxiv_2403_01441.nScaledBoundHi`, `Papers.arxiv_2403_01441.pairwise_nScaledBound`,
  `Papers.arxiv_2403_01441.nScaledBoundRev_spec`, `Papers.arxiv_2403_01441.nScaledBound_eval`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 2 (`main.tex:466–478, 495–502`): prime-power closed form and multiplicativity of
    $g_\ell(k)$ and recurrence $n N_\ell(n) = \sum_{k=1}^n g_\ell(k) N_\ell(n - k)$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

/-! ### `5040`-Scaled Subgroup-Growth Polynomials `gScaled5040Poly` (`1 ≤ k ≤ 21`) -/

/-- Clear-denominator `(numerator_poly, denominator)` pair for $g_\ell(p^m)$ using pure `Init`
`Nat.pow`. -/
@[expose] def gPrimePowScaled (p : ℕ) : ℕ → IntExpPoly × ℕ
  | 0 => ([(1, 1)], 1)
  | m' + 1 =>
    let prev := gPrimePowScaled p m'
    (IntExpPoly.mul prev.1 [(p, ((p ^ (m' + 1) : ℕ) : ℤ)), (1, -1)], prev.2 * (p ^ (m' + 1) - 1))
/-- Definitional unfolding of `gPrimePowScaled`. -/
theorem gPrimePowScaled_def (p m : ℕ) :
    gPrimePowScaled p m = match m with
      | 0 => ([(1, 1)], 1)
      | m' + 1 =>
        let prev := gPrimePowScaled p m'
        (IntExpPoly.mul prev.1 [(p, ((p ^ (m' + 1) : ℕ) : ℤ)), (1, -1)],
         prev.2 * (p ^ (m' + 1) - 1)) := by cases m <;> rfl

/-- Pure-`ℤ` exponential polynomial representing $5040 \, g_\ell(k)$ for $1 \le k \le 21$. -/
@[expose] def gScaled5040Poly (k : ℕ) : IntExpPoly :=
  let mulS (A B : IntExpPoly × ℕ) : IntExpPoly × ℕ := (IntExpPoly.mul A.1 B.1, A.2 * B.2)
  let raw : IntExpPoly × ℕ :=
    if ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).contains k then gPrimePowScaled k 1
    else match k with
      | 1 => ([(1, 1)], 1) | 4 => gPrimePowScaled 2 2
      | 6 => mulS (gPrimePowScaled 2 1) (gPrimePowScaled 3 1) | 8 => gPrimePowScaled 2 3
      | 9 => gPrimePowScaled 3 2 | 10 => mulS (gPrimePowScaled 2 1) (gPrimePowScaled 5 1)
      | 12 => mulS (gPrimePowScaled 2 2) (gPrimePowScaled 3 1)
      | 14 => mulS (gPrimePowScaled 2 1) (gPrimePowScaled 7 1)
      | 15 => mulS (gPrimePowScaled 3 1) (gPrimePowScaled 5 1) | 16 => gPrimePowScaled 2 4
      | 18 => mulS (gPrimePowScaled 2 1) (gPrimePowScaled 3 2)
      | 20 => mulS (gPrimePowScaled 2 2) (gPrimePowScaled 5 1)
      | 21 => mulS (gPrimePowScaled 3 1) (gPrimePowScaled 7 1) | _ => ([], 1)
  IntExpPoly.scale ((5040 / raw.2 : ℕ) : ℤ) raw.1

private lemma gPrimePowScaled_spec {p : ℕ} (hp : p.Prime) (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (gPrimePowScaled p m).1.eval ℓ =
      (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p ^ m) : ℤ) *
        ((gPrimePowScaled p m).2 : ℤ) := by
  have hsnd : ∀ r : ℕ, (gPrimePowScaled p r).2 = ∏ j ∈ Finset.Icc 1 r, (p ^ j - 1) := fun r ↦ by
    induction r with
    | zero => simp [gPrimePowScaled]
    | succ r ih => rw [gPrimePowScaled, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 r)]
  have hfst : (gPrimePowScaled p m).1.eval ℓ =
      ((∏ j ∈ Finset.Icc 1 m, (p ^ (ℓ + j - 1) - 1) : ℕ) : ℤ) := by
    induction m with
    | zero => simp [gPrimePowScaled]
    | succ m ih =>
      rw [gPrimePowScaled, IntExpPoly.eval_mul, ih,
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 m), Nat.cast_mul]; congr 1
      simp only [IntExpPoly.eval_cons, IntExpPoly.eval_nil, add_zero, Nat.cast_pow, Nat.cast_one,
        one_pow, mul_one]
      rw [← pow_add, show m + 1 + (ℓ - 1) = ℓ + (m + 1) - 1 by omega,
        Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]; ring
  rw [hfst, hsnd m, ← Nat.cast_mul, subgroupGrowth_freeAbelian_prime_pow_mul_prod hp ℓ m]

private lemma gScaled_ppow {p m k ℓ : ℕ} (hp : p.Prime) (hk : p ^ m = k)
    (hdvd : (gPrimePowScaled p m).2 ∣ 5040) (hℓ : 1 ≤ ℓ) :
    (IntExpPoly.scale ((5040 / (gPrimePowScaled p m).2 : ℕ) : ℤ) (gPrimePowScaled p m).1).eval ℓ =
      5040 * (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℤ) := by
  subst hk; rw [IntExpPoly.eval_scale, gPrimePowScaled_spec hp m hℓ, ← mul_assoc,
    mul_right_comm _ _ ((gPrimePowScaled p m).2 : ℤ), ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  ring

private lemma gScaled_mul {p₁ m₁ p₂ m₂ k ℓ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hcop : (p₁ ^ m₁).Coprime (p₂ ^ m₂)) (hk : p₁ ^ m₁ * p₂ ^ m₂ = k)
    (hdvd : (gPrimePowScaled p₁ m₁).2 * (gPrimePowScaled p₂ m₂).2 ∣ 5040) (hℓ : 1 ≤ ℓ) :
    (IntExpPoly.scale
        ((5040 / ((gPrimePowScaled p₁ m₁).2 * (gPrimePowScaled p₂ m₂).2) : ℕ) : ℤ)
        (IntExpPoly.mul (gPrimePowScaled p₁ m₁).1 (gPrimePowScaled p₂ m₂).1)).eval ℓ =
      5040 * (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℤ) := by
  subst hk; set d₁ := (gPrimePowScaled p₁ m₁).2; set d₂ := (gPrimePowScaled p₂ m₂).2
  rw [IntExpPoly.eval_scale, IntExpPoly.eval_mul, gPrimePowScaled_spec hp₁ m₁ hℓ,
    gPrimePowScaled_spec hp₂ m₂ hℓ, Group.subgroupGrowth_freeAbelian_mul_of_coprime ℓ hcop,
    Nat.cast_mul]
  have h5040 : ((5040 / (d₁ * d₂) : ℕ) : ℤ) * ((d₁ : ℤ) * (d₂ : ℤ)) = 5040 := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  linear_combination (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p₁ ^ m₁) : ℤ) *
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (p₂ ^ m₂) : ℤ) * h5040

/-- Exact evaluation `(gScaled5040Poly k).eval ℓ = 5040 * g_ℓ(k)` for `1 ≤ k ≤ 21` and `1 ≤ ℓ`. -/
theorem gScaled5040Poly_eval {k ℓ : ℕ} (hk1 : 1 ≤ k) (hk21 : k ≤ 21) (hℓ : 1 ≤ ℓ) :
    (gScaled5040Poly k).eval ℓ =
      5040 * (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℤ) := by
  interval_cases k
  · simp [gScaled5040Poly, Group.subgroupGrowth_one]
  all_goals dsimp only [gScaled5040Poly, List.contains, List.elem, BEq.beq, Nat.beq]
  all_goals first
    | exact gScaled_ppow (by decide) rfl (by decide) hℓ
    | exact gScaled_mul (by decide) (by decide) (by decide) rfl (by decide) hℓ

/-- Every `gScaled5040Poly k` (`1 ≤ k ≤ 21`) is in strictly descending base order. -/
theorem pairwise_gScaled5040Poly {k : ℕ} (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    (gScaled5040Poly k).Pairwise fun x y ↦ y.1 < x.1 := by
  interval_cases k <;> decide

/-- Every term in `gScaled5040Poly k` (`1 ≤ k ≤ 21`) has base `≥ 1`. -/
theorem pos_bases_gScaled5040Poly {k : ℕ} (hk1 : 1 ≤ k) (hk21 : k ≤ 21) :
    ∀ p ∈ gScaled5040Poly k, 1 ≤ p.1 := by
  interval_cases k <;> decide

/-! ### Memoized Scaled Polynomials `nScaledPoly` for $N_\ell(n)$ ($0 \le n \le 21$) -/

/-- Positive integer scaling factor $5040^n \, n!$ clearing denominators of $N_\ell(n)$. -/
@[expose] def nPolyScale (n : ℕ) : ℕ := 5040 ^ n * n.factorial
/-- Definitional unfolding of `nPolyScale`. -/
theorem nPolyScale_def (n : ℕ) : nPolyScale n = 5040 ^ n * n.factorial := rfl

/-- `nPolyScale n` is strictly positive for every `n : ℕ`. -/
theorem nPolyScale_pos (n : ℕ) : 0 < nPolyScale n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos n)

/-- Precomputed table `[gScaled5040Poly 1, ..., gScaled5040Poly 21]` for fast DP convolution. -/
@[expose] def gScaled5040Table : List IntExpPoly :=
  (List.range 21).map fun j ↦ gScaled5040Poly (j + 1)

/-- Single linear convolution pass over `[P_r, ..., P_0]` zipped with `gScaled5040Table`. -/
@[expose] def nScaledPolyDot (r j w : ℕ) :
    List IntExpPoly → List IntExpPoly → IntExpPoly
  | [], _ | _, [] => []
  | Q :: rest, g :: gs =>
    IntExpPoly.merge (IntExpPoly.scale (w : ℤ) (IntExpPoly.mulDesc g Q))
      (nScaledPolyDot r (j + 1) (w * 5040 * (r - j)) rest gs)

/-- Reverse-ordered memoized DP table `[P_n, ..., P_0]` for $N_\ell(0), \dots, N_\ell(n)$. -/
@[expose] def nScaledPolyRevAux (gs : List IntExpPoly) : ℕ → List IntExpPoly
  | 0 => [[(1, 1)]]
  | r + 1 =>
    let prev := nScaledPolyRevAux gs r
    nScaledPolyDot r 0 1 prev gs :: prev

/-- Reverse-ordered memoized DP table `[P_n, ..., P_0]` using `gScaled5040Table`. -/
@[expose] def nScaledPolyRev (n : ℕ) : List IntExpPoly := nScaledPolyRevAux gScaled5040Table n

/-- Pure-`ℤ` exponential polynomial representing `nPolyScale n * commutingPermNorm ℓ n` for
$0 \le n \le 21$ and $1 \le \ell$. -/
@[expose] def nScaledPoly (n : ℕ) : IntExpPoly := (nScaledPolyRev n).headD []
/-- Definitional unfolding of `nScaledPoly`. -/
theorem nScaledPoly_def (n : ℕ) : nScaledPoly n = (nScaledPolyRev n).headD [] := rfl

private lemma pairwise_nScaledPolyDot (r j w : ℕ) (L gs : List IntExpPoly)
    (hL : ∀ Q ∈ L, Q.Pairwise fun x y ↦ y.1 < x.1)
    (hgs : ∀ g ∈ gs, ∀ p ∈ g, 1 ≤ p.1) :
    (nScaledPolyDot r j w L gs).Pairwise fun x y ↦ y.1 < x.1 := by
  induction L generalizing j w gs with
  | nil => cases gs <;> simp [nScaledPolyDot]
  | cons Q rest ih =>
    cases gs with
    | nil => simp [nScaledPolyDot]
    | cons g gs' =>
      rw [nScaledPolyDot]
      exact IntExpPoly.pairwise_merge
        (IntExpPoly.pairwise_scale _
          (IntExpPoly.pairwise_mulDesc (hgs g List.mem_cons_self) (hL Q List.mem_cons_self)))
        (ih (j + 1) (w * 5040 * (r - j)) gs'
          (fun X hX ↦ hL X (List.mem_cons_of_mem _ hX))
          (fun X hX ↦ hgs X (List.mem_cons_of_mem _ hX)))

private lemma pairwise_nScaledPolyRevAux (n : ℕ) :
    ∀ P ∈ nScaledPolyRevAux gScaled5040Table n, P.Pairwise fun x y ↦ y.1 < x.1 := by
  have hgs : ∀ g ∈ gScaled5040Table, ∀ p ∈ g, 1 ≤ p.1 := by
    intro g hg
    rw [gScaled5040Table, List.mem_map] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    exact pos_bases_gScaled5040Poly (by omega) (by rw [List.mem_range] at hj; omega)
  induction n with
  | zero => intro P hP; simp only [nScaledPolyRevAux] at hP; rw [List.mem_singleton.mp hP]; decide
  | succ r ih =>
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hm
    · exact pairwise_nScaledPolyDot r 0 1 (nScaledPolyRevAux gScaled5040Table r)
        gScaled5040Table ih hgs
    · exact ih P hm

/-- Every `nScaledPoly n` is in strictly descending base order. -/
theorem pairwise_nScaledPoly (n : ℕ) : (nScaledPoly n).Pairwise fun x y ↦ y.1 < x.1 := by
  cases h : nScaledPolyRev n with
  | nil => simp [nScaledPoly_def, h]
  | cons P Ps =>
    have hmem : P ∈ nScaledPolyRevAux gScaled5040Table n := by
      rw [← nScaledPolyRev, h]; exact List.mem_cons_self
    simpa [nScaledPoly_def, h] using pairwise_nScaledPolyRevAux n P hmem

/-- Evaluation specification of `nScaledPolyDot r j w L gs`. -/
theorem eval_nScaledPolyDot (r j ℓ w : ℕ) (L gs : List IntExpPoly)
    (hw : w = 5040 ^ j * r.descFactorial j) (hgs : gScaled5040Table.drop j = gs) :
    (nScaledPolyDot r j w L gs).eval ℓ =
      ∑ i ∈ Finset.range (min L.length gs.length),
        ((5040 ^ (j + i) * r.descFactorial (j + i) : ℕ) : ℤ) *
          (gScaled5040Poly (j + i + 1)).eval ℓ * (L.getD i []).eval ℓ := by
  induction L generalizing j w gs with
  | nil => cases gs <;> simp [nScaledPolyDot]
  | cons Q rest ih =>
    cases gs with
    | nil => simp [nScaledPolyDot]
    | cons g gs' =>
      have hj_len : j < gScaled5040Table.length := by
        have hdrop := congrArg List.length hgs
        simp only [List.length_cons, List.length_drop, gScaled5040Table, List.length_map,
          List.length_range] at hdrop
        have hj21 : j ≤ 21 := by omega
        by_contra hnot
        have : 21 ≤ j := by
          simp only [gScaled5040Table, List.length_map, List.length_range] at hnot; omega
        have hj21eq : j = 21 := by omega
        subst hj21eq; simp at hdrop
      have hdrop :
          gScaled5040Table.drop j = gScaled5040Table[j] :: gScaled5040Table.drop (j + 1) :=
        List.drop_eq_getElem_cons hj_len
      rw [hgs] at hdrop
      obtain ⟨hg_eq, hgs'⟩ := List.cons.inj hdrop
      have hg_val : g = gScaled5040Poly (j + 1) := by
        rw [hg_eq]; simp [gScaled5040Table]
      have hw' : w * 5040 * (r - j) = 5040 ^ (j + 1) * r.descFactorial (j + 1) := by
        rw [hw, Nat.descFactorial_succ]; ring
      rw [nScaledPolyDot, IntExpPoly.eval_merge, IntExpPoly.eval_scale, IntExpPoly.eval_mulDesc,
        hg_val, ih (j + 1) (w * 5040 * (r - j)) gs' hw' hgs'.symm, hw, List.length_cons,
        List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hshift :
          (∑ i ∈ Finset.range (min rest.length gs'.length),
              ((5040 ^ (j + 1 + i) * r.descFactorial (j + 1 + i) : ℕ) : ℤ) *
                (gScaled5040Poly (j + 1 + i + 1)).eval ℓ * (rest.getD i []).eval ℓ) =
            ∑ i ∈ Finset.range (min rest.length gs'.length),
              ((5040 ^ (j + (i + 1)) * r.descFactorial (j + (i + 1)) : ℕ) : ℤ) *
                (gScaled5040Poly (j + (i + 1) + 1)).eval ℓ * (rest.getD i []).eval ℓ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show j + 1 + i = j + (i + 1) by omega]
      rw [hshift]; ring

/-- Full specification of the reverse DP table `nScaledPolyRev n`: length `n + 1` and exact
evaluation of every entry `i ≤ n` as `nPolyScale (n - i) * commutingPermNorm ℓ (n - i)`. -/
theorem nScaledPolyRev_spec (n : ℕ) :
    (nScaledPolyRev n).length = n + 1 ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → n ≤ 21 → ∀ i ≤ n,
        (((nScaledPolyRev n).getD i []).eval ℓ : ℚ) =
          (nPolyScale (n - i) : ℚ) * commutingPermNorm ℓ (n - i) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun _ _ i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [nScaledPolyRev, nScaledPolyRevAux, nPolyScale]
  | succ r ih =>
    obtain ⟨hlen, heval⟩ := ih
    rw [nScaledPolyRev] at hlen heval ⊢
    refine ⟨by simp [nScaledPolyRevAux, hlen], fun {ℓ} hℓ hr1 i hi ↦ ?_⟩
    cases i with
    | succ j =>
      simp only [nScaledPolyRevAux, List.getD_cons_succ, Nat.succ_sub_succ]
      exact heval hℓ (by omega) j (by omega)
    | zero =>
      simp only [nScaledPolyRevAux, List.getD_cons_zero, Nat.sub_zero]
      have hdot := eval_nScaledPolyDot r 0 ℓ 1 (nScaledPolyRevAux gScaled5040Table r)
        gScaled5040Table (by simp) rfl
      have hmin : min (nScaledPolyRevAux gScaled5040Table r).length gScaled5040Table.length =
          r + 1 := by
        rw [hlen, show gScaled5040Table.length = 21 by simp [gScaled5040Table]]
        omega
      rw [hdot, hmin, Int.cast_sum]
      have hterm : ∀ j ∈ Finset.range (r + 1),
          ((((5040 ^ (0 + j) * r.descFactorial (0 + j) : ℕ) : ℤ) *
              (gScaled5040Poly (0 + j + 1)).eval ℓ *
              ((nScaledPolyRevAux gScaled5040Table r).getD j []).eval ℓ : ℤ) : ℚ) =
            ((5040 ^ (r + 1) * r.factorial : ℕ) : ℚ) *
              ((Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (j + 1) : ℚ) *
                commutingPermNorm ℓ (r - j)) := by
        intro j hj
        have hjr : j ≤ r := by rw [Finset.mem_range] at hj; omega
        have hnat :
            5040 ^ j * r.descFactorial j * 5040 * (5040 ^ (r - j) * (r - j).factorial) =
              5040 ^ (r + 1) * r.factorial := by
          calc 5040 ^ j * r.descFactorial j * 5040 * (5040 ^ (r - j) * (r - j).factorial)
              = (5040 ^ j * 5040 ^ 1 * 5040 ^ (r - j)) *
                  ((r - j).factorial * r.descFactorial j) := by rw [pow_one]; ring
            _ = 5040 ^ (r + 1) * r.factorial := by
                rw [← pow_add, ← pow_add, show j + 1 + (r - j) = r + 1 by omega,
                  Nat.factorial_mul_descFactorial hjr]
        have hnatQ :
            ((5040 ^ j * r.descFactorial j : ℕ) : ℚ) * 5040 * (nPolyScale (r - j) : ℚ) =
              ((5040 ^ (r + 1) * r.factorial : ℕ) : ℚ) := by
          rw [nPolyScale_def]; exact_mod_cast hnat
        rw [zero_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
          show ((gScaled5040Poly (j + 1)).eval ℓ : ℚ) =
              5040 * (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (j + 1) : ℚ) by
            exact_mod_cast gScaled5040Poly_eval (by omega) (by omega) hℓ,
          heval hℓ (by omega) j hjr]
        linear_combination
          (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (j + 1) : ℚ) *
            commutingPermNorm ℓ (r - j) * hnatQ
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbij :
          (∑ j ∈ Finset.range (r + 1),
              (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) (j + 1) : ℚ) *
                commutingPermNorm ℓ (r - j)) =
            ∑ k ∈ Finset.Icc 1 (r + 1),
              (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℚ) *
                commutingPermNorm ℓ (r + 1 - k) :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩)
          (fun _ _ ↦ by rw [Nat.succ_sub_succ_eq_sub])
      rw [hbij, ← mul_commutingPermNorm_eq_sum ℓ (r + 1), ← mul_assoc]
      congr 1
      rw [nPolyScale_def, Nat.factorial_succ]; push_cast; ring

/-- Exact entry extraction `(nScaledPolyRev n).getD i [] = nScaledPoly (n - i)` for `i ≤ n`. -/
theorem nScaledPolyRev_getD_eq (n i : ℕ) (hi : i ≤ n) :
    (nScaledPolyRev n).getD i [] = nScaledPoly (n - i) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [nScaledPolyRev, nScaledPolyRevAux, List.getD_cons_succ, Nat.succ_sub_succ]
      exact ih j (by omega)

/-- Exact evaluation `((nScaledPoly n).eval ℓ : ℚ) = nPolyScale n * commutingPermNorm ℓ n` for all
`n ≤ 21` and `1 ≤ ℓ`. -/
theorem nScaledPoly_eval {n ℓ : ℕ} (hn : n ≤ 21) (hℓ : 1 ≤ ℓ) :
    ((nScaledPoly n).eval ℓ : ℚ) = (nPolyScale n : ℚ) * commutingPermNorm ℓ n := by
  obtain ⟨hlen, heval⟩ := nScaledPolyRev_spec n
  have h0 := heval hℓ hn 0 (Nat.zero_le n)
  rw [nScaledPoly_def]
  cases h : nScaledPolyRev n with
  | nil => rw [h] at hlen; simp at hlen
  | cons P Ps => simpa [h] using h0

/-! ### Compressed `K = 10` Lower/Upper Envelope DP (`0 ≤ n ≤ 21`) -/

/-- Precomputed positive/negative term splits `[(g⁺_1, g⁻_1), ..., (g⁺_21, g⁻_21)]`. -/
@[expose] def gScaled5040SplitTable : List (IntExpPoly × IntExpPoly) :=
  gScaled5040Table.map fun g ↦ (IntExpPoly.posTerms g, IntExpPoly.negAbsTerms g)

/-- Single linear convolution pass accumulating compressed lower and upper polynomials. -/
@[expose] def nScaledBoundDot (r j w : ℕ) :
    List (IntExpPoly × IntExpPoly) → List (IntExpPoly × IntExpPoly) → IntExpPoly × IntExpPoly
  | [], _ | _, [] => ([], [])
  | (qLo, qHi) :: rest, (gp, gn) :: gs =>
    let tail := nScaledBoundDot r (j + 1) (w * 5040 * (r - j)) rest gs
    let loTerm := IntExpPoly.merge
      (IntExpPoly.scale (w : ℤ) (IntExpPoly.mulDesc gp qLo))
      (IntExpPoly.scale (-(w : ℤ)) (IntExpPoly.mulDesc gn qHi))
    let hiTerm := IntExpPoly.merge
      (IntExpPoly.scale (w : ℤ) (IntExpPoly.mulDesc gp qHi))
      (IntExpPoly.scale (-(w : ℤ)) (IntExpPoly.mulDesc gn qLo))
    (IntExpPoly.merge loTerm tail.1, IntExpPoly.merge hiTerm tail.2)

/-- Left-nil equation for `nScaledBoundDot`. -/
@[simp] theorem nScaledBoundDot_nil_left (r j w : ℕ) (gs : List (IntExpPoly × IntExpPoly)) :
    nScaledBoundDot r j w [] gs = ([], []) := rfl

/-- Right-nil equation for `nScaledBoundDot`. -/
@[simp] theorem nScaledBoundDot_nil_right (r j w : ℕ) (L : List (IntExpPoly × IntExpPoly)) :
    nScaledBoundDot r j w L [] = ([], []) := by cases L <;> rfl

/-- Cons equation for `nScaledBoundDot`. -/
theorem nScaledBoundDot_cons (r j w : ℕ) (qLo qHi gp gn : IntExpPoly)
    (rest gs : List (IntExpPoly × IntExpPoly)) :
    nScaledBoundDot r j w ((qLo, qHi) :: rest) ((gp, gn) :: gs) =
      (let tail := nScaledBoundDot r (j + 1) (w * 5040 * (r - j)) rest gs
       let loTerm := IntExpPoly.merge
         (IntExpPoly.scale (w : ℤ) (IntExpPoly.mulDesc gp qLo))
         (IntExpPoly.scale (-(w : ℤ)) (IntExpPoly.mulDesc gn qHi))
       let hiTerm := IntExpPoly.merge
         (IntExpPoly.scale (w : ℤ) (IntExpPoly.mulDesc gp qHi))
         (IntExpPoly.scale (-(w : ℤ)) (IntExpPoly.mulDesc gn qLo))
       (IntExpPoly.merge loTerm tail.1, IntExpPoly.merge hiTerm tail.2)) := rfl

/-- Reverse-ordered `K = 10` compressed DP table `[(Lo_n, Hi_n), ..., (Lo_0, Hi_0)]`. -/
@[expose] def nScaledBoundRevAux (gs : List (IntExpPoly × IntExpPoly)) :
    ℕ → List (IntExpPoly × IntExpPoly)
  | 0 => [([(1, 1)], [(1, 1)])]
  | r + 1 =>
    let prev := nScaledBoundRevAux gs r
    let dot := nScaledBoundDot r 0 1 prev gs
    (IntExpPoly.compressLo 10 dot.1, IntExpPoly.compressHi 10 dot.2) :: prev

/-- Successor equation for `nScaledBoundRevAux`. -/
theorem nScaledBoundRevAux_succ (gs : List (IntExpPoly × IntExpPoly)) (r : ℕ) :
    nScaledBoundRevAux gs (r + 1) =
      (let prev := nScaledBoundRevAux gs r
       let dot := nScaledBoundDot r 0 1 prev gs
       (IntExpPoly.compressLo 10 dot.1, IntExpPoly.compressHi 10 dot.2) :: prev) := rfl

/-- Reverse-ordered `K = 10` compressed DP table using `gScaled5040SplitTable`. -/
@[expose] def nScaledBoundRev (n : ℕ) : List (IntExpPoly × IntExpPoly) :=
  nScaledBoundRevAux gScaled5040SplitTable n

/-- Definitional unfolding of `nScaledBoundRev`. -/
theorem nScaledBoundRev_def (n : ℕ) :
    nScaledBoundRev n = nScaledBoundRevAux gScaled5040SplitTable n := rfl

/-- Compressed lower-envelope exponential polynomial for `nPolyScale n * commutingPermNorm ℓ n`. -/
@[expose] def nScaledBoundLo (n : ℕ) : IntExpPoly := ((nScaledBoundRev n).headD ([], [])).1

/-- Definitional unfolding of `nScaledBoundLo`. -/
theorem nScaledBoundLo_def (n : ℕ) :
    nScaledBoundLo n = ((nScaledBoundRev n).headD ([], [])).1 := rfl

/-- Compressed upper-envelope exponential polynomial for `nPolyScale n * commutingPermNorm ℓ n`. -/
@[expose] def nScaledBoundHi (n : ℕ) : IntExpPoly := ((nScaledBoundRev n).headD ([], [])).2

/-- Definitional unfolding of `nScaledBoundHi`. -/
theorem nScaledBoundHi_def (n : ℕ) :
    nScaledBoundHi n = ((nScaledBoundRev n).headD ([], [])).2 := rfl

private lemma pairwise_nScaledBoundDot (r j w : ℕ)
    (L gs : List (IntExpPoly × IntExpPoly))
    (hL : ∀ Q ∈ L, (Q.1.Pairwise fun x y ↦ y.1 < x.1) ∧ (Q.2.Pairwise fun x y ↦ y.1 < x.1))
    (hgs : ∀ g ∈ gs, (∀ p ∈ g.1, 1 ≤ p.1) ∧ (∀ p ∈ g.2, 1 ≤ p.1)) :
    ((nScaledBoundDot r j w L gs).1.Pairwise fun x y ↦ y.1 < x.1) ∧
      ((nScaledBoundDot r j w L gs).2.Pairwise fun x y ↦ y.1 < x.1) := by
  induction L generalizing j w gs with
  | nil => cases gs <;> simp [nScaledBoundDot]
  | cons Q rest ih =>
    rcases Q with ⟨qLo, qHi⟩
    cases gs with
    | nil => simp [nScaledBoundDot]
    | cons g gs' =>
      rcases g with ⟨gp, gn⟩
      have hQ := hL (qLo, qHi) List.mem_cons_self
      have hg := hgs (gp, gn) List.mem_cons_self
      have htail := ih (j + 1) (w * 5040 * (r - j)) gs'
        (fun X hX ↦ hL X (List.mem_cons_of_mem _ hX))
        (fun X hX ↦ hgs X (List.mem_cons_of_mem _ hX))
      rw [nScaledBoundDot]
      refine ⟨IntExpPoly.pairwise_merge (IntExpPoly.pairwise_merge
          (IntExpPoly.pairwise_scale _ (IntExpPoly.pairwise_mulDesc hg.1 hQ.1))
          (IntExpPoly.pairwise_scale _ (IntExpPoly.pairwise_mulDesc hg.2 hQ.2))) htail.1,
        IntExpPoly.pairwise_merge (IntExpPoly.pairwise_merge
          (IntExpPoly.pairwise_scale _ (IntExpPoly.pairwise_mulDesc hg.1 hQ.2))
          (IntExpPoly.pairwise_scale _ (IntExpPoly.pairwise_mulDesc hg.2 hQ.1))) htail.2⟩

private lemma gScaled5040SplitTable_spec :
    gScaled5040SplitTable.length = 21 ∧
      (∀ g ∈ gScaled5040SplitTable,
        ((∀ p ∈ g.1, 1 ≤ p.1) ∧ (∀ p ∈ g.2, 1 ≤ p.1)) ∧
        ((∀ p ∈ g.1, 0 ≤ p.2) ∧ (∀ p ∈ g.2, 0 ≤ p.2))) ∧
      ∀ j < 21,
        (gScaled5040SplitTable.getD j ([], [])).1 = IntExpPoly.posTerms (gScaled5040Poly (j + 1)) ∧
          (gScaled5040SplitTable.getD j ([], [])).2 =
            IntExpPoly.negAbsTerms (gScaled5040Poly (j + 1)) := by
  refine ⟨by simp [gScaled5040SplitTable, gScaled5040Table], fun g hg ↦ ?_, fun j hj ↦ ?_⟩
  · rw [gScaled5040SplitTable, List.mem_map] at hg
    obtain ⟨G, hG, rfl⟩ := hg
    rw [gScaled5040Table, List.mem_map] at hG
    obtain ⟨j, hj, rfl⟩ := hG
    have hj21 : j < 21 := List.mem_range.mp hj
    have hb := pos_bases_gScaled5040Poly (k := j + 1) (Nat.succ_pos j) hj21
    exact ⟨⟨IntExpPoly.pos_bases_posTerms hb, IntExpPoly.pos_bases_negAbsTerms hb⟩,
      ⟨IntExpPoly.posTerms_coeff_nonneg _, IntExpPoly.negAbsTerms_coeff_nonneg _⟩⟩
  · have hj' : j < gScaled5040SplitTable.length := by
      simp [gScaled5040SplitTable, gScaled5040Table, hj]
    rw [List.getD_eq_getElem _ _ hj']
    simp [gScaled5040SplitTable, gScaled5040Table]

private lemma eval_nScaledBoundDot_sandwich (r j ℓ w : ℕ)
    (L gs : List (IntExpPoly × IntExpPoly))
    (hw : w = 5040 ^ j * r.descFactorial j)
    (hgs : gScaled5040SplitTable.drop j = gs)
    (hL_len : L.length = r + 1 - j)
    (hr : r + 1 ≤ 21)
    (hL_bounds : ∀ i < L.length,
      (L.getD i ([], [])).1.eval ℓ ≤ (nScaledPoly (r - j - i)).eval ℓ ∧
        (nScaledPoly (r - j - i)).eval ℓ ≤ (L.getD i ([], [])).2.eval ℓ) :
    (nScaledBoundDot r j w L gs).1.eval ℓ ≤
        ((nScaledPolyDot r j w ((List.range (r + 1 - j)).map fun i ↦ nScaledPoly (r - j - i))
          (gScaled5040Table.drop j)).eval ℓ) ∧
      ((nScaledPolyDot r j w ((List.range (r + 1 - j)).map fun i ↦ nScaledPoly (r - j - i))
          (gScaled5040Table.drop j)).eval ℓ) ≤
        (nScaledBoundDot r j w L gs).2.eval ℓ := by
  induction L generalizing j w gs with
  | nil =>
    have hrj : r + 1 - j = 0 := by simpa using hL_len.symm
    cases gs <;> simp [nScaledBoundDot, hrj, nScaledPolyDot]
  | cons Q rest ih =>
    rcases Q with ⟨qLo, qHi⟩
    have hj_lt : j < 21 := by simp only [List.length_cons] at hL_len; omega
    have hgs_len : gScaled5040SplitTable.length = 21 := gScaled5040SplitTable_spec.1
    have hdrop_split : gScaled5040SplitTable.drop j =
        gScaled5040SplitTable[j] :: gScaled5040SplitTable.drop (j + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hgs] at hdrop_split
    cases gs with
    | nil => cases hdrop_split
    | cons g gs' =>
      rcases g with ⟨gp, gn⟩
      obtain ⟨hg_eq, hgs'⟩ := List.cons.inj hdrop_split
      have hgtab_len : gScaled5040Table.length = 21 := by simp [gScaled5040Table]
      have hdrop_tab : gScaled5040Table.drop j =
          gScaled5040Table[j] :: gScaled5040Table.drop (j + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hrange : List.range (r + 1 - j) =
          0 :: (List.range (r + 1 - (j + 1))).map (· + 1) := by
        rw [show r + 1 - j = (r + 1 - (j + 1)) + 1 by simp only [List.length_cons] at hL_len; omega,
          List.range_succ_eq_map]
      have hmap_range : ((List.range (r + 1 - j)).map fun i ↦ nScaledPoly (r - j - i)) =
          nScaledPoly (r - j) ::
            ((List.range (r + 1 - (j + 1))).map fun i ↦ nScaledPoly (r - (j + 1) - i)) := by
        rw [hrange, List.map_cons, List.map_map]; simp only [Nat.sub_zero]; congr 1
        apply List.map_congr_left; intro i _
        rw [Function.comp_apply, show r - j - (i + 1) = r - (j + 1) - i by omega]
      have hg_split : gScaled5040Table[j] = gScaled5040Poly (j + 1) := by
        simp [gScaled5040Table]
      have hgp_eq : gp = IntExpPoly.posTerms (gScaled5040Poly (j + 1)) ∧
          gn = IntExpPoly.negAbsTerms (gScaled5040Poly (j + 1)) := by
        have hgget := gScaled5040SplitTable_spec.2.2 j hj_lt
        have hj' : j < gScaled5040SplitTable.length := by omega
        rw [List.getD_eq_getElem _ _ hj'] at hgget
        exact ⟨(congrArg Prod.fst hg_eq).trans hgget.1, (congrArg Prod.snd hg_eq).trans hgget.2⟩
      have hg_nn : (∀ p ∈ gp, 0 ≤ p.2) ∧ (∀ p ∈ gn, 0 ≤ p.2) :=
        ⟨hgp_eq.1 ▸ IntExpPoly.posTerms_coeff_nonneg _,
         hgp_eq.2 ▸ IntExpPoly.negAbsTerms_coeff_nonneg _⟩
      have hw' : w * 5040 * (r - j) = 5040 ^ (j + 1) * r.descFactorial (j + 1) := by
        rw [hw, Nat.descFactorial_succ]; ring
      have ih' := ih (j + 1) (w * 5040 * (r - j)) gs' hw' hgs'.symm
        (by simp only [List.length_cons] at hL_len; omega)
        (fun i hi ↦ by
          have hb := hL_bounds (i + 1) (by simp only [List.length_cons]; omega)
          simpa [show r - j - (i + 1) = r - (j + 1) - i by omega] using hb)
      have hQ0 := hL_bounds 0 (by simp)
      simp only [List.getD_cons_zero, Nat.sub_zero] at hQ0
      have hgp0 : 0 ≤ gp.eval ℓ := IntExpPoly.eval_nonneg_of_forall_nonneg hg_nn.1 ℓ
      have hgn0 : 0 ≤ gn.eval ℓ := IntExpPoly.eval_nonneg_of_forall_nonneg hg_nn.2 ℓ
      have hg_diff : gp.eval ℓ - gn.eval ℓ = (gScaled5040Poly (j + 1)).eval ℓ := by
        rw [hgp_eq.1, hgp_eq.2, IntExpPoly.eval_posTerms_sub_negAbsTerms]
      have hw0 : (0 : ℤ) ≤ (w : ℤ) := Nat.cast_nonneg w
      have hquad1 : gp.eval ℓ * qLo.eval ℓ - gn.eval ℓ * qHi.eval ℓ ≤
          (gScaled5040Poly (j + 1)).eval ℓ * (nScaledPoly (r - j)).eval ℓ := by
        rw [← hg_diff]; nlinarith
      have hquad2 : (gScaled5040Poly (j + 1)).eval ℓ * (nScaledPoly (r - j)).eval ℓ ≤
          gp.eval ℓ * qHi.eval ℓ - gn.eval ℓ * qLo.eval ℓ := by
        rw [← hg_diff]; nlinarith
      have hw1 := mul_le_mul_of_nonneg_left hquad1 hw0
      have hw2 := mul_le_mul_of_nonneg_left hquad2 hw0
      rw [nScaledBoundDot, hdrop_tab, hmap_range, nScaledPolyDot, hg_split]
      constructor <;>
        (dsimp only; simp only [IntExpPoly.eval_merge, IntExpPoly.eval_scale,
          IntExpPoly.eval_mulDesc]; linarith)

/-- Full specification of `nScaledBoundRev n`: length `n + 1`, descending `Pairwise` invariants,
and exact lower/upper envelope soundness against `nPolyScale (n - i) * commutingPermNorm ℓ (n - i)`
for all `n ≤ 21` and `1 ≤ ℓ`. -/
theorem nScaledBoundRev_spec (n : ℕ) :
    (nScaledBoundRev n).length = n + 1 ∧
      (∀ P ∈ nScaledBoundRev n,
        (P.1.Pairwise fun x y ↦ y.1 < x.1) ∧ (P.2.Pairwise fun x y ↦ y.1 < x.1)) ∧
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → n ≤ 21 → ∀ i ≤ n,
        (((nScaledBoundRev n).getD i ([], [])).1.eval ℓ : ℚ) ≤
          (nPolyScale (n - i) : ℚ) * commutingPermNorm ℓ (n - i) ∧
        (nPolyScale (n - i) : ℚ) * commutingPermNorm ℓ (n - i) ≤
          (((nScaledBoundRev n).getD i ([], [])).2.eval ℓ : ℚ) := by
  have hgs_base := gScaled5040SplitTable_spec.2.1
  induction n with
  | zero =>
    refine ⟨rfl, fun P hP ↦ ?_, fun _ _ i hi ↦ ?_⟩
    · simp only [nScaledBoundRev, nScaledBoundRevAux, List.mem_singleton] at hP
      subst hP; exact ⟨by decide, by decide⟩
    · obtain rfl : i = 0 := by omega
      simp [nScaledBoundRev, nScaledBoundRevAux, nPolyScale]
  | succ r ih =>
    obtain ⟨hlen, hpw, heval⟩ := ih
    rw [nScaledBoundRev] at hlen hpw heval ⊢
    have hdot_pw := pairwise_nScaledBoundDot r 0 1 (nScaledBoundRevAux gScaled5040SplitTable r)
      gScaled5040SplitTable hpw (fun g hg ↦ (hgs_base g hg).1)
    refine ⟨by simp [nScaledBoundRevAux, hlen], fun P hP ↦ ?_, fun {ℓ} hℓ hr1 i hi ↦ ?_⟩
    · rcases List.mem_cons.mp hP with rfl | hm
      · exact ⟨IntExpPoly.pairwise_compressLo 10 hdot_pw.1,
          IntExpPoly.pairwise_compressHi 10 hdot_pw.2⟩
      · exact hpw P hm
    · cases i with
      | succ j =>
        simp only [nScaledBoundRevAux, List.getD_cons_succ, Nat.succ_sub_succ]
        exact heval hℓ (by omega) j (by omega)
      | zero =>
        simp only [nScaledBoundRevAux, List.getD_cons_zero, Nat.sub_zero]
        have heval_poly : ∀ j < (nScaledBoundRevAux gScaled5040SplitTable r).length,
            ((nScaledBoundRevAux gScaled5040SplitTable r).getD j ([], [])).1.eval ℓ ≤
              (nScaledPoly (r - 0 - j)).eval ℓ ∧
            (nScaledPoly (r - 0 - j)).eval ℓ ≤
              ((nScaledBoundRevAux gScaled5040SplitTable r).getD j ([], [])).2.eval ℓ := by
          intro j hj
          have hjr : j ≤ r := by rw [hlen] at hj; omega
          have hB := heval hℓ (by omega) j hjr
          rw [← nScaledPoly_eval (by omega : r - j ≤ 21) hℓ] at hB
          rw [Nat.sub_zero]
          exact ⟨by exact_mod_cast hB.1, by exact_mod_cast hB.2⟩
        have hdot_ev := eval_nScaledBoundDot_sandwich r 0 ℓ 1
          (nScaledBoundRevAux gScaled5040SplitTable r) gScaled5040SplitTable
          (by simp) rfl (by rw [hlen, Nat.sub_zero]) hr1 heval_poly
        have hrev_range : nScaledPolyRevAux gScaled5040Table r =
            (List.range (r + 1)).map fun i ↦ nScaledPoly (r - i) := by
          apply List.ext_getElem
          · change (nScaledPolyRev r).length = _
            simp [(nScaledPolyRev_spec r).1]
          · intro j hj1 hj2
            simp only [List.length_range, List.length_map] at hj2
            have hj1' : j < (nScaledPolyRev r).length := hj1
            change (nScaledPolyRev r)[j] = _
            rw [← List.getD_eq_getElem _ [] hj1', nScaledPolyRev_getD_eq r j (by omega)]
            simp
        have hdot_exact :
            (nScaledPolyDot r 0 1 ((List.range (r + 1 - 0)).map fun i ↦ nScaledPoly (r - 0 - i))
              (gScaled5040Table.drop 0)).eval ℓ = (nScaledPoly (r + 1)).eval ℓ := by
          simp only [Nat.sub_zero, List.drop_zero, ← hrev_range]; rfl
        rw [hdot_exact] at hdot_ev
        have hcompLo := (IntExpPoly.eval_compressLo_le 10 hdot_pw.1 ℓ).trans hdot_ev.1
        have hcompHi := hdot_ev.2.trans (IntExpPoly.le_eval_compressHi 10 hdot_pw.2 ℓ)
        rw [← nScaledPoly_eval hr1 hℓ]
        exact ⟨by exact_mod_cast hcompLo, by exact_mod_cast hcompHi⟩

/-- Descending `Pairwise` invariants for `nScaledBoundLo n` and `nScaledBoundHi n`. -/
theorem pairwise_nScaledBound (n : ℕ) :
    ((nScaledBoundLo n).Pairwise fun x y ↦ y.1 < x.1) ∧
      ((nScaledBoundHi n).Pairwise fun x y ↦ y.1 < x.1) := by
  obtain ⟨hlen, hpw, _⟩ := nScaledBoundRev_spec n
  rw [nScaledBoundLo, nScaledBoundHi]
  cases h : nScaledBoundRev n with
  | nil => rw [h] at hlen; simp at hlen
  | cons P Ps =>
    have hmem : P ∈ nScaledBoundRev n := by rw [h]; exact List.mem_cons_self
    simpa [h] using hpw P hmem

/-- Exact entry extraction `(nScaledBoundRev n).getD i ([], [])` for `i ≤ n`. -/
theorem nScaledBoundRev_getD_eq (n i : ℕ) (hi : i ≤ n) :
    (nScaledBoundRev n).getD i ([], []) = (nScaledBoundLo (n - i), nScaledBoundHi (n - i)) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [nScaledBoundRev, nScaledBoundRevAux, List.getD_cons_succ, Nat.succ_sub_succ]
      exact ih j (by omega)

/-- Envelope soundness of `nScaledBoundLo` and `nScaledBoundHi` for `n ≤ 21` and `1 ≤ ℓ`. -/
theorem nScaledBound_eval {n ℓ : ℕ} (hn : n ≤ 21) (hℓ : 1 ≤ ℓ) :
    ((nScaledBoundLo n).eval ℓ : ℚ) ≤ (nPolyScale n : ℚ) * commutingPermNorm ℓ n ∧
      (nPolyScale n : ℚ) * commutingPermNorm ℓ n ≤ ((nScaledBoundHi n).eval ℓ : ℚ) := by
  obtain ⟨hlen, _, heval⟩ := nScaledBoundRev_spec n
  have h0 := heval hℓ hn 0 (Nat.zero_le n)
  rw [nScaledBoundLo, nScaledBoundHi]
  cases h : nScaledBoundRev n with
  | nil => rw [h] at hlen; simp at hlen
  | cons P Ps => simpa [h] using h0

end Papers.arxiv_2403_01441
