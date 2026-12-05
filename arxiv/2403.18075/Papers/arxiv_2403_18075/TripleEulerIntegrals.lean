module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.PolylogIdentities
public import Papers.arxiv_2403_18075.RepeatedUnitSymmetricMTV

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power-Series Abel Limits and Weight-3 Alternating Euler Sum Evaluations

This module establishes the radial Abel-limit machinery and exact weight-3 alternating Euler sum
evaluations ($\zeta(\overline{1}, \overline{2})$ and $\zeta(\overline{1}, 1, \overline{1})$)
required in the proof of **Proposition 3.9** (`prop:tripSMTV`, `main.tex` lines 678--719) of
Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple
$T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210).

## Main declarations

- `eulerSum_neg_one_neg_two_val`:
  $\zeta(\overline{1}, \overline{2}) = -\frac{\pi^2}{6}\log 2 + \frac{5}{8}\zeta(3)$
- `eulerSum_neg_one_pos_one_neg_one_val`:
  $\zeta(\overline{1}, 1, \overline{1}) = \frac{1}{8}\zeta(3) - \frac{1}{6}(\log 2)^3$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Section 3):
- `lines 678--719`: Proposition 3.9 (`prop:tripSMTV`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 3: Power-Series Abel Limits and Weight-3 Alternating Euler Sums -/

section WeightThreeEulerSums

lemma multipleHarmonic_cons (n : ℕ) (x : SignedIndex) (s : List SignedIndex) :
    multipleHarmonic n (x :: s) =
      ∑ k ∈ range n,
        x.sgn ^ (k + 1) / ((k + 1 : ℝ) ^ (x.abs : ℕ)) * multipleHarmonic k s := by
  rw [multipleHarmonic_def]
  have hsigma : ∀ (a b : Fin n), a = b →
      ∀ (v₁ : {v : Fin s.length → Fin a.1 // StrictAnti v})
        (v₂ : {v : Fin s.length → Fin b.1 // StrictAnti v}),
        (∀ i, (v₁.1 i : ℕ) = (v₂.1 i : ℕ)) →
        (⟨a, v₁⟩ : Σ k : Fin n, {v : Fin s.length → Fin k.1 // StrictAnti v}) = ⟨b, v₂⟩ := by
    rintro a _ rfl v₁ v₂ hv
    exact congrArg (Sigma.mk a) (Subtype.ext (funext fun i ↦ Fin.ext (hv i)))
  let e : (Σ k : Fin n, {v : Fin s.length → Fin k.1 // StrictAnti v}) ≃
      {u : Fin (x :: s).length → Fin n // StrictAnti u} :=
    { toFun := fun ⟨k, v⟩ ↦
        ⟨Fin.cons k (fun i ↦ ⟨(v.1 i : ℕ), lt_trans (v.1 i).2 k.2⟩), by
          intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
            refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
          · exact absurd hij (lt_irrefl _)
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact Fin.mk_lt_mk.mpr (v.1 j').2
          · exact absurd hij (not_lt_of_gt (Fin.succ_pos i'))
          · simp only [Fin.cons_succ]
            exact Fin.mk_lt_mk.mpr (v.2 (Fin.succ_lt_succ_iff.mp hij))⟩
      invFun := fun u ↦
        ⟨u.1 0, ⟨fun i ↦ ⟨(u.1 i.succ : ℕ), u.2 (Fin.succ_pos i)⟩,
          fun _ _ hij ↦ Fin.mk_lt_mk.mpr (u.2 (Fin.succ_lt_succ_iff.mpr hij))⟩⟩
      left_inv := fun ⟨k, v⟩ ↦ by
        dsimp only
        refine hsigma _ _ (Fin.cons_zero (α := fun _ ↦ Fin n) _ _) _ _ fun i ↦ ?_
        simp only [Fin.cons_succ]
      right_inv := fun u ↦ Subtype.ext (funext fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Fin.cons_zero]
        · simp [Fin.cons_succ]) }
  rw [← e.sum_comp, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ x.sgn ^ (k + 1) / ((k + 1 : ℝ) ^ (x.abs : ℕ)) * multipleHarmonic k s)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multipleHarmonic_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  erw [Fin.prod_univ_succ]
  simp [e]

lemma tendsto_multipleHarmonic_of_admissible {s : List SignedIndex}
    (hs : ∀ hne : s ≠ [], s.head hne ≠ .pos 1) :
    Tendsto (fun n ↦ multipleHarmonic n s) atTop (𝓝 (eulerSum s)) := by
  have hlen : (s.map fun x ↦ (x.abs : ℕ)).length = (s.map fun x ↦ (x.sgn : ℂ)).length := by simp
  have hk : ∀ c ∈ (s.map fun x ↦ (x.abs : ℕ)), 1 ≤ c := by
    intro c hc; rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact x.one_le_abs
  have hx : ∀ z ∈ (s.map fun x ↦ (x.sgn : ℂ)), ‖z‖ ≤ 1 := by
    intro z hz; rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    cases x <;> simp
  have hadm : (s.map fun x ↦ (x.abs : ℕ)).head? ≠ some 1 ∨
      (s.map fun x ↦ (x.sgn : ℂ)).head? ≠ some 1 := by
    cases s with
    | nil => left; simp
    | cons x xs =>
      cases x with
      | neg a =>
        right; simp; norm_num
      | pos a =>
        left
        have ha1 : (a : ℕ) ≠ 1 := fun h ↦ by
          have ha : a = 1 := Subtype.ext h
          exact hs (List.cons_ne_nil _ _) (by simp [ha])
        simp [ha1]
  have hC := tendsto_mvHarmonicSum_of_norm_le_one hlen hk hx hadm
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have hcast : ∀ n : ℕ,
      (mvHarmonicSum n (s.map fun x ↦ (x.abs : ℕ)) (s.map fun x ↦ (x.sgn : ℂ))).re =
        multipleHarmonic n s := by
    intro n
    rw [mvHarmonicSum_eq_sum_strictAnti hlen, multipleHarmonic_def, Complex.re_sum]
    have hlen' : (s.map fun x ↦ (x.abs : ℕ)).length = s.length := by simp
    let e : {k : Fin (s.map fun x ↦ (x.abs : ℕ)).length → Fin n // StrictAnti k} ≃
        {k : Fin s.length → Fin n // StrictAnti k} :=
      { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen'.symm), fun _ _ hij ↦ k.2 hij⟩
        invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen'), fun _ _ hij ↦ k.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod :
        (∏ i : Fin (s.map fun x ↦ (x.abs : ℕ)).length,
          (s.map fun x ↦ (x.sgn : ℂ))[i.cast hlen] ^ ((k.1 i : ℕ) + 1) /
            (((k.1 i : ℕ) + 1 : ℂ) ^ (s.map fun x ↦ (x.abs : ℕ))[i])) =
        ((∏ i : Fin s.length,
          s[i].sgn ^ ((k.1 (i.cast hlen'.symm) : ℕ) + 1) /
            (((k.1 (i.cast hlen'.symm) : ℕ) + 1 : ℝ) ^ (s[i].abs : ℕ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← (finCongr hlen').prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [finCongr_apply]
    rw [hprod, Complex.ofReal_re]
    rfl
  have hreal : Tendsto (fun n ↦ multipleHarmonic n s) atTop
      (𝓝 (mvPolylog (s.map fun x ↦ (x.abs : ℕ)) (s.map fun x ↦ (x.sgn : ℂ))).re) :=
    hre.congr fun n ↦ hcast n
  rwa [eulerSum_def, hreal.limUnder_eq]

private lemma summable_nat_mul_pow_of_nonneg_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm

private lemma powerSeries_succ_props {c : ℕ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, |c m| ≤ C)
    (hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, c m) atTop (𝓝 L)) :
    ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ (m + 1)) (Ico 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ ∑' m : ℕ, c m * z ^ (m + 1))
        (∑' m : ℕ, (m + 1 : ℝ) * c m * x ^ m) x) ∧
    Tendsto (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ (m + 1)) (𝓝[<] 1) (𝓝 L) := by
  have hderiv_ball : ∀ (r : ℝ), 0 < r → r < 1 →
      ∀ x ∈ Ioo (-r) r,
        HasDerivAt (fun z : ℝ ↦ ∑' m : ℕ, c m * z ^ (m + 1))
          (∑' m : ℕ, (m + 1 : ℝ) * c m * x ^ m) x := by
    intro r hr0 hr1 x hx
    let u : ℕ → ℝ := fun m ↦ ((m + 1 : ℝ) * C) * r ^ m
    have hu : Summable u := by
      have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr0.le hr1
      have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) :=
        summable_nat_mul_pow_of_nonneg_lt_one hr0.le hr1
      have heq : u = fun m : ℕ ↦ C * ((m : ℝ) * r ^ m) + C * r ^ m := by
        funext m; dsimp only [u]; ring
      rw [heq]
      exact (h1.mul_left C).add (hgeom.mul_left C)
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ)
      (g := fun m z ↦ c m * z ^ (m + 1)) (g' := fun m z ↦ (m + 1 : ℝ) * c m * z ^ m)
      hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
      (fun m y _ ↦ ?_) (fun m y hy ↦ ?_) ⟨neg_lt_zero.mpr hr0, hr0⟩ ?_ hx
    · refine (((hasDerivAt_pow (m + 1) y).const_mul (c m)).congr_deriv ?_)
      push_cast; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1),
        abs_pow]
      have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound m) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hyr m) (by positivity) (by positivity)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact summable_zero
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ ∑' m : ℕ, c m * z ^ (m + 1))
        (∑' m : ℕ, (m + 1 : ℝ) * c m * x ^ m) x := by
    intro x hx
    exact hderiv_ball ((x + 1) / 2) (by linarith [hx.1]) (by linarith [hx.2]) x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ (m + 1)) (Ico 0 1) := by
    intro x hx
    have hd := hderiv_ball ((x + 1) / 2) (by linarith [hx.1]) (by linarith [hx.2]) x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hd.continuousAt.continuousWithinAt
  have habel : Tendsto (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ (m + 1)) (𝓝[<] 1) (𝓝 L) := by
    let f : ℕ → ℝ := Nat.rec 0 (fun m _ ↦ c m)
    have hflim : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, f i) atTop (𝓝 L) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have heq : (fun N : ℕ ↦ ∑ i ∈ range (N + 1), f i) = (fun N : ℕ ↦ ∑ m ∈ range N, c m) := by
        funext N
        rw [Finset.sum_range_succ']
        simp [f]
      rw [heq]
      exact hlim
    have hab := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hflim
    refine hab.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hsum_c : Summable (fun m : ℕ ↦ c m * x ^ (m + 1)) := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hx.1.le hx.2).mul_left C)
        fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
      calc |c m| * x ^ (m + 1) ≤ C * x ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg hx.1.le _)
        _ ≤ C * x ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.le_succ m)) hC
    have hsum_f : Summable (fun n : ℕ ↦ f n * x ^ n) := by
      rw [← summable_nat_add_iff 1]
      simpa [f] using hsum_c
    rw [hsum_f.tsum_eq_zero_add]
    simp [f]
  exact ⟨hcont, hderiv, habel⟩

private lemma multipleHarmonic_neg_two_abs_le (m : ℕ) :
    |multipleHarmonic m [.neg 2]| ≤ (m : ℝ) := by
  rw [multipleHarmonic_singleton]
  simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat]
  calc |∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)|
      ≤ ∑ k ∈ range m, |(-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        (by positivity)
    _ = (m : ℝ) := by simp

private lemma multipleHarmonic_pos_one_neg_one_abs_le (m : ℕ) :
    |multipleHarmonic m [.pos 1, .neg 1]| ≤ (m : ℝ) := by
  have h1 : ∀ k : ℕ, |multipleHarmonic k [.neg 1]| ≤ (k : ℝ) := by
    intro k
    rw [multipleHarmonic_singleton]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
    calc |∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)|
        ≤ ∑ j ∈ range k, |(-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      _ = (k : ℝ) := by simp
  rw [multipleHarmonic_cons]
  simp only [SignedIndex.pos_sgn, SignedIndex.pos_abs, PNat.val_ofNat, pow_one]
  calc |∑ k ∈ range m, (1 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * multipleHarmonic k [.neg 1]|
      ≤ ∑ k ∈ range m,
          |(1 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * multipleHarmonic k [.neg 1]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, abs_div, abs_pow, abs_one, one_pow, abs_of_pos (by positivity),
        one_div_mul_eq_div, div_le_one (by positivity)]
      exact (h1 k).trans (by linarith)
    _ = (m : ℝ) := by simp

/-- $\zeta(\overline{1}, \overline{2}) = -\frac{\pi^2}{6}\log 2 + \frac{5}{8}\zeta(3)$. -/
theorem eulerSum_neg_one_neg_two_val :
    eulerSum [.neg 1, .neg 2] =
      -(Real.pi ^ 2 / 6) * Real.log 2 + (5 / 8 : ℝ) * multipleZeta [3] := by
  let c : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) * multipleHarmonic m [.neg 2]
  have hbound : ∀ m : ℕ, |c m| ≤ 1 := by
    intro m
    dsimp only [c]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      one_div_mul_eq_div, div_le_one (by positivity)]
    exact (multipleHarmonic_neg_two_abs_le m).trans (by linarith)
  have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, c m) atTop
      (𝓝 (eulerSum [.neg 1, .neg 2])) := by
    have h := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 2]) (by simp)
    have hstep : ∀ N : ℕ, multipleHarmonic N [.neg 1, .neg 2] = ∑ m ∈ range N, c m := by
      intro N
      rw [multipleHarmonic_cons]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [c]
    simpa only [hstep] using h
  obtain ⟨hF_cont, hF_deriv, hF_abel⟩ := powerSeries_succ_props zero_le_one hbound hlim
  let F : ℝ → ℝ := fun x ↦ ∑' m : ℕ, c m * x ^ (m + 1)
  have hF_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (-polylog 2 x / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd := hF_deriv x hx
    refine hd.congr_deriv ?_
    have hsum1 :
        Summable (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.neg 2] * x ^ m) := by
      refine Summable.of_norm_bounded
        ((summable_nat_mul_pow_of_nonneg_lt_one hx.1.le hx.2).add
          (summable_geometric_of_lt_one hx.1.le hx.2))
        fun m ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hx.1]
      have hm := multipleHarmonic_neg_two_abs_le m
      calc |multipleHarmonic m [.neg 2]| * x ^ m ≤ (m : ℝ) * x ^ m :=
            mul_le_mul_of_nonneg_right hm (pow_nonneg hx.1.le m)
        _ ≤ (m : ℝ) * x ^ m + x ^ m := le_add_of_nonneg_right (pow_nonneg hx.1.le m)
    have hsum1_shift : Summable
        (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 2) * multipleHarmonic (k + 1) [.neg 2] * x ^ (k + 1)) := by
      simpa [add_assoc] using (summable_nat_add_iff 1).mpr hsum1
    have hshift :
        (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.neg 2] * x ^ m) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * multipleHarmonic (k + 1) [.neg 2] * x ^ (k + 1) := by
      rw [hsum1.tsum_eq_zero_add]
      simp [multipleHarmonic_def]
    have hterm_simp : ∀ m : ℕ, (m + 1 : ℝ) * c m * x ^ m =
        (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.neg 2] * x ^ m := by
      intro m; dsimp only [c]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    simp_rw [hterm_simp]
    have hcomb :
        (1 + x) * (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.neg 2] * x ^ m) =
        -polylog 2 x := by
      rw [one_add_mul]
      nth_rw 1 [hshift]
      rw [← tsum_mul_left, ← hsum1_shift.tsum_add (hsum1.mul_left x)]
      rw [polylog_def, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      have hstep : multipleHarmonic (k + 1) [.neg 2] =
          multipleHarmonic k [.neg 2] + (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
        rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
      rw [hstep]
      have hpow : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [← pow_add, show k + 2 + (k + 1) = 2 * (k + 1) + 1 by ring, pow_succ,
          (even_two_mul (k + 1)).neg_pow]; norm_num
      calc (-1 : ℝ) ^ (k + 2) *
            (multipleHarmonic k [.neg 2] + (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) *
            x ^ (k + 1) +
          x * ((-1 : ℝ) ^ (k + 1) * multipleHarmonic k [.neg 2] * x ^ k)
          = ((-1 : ℝ) ^ (k + 2) + (-1 : ℝ) ^ (k + 1)) * multipleHarmonic k [.neg 2] * x ^ (k + 1) +
              ((-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 1)) * (x ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) := by
            ring
        _ = -(x ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) := by
            rw [hpow, pow_succ' (-1 : ℝ) (k + 1)]; ring
    rw [eq_div_iff h1x.ne', mul_comm]
    exact hcomb
  let P : ℝ → ℝ := fun x ↦ F x + Real.log (1 + x) * polylog 2 x
  have hP_cont : ContinuousOn P (Ico 0 1) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Ico 0 1) :=
      ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id)
        fun x hx ↦ by linarith [hx.1]
    have hc2 : ContinuousOn (polylog 2) (Ico 0 1) :=
      (continuousOn_polylog_of_two_le le_rfl).mono
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hF_cont.add (hc1.mul hc2)
  have hP_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt P (-Real.log (1 + x) * Real.log (1 - x) / x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd1 := hF_ode x hx
    have hd2 := (((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x.ne').mul
      (hasDerivAt_polylog_two hx.1.ne' (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩))
    refine (hd1.add hd2).congr_deriv ?_
    field_simp [hx.1.ne', h1x.ne']; ring
  have hP_lim : Tendsto P (𝓝[<] 1)
      (𝓝 (eulerSum [.neg 1, .neg 2] + Real.log 2 * (Real.pi ^ 2 / 6))) := by
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 1 :=
      ContinuousAt.comp (f := fun x : ℝ ↦ 1 + x) (Real.continuousAt_log (by norm_num)) (by fun_prop)
    have hli : ContinuousWithinAt (polylog 2) (Icc (-1) 1) 1 :=
      continuousOn_polylog_of_two_le le_rfl 1 (by norm_num)
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
      have ht := hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at ht
      exact ht
    have h2 : Tendsto (polylog 2) (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 6)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0 : ℝ) < 1)]
      simpa [polylog_two_one] using hli.tendsto.mono_left
        (nhdsWithin_mono (1 : ℝ) (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩ :
          Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1) 1))
    exact hF_abel.add (h1.mul h2)
  have hftc := integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hP_cont hP_deriv hP_lim
    (fun x hx ↦ by
      have h1 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
      have h2 : 0 ≤ -Real.log (1 - x) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))
      have hx0 : 0 ≤ x := hx.1.le
      rw [show -Real.log (1 + x) * Real.log (1 - x) / x =
          Real.log (1 + x) * (-Real.log (1 - x)) / x by ring]
      exact div_nonneg (mul_nonneg h1 h2) hx0)
  have hP0 : P 0 = 0 := by simp [P, F, polylog_def]
  rw [hP0, sub_zero] at hftc
  have hint_neg :
      (∫ x in Ioo (0 : ℝ) 1, -Real.log (1 + x) * Real.log (1 - x) / x) =
        (5 / 8 : ℝ) * multipleZeta [3] := by
    have heq : (fun x : ℝ ↦ -Real.log (1 + x) * Real.log (1 - x) / x) =
        fun x : ℝ ↦ -(Real.log (1 + x) * Real.log (1 - x) / x) := by funext x; ring
    rw [heq, integral_neg, integral_Ioo_log_one_add_mul_log_one_sub_div_self]
    ring
  rw [hint_neg] at hftc
  linarith

/-- $\zeta(\overline{1}, 1, \overline{1}) = \frac{1}{8}\zeta(3) - \frac{1}{6}(\log 2)^3$. -/
theorem eulerSum_neg_one_pos_one_neg_one_val :
    eulerSum [.neg 1, .pos 1, .neg 1] =
      (1 / 8 : ℝ) * multipleZeta [3] - (1 / 6 : ℝ) * (Real.log 2) ^ 3 := by
  let c : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) * multipleHarmonic m [.pos 1, .neg 1]
  have hbound : ∀ m : ℕ, |c m| ≤ 1 := by
    intro m
    dsimp only [c]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      one_div_mul_eq_div, div_le_one (by positivity)]
    exact (multipleHarmonic_pos_one_neg_one_abs_le m).trans (by linarith)
  have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ range N, c m) atTop
      (𝓝 (eulerSum [.neg 1, .pos 1, .neg 1])) := by
    have h := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .pos 1, .neg 1]) (by simp)
    have hstep : ∀ N : ℕ,
        multipleHarmonic N [.neg 1, .pos 1, .neg 1] = ∑ m ∈ range N, c m := by
      intro N
      rw [multipleHarmonic_cons]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [c]
    simpa only [hstep] using h
  obtain ⟨hG_cont, hG_deriv, hG_abel⟩ := powerSeries_succ_props zero_le_one hbound hlim
  let G : ℝ → ℝ := fun x ↦ ∑' m : ℕ, c m * x ^ (m + 1)
  let d : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (k + 1 : ℝ) * multipleHarmonic k [.neg 1]
  have hd_bound : ∀ k : ℕ, |d k| ≤ 1 := by
    intro k
    dsimp only [d]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      one_div_mul_eq_div, div_le_one (by positivity)]
    rw [multipleHarmonic_singleton]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
    calc |∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)|
        ≤ ∑ j ∈ range k, |(-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      _ = (k : ℝ) := by simp
      _ ≤ (k : ℝ) + 1 := by linarith
  have hd_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, d k) atTop
      (𝓝 (-eulerSum [.neg 1, .neg 1])) := by
    have h := (tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1]) (by simp)).neg
    have heq : (fun n : ℕ ↦ -multipleHarmonic n [.neg 1, .neg 1]) =
        fun N : ℕ ↦ ∑ k ∈ range N, d k := by
      funext N
      rw [multipleHarmonic_cons, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [d]
      simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one,
        pow_succ' (-1 : ℝ) k]
      ring
    rwa [heq] at h
  obtain ⟨hh_cont, hh_deriv, hh_abel⟩ := powerSeries_succ_props zero_le_one hd_bound hd_lim
  let h : ℝ → ℝ := fun x ↦ ∑' k : ℕ, d k * x ^ (k + 1)
  have hh_ode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-Real.log (1 - x) / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd := hh_deriv x hx
    refine hd.congr_deriv ?_
    have hsum1 : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * multipleHarmonic k [.neg 1] * x ^ k) := by
      refine Summable.of_norm_bounded
        ((summable_nat_mul_pow_of_nonneg_lt_one hx.1.le hx.2).add
          (summable_geometric_of_lt_one hx.1.le hx.2))
        fun k ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hx.1]
      have hk : |multipleHarmonic k [.neg 1]| ≤ (k : ℝ) := by
        rw [multipleHarmonic_singleton]
        simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
        calc |∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)|
            ≤ ∑ j ∈ range k, |(-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ range k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
              exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
          _ = (k : ℝ) := by simp
      calc |multipleHarmonic k [.neg 1]| * x ^ k ≤ (k : ℝ) * x ^ k :=
            mul_le_mul_of_nonneg_right hk (pow_nonneg hx.1.le k)
        _ ≤ (k : ℝ) * x ^ k + x ^ k := le_add_of_nonneg_right (pow_nonneg hx.1.le k)
    have hsum1_shift : Summable
        (fun j : ℕ ↦ (-1 : ℝ) ^ (j + 1) * multipleHarmonic (j + 1) [.neg 1] * x ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr hsum1
    have hshift :
        (∑' k : ℕ, (-1 : ℝ) ^ k * multipleHarmonic k [.neg 1] * x ^ k) =
        ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) * multipleHarmonic (j + 1) [.neg 1] * x ^ (j + 1) := by
      rw [hsum1.tsum_eq_zero_add]
      simp [multipleHarmonic_def]
    have hterm_simp : ∀ k : ℕ, (k + 1 : ℝ) * d k * x ^ k =
        (-1 : ℝ) ^ k * multipleHarmonic k [.neg 1] * x ^ k := by
      intro k; dsimp only [d]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    simp_rw [hterm_simp]
    have hcomb :
        (1 + x) * (∑' k : ℕ, (-1 : ℝ) ^ k * multipleHarmonic k [.neg 1] * x ^ k) =
        -Real.log (1 - x) := by
      rw [one_add_mul]
      nth_rw 1 [hshift]
      rw [← tsum_mul_left, ← hsum1_shift.tsum_add (hsum1.mul_left x)]
      have hlog_ser := Real.hasSum_pow_div_log_of_abs_lt_one
        (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
      rw [← hlog_ser.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      have hstep : multipleHarmonic (j + 1) [.neg 1] =
          multipleHarmonic j [.neg 1] + (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ) := by
        rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
      rw [hstep]
      have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul (j + 1)).neg_pow, one_pow]
      calc (-1 : ℝ) ^ (j + 1) * (multipleHarmonic j [.neg 1] + (-1 : ℝ) ^ (j + 1) / (j + 1 : ℝ)) *
            x ^ (j + 1) +
          x * ((-1 : ℝ) ^ j * multipleHarmonic j [.neg 1] * x ^ j)
          = ((-1 : ℝ) ^ (j + 1) + (-1 : ℝ) ^ j) * multipleHarmonic j [.neg 1] * x ^ (j + 1) +
              ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1)) * (x ^ (j + 1) / (j + 1 : ℝ)) := by
            ring
        _ = x ^ (j + 1) / (j + 1 : ℝ) := by
            rw [hpow, pow_succ' (-1 : ℝ) j]; ring
    rw [eq_div_iff h1x.ne', mul_comm]
    exact hcomb
  have hG_ode : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (h x / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd := hG_deriv x hx
    refine hd.congr_deriv ?_
    have hsum1 :
        Summable
          (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.pos 1, .neg 1] * x ^ m) := by
      refine Summable.of_norm_bounded
        ((summable_nat_mul_pow_of_nonneg_lt_one hx.1.le hx.2).add
          (summable_geometric_of_lt_one hx.1.le hx.2))
        fun m ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hx.1]
      calc |multipleHarmonic m [.pos 1, .neg 1]| * x ^ m ≤ (m : ℝ) * x ^ m :=
            mul_le_mul_of_nonneg_right (multipleHarmonic_pos_one_neg_one_abs_le m)
              (pow_nonneg hx.1.le m)
        _ ≤ (m : ℝ) * x ^ m + x ^ m := le_add_of_nonneg_right (pow_nonneg hx.1.le m)
    have hsum1_shift : Summable
        (fun k : ℕ ↦
          (-1 : ℝ) ^ (k + 2) * multipleHarmonic (k + 1) [.pos 1, .neg 1] * x ^ (k + 1)) := by
      simpa [add_assoc] using (summable_nat_add_iff 1).mpr hsum1
    have hshift :
        (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.pos 1, .neg 1] * x ^ m) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 2) * multipleHarmonic (k + 1) [.pos 1, .neg 1] * x ^ (k + 1) := by
      rw [hsum1.tsum_eq_zero_add]
      simp [multipleHarmonic_def]
    have hterm_simp : ∀ m : ℕ, (m + 1 : ℝ) * c m * x ^ m =
        (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.pos 1, .neg 1] * x ^ m := by
      intro m; dsimp only [c]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    simp_rw [hterm_simp]
    have hcomb :
        (1 + x) * (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * multipleHarmonic m [.pos 1, .neg 1] * x ^ m) =
        h x := by
      rw [one_add_mul]
      nth_rw 1 [hshift]
      rw [← tsum_mul_left, ← hsum1_shift.tsum_add (hsum1.mul_left x)]
      dsimp only [h]
      refine tsum_congr fun k ↦ ?_
      have hstep : multipleHarmonic (k + 1) [.pos 1, .neg 1] =
          multipleHarmonic k [.pos 1, .neg 1] +
            (1 / (k + 1 : ℝ)) * multipleHarmonic k [.neg 1] := by
        rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
      rw [hstep]
      dsimp only [d]
      calc (-1 : ℝ) ^ (k + 2) *
            (multipleHarmonic k [.pos 1, .neg 1] +
              (1 / (k + 1 : ℝ)) * multipleHarmonic k [.neg 1]) *
            x ^ (k + 1) +
          x * ((-1 : ℝ) ^ (k + 1) * multipleHarmonic k [.pos 1, .neg 1] * x ^ k)
          = ((-1 : ℝ) ^ (k + 2) + (-1 : ℝ) ^ (k + 1)) * multipleHarmonic k [.pos 1, .neg 1] *
              x ^ (k + 1) +
            ((-1 : ℝ) ^ k / (k + 1 : ℝ) * multipleHarmonic k [.neg 1]) * x ^ (k + 1) := by
            rw [pow_succ' (-1 : ℝ) (k + 1), pow_succ' (-1 : ℝ) k]; ring
        _ = ((-1 : ℝ) ^ k / (k + 1 : ℝ) * multipleHarmonic k [.neg 1]) * x ^ (k + 1) := by
            rw [pow_succ' (-1 : ℝ) (k + 1)]; ring
    rw [eq_div_iff h1x.ne', mul_comm]
    exact hcomb
  let R : ℝ → ℝ := fun x ↦ Real.log (1 + x) * h x - G x
  have hR_cont : ContinuousOn R (Ico 0 1) :=
    ((ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id)
      fun x hx ↦ by change 1 + x ≠ 0; linarith [hx.1]).mul hh_cont).sub hG_cont
  have hR_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt R (-Real.log (1 + x) * Real.log (1 - x) / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd1 := (((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x.ne').mul (hh_ode x hx)
    refine (hd1.sub (hG_ode x hx)).congr_deriv ?_
    field_simp [h1x.ne']; ring
  have hR_lim : Tendsto R (𝓝[<] 1)
      (𝓝 (Real.log 2 * (-eulerSum [.neg 1, .neg 1]) - eulerSum [.neg 1, .pos 1, .neg 1])) := by
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 1 :=
      ContinuousAt.comp (f := fun x : ℝ ↦ 1 + x) (Real.continuousAt_log (by norm_num)) (by fun_prop)
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
      have ht := hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at ht
      exact ht
    exact (h1.mul hh_abel).sub hG_abel
  have hftc := integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hR_cont hR_deriv hR_lim
    (fun x hx ↦ by
      have h1 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
      have h2 : 0 ≤ -Real.log (1 - x) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))
      have hden : 0 ≤ 1 + x := by linarith [hx.1]
      rw [show -Real.log (1 + x) * Real.log (1 - x) / (1 + x) =
          Real.log (1 + x) * (-Real.log (1 - x)) / (1 + x) by ring]
      exact div_nonneg (mul_nonneg h1 h2) hden)
  have hR0 : R 0 = 0 := by simp [R, h, G]
  rw [hR0, sub_zero] at hftc
  have himg : (fun y : ℝ ↦ 2 * y - 1) '' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo 0 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hx⟩ ↦ hx ▸ ⟨by linarith, by linarith⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨(1 + x) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hd_sub : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ 2 * t - 1) (2 : ℝ) (Ioo (1 / 2) 1) y :=
    fun y _ ↦
      ((((hasDerivAt_id' y).const_mul 2).sub_const 1).congr_deriv
        (g' := (2 : ℝ)) (by ring)).hasDerivWithinAt
  have hinj_sub : InjOn (fun t : ℝ ↦ 2 * t - 1) (Ioo (1 / 2) 1) := fun _ _ _ _ h ↦ by linarith
  have hcongr_sub : EqOn
      (fun y : ℝ ↦ |(2 : ℝ)| •
        (-Real.log (1 + (2 * y - 1)) * Real.log (1 - (2 * y - 1)) / (1 + (2 * y - 1))))
      (fun y : ℝ ↦ -((Real.log 2) ^ 2 / y) - Real.log 2 * (Real.log y / y) -
        Real.log 2 * (Real.log (1 - y) / y) - Real.log y * Real.log (1 - y) / y)
      (Ioo (1 / 2) 1) := by
    intro y hy
    dsimp only
    have hy0 : 0 < y := by linarith [hy.1]
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have h1p : 1 + (2 * y - 1) = 2 * y := by ring
    have h1m : 1 - (2 * y - 1) = 2 * (1 - y) := by ring
    rw [h1p, h1m, Real.log_mul (by norm_num) hy0.ne', Real.log_mul (by norm_num) h1y.ne']
    simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hy0.ne']; ring
  have hi_a : IntegrableOn (fun y : ℝ ↦ (Real.log 2) ^ 2 / y) (Ioo (1 / 2) 1) := by
    refine ContinuousOn.integrableOn_Icc (fun y hy ↦ ?_) |>.mono_set Ioo_subset_Icc_self
    have hy0 : 0 < y := by linarith [hy.1]
    exact (continuousAt_const.div continuousAt_id hy0.ne').continuousWithinAt
  have hi_b : IntegrableOn (fun y : ℝ ↦ Real.log 2 * (Real.log y / y)) (Ioo (1 / 2) 1) := by
    refine ContinuousOn.integrableOn_Icc (fun y hy ↦ ?_) |>.mono_set Ioo_subset_Icc_self
    have hy0 : 0 < y := by linarith [hy.1]
    exact (continuousAt_const.mul ((ContinuousAt.log continuousAt_id hy0.ne').div
      continuousAt_id hy0.ne')).continuousWithinAt
  have hdiv : IntegrableOn (fun y : ℝ ↦ Real.log (1 - y) / y) (Ioo (1 / 2) 1) := by
    have hlog1 : IntegrableOn (fun y : ℝ ↦ Real.log (1 - y)) (Ioo (1 / 2) 1) := by
      have himg' : (fun x : ℝ ↦ 1 - x) '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (1 / 2) 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Ioo]
        exact ⟨fun ⟨x, ⟨hx0, hx1⟩, hy⟩ ↦ hy ▸ ⟨by linarith, by linarith⟩,
          fun ⟨hy1, hy2⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hd' : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
          HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) (Ioo 0 (1 / 2)) x :=
        fun x _ ↦
          (((hasDerivAt_id' x).const_sub (1 : ℝ)).congr_deriv
            (g' := (-1 : ℝ)) (by ring)).hasDerivWithinAt
      rw [← himg', integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hd' (fun _ _ _ _ h ↦ by linarith)]
      have hlog01 : IntegrableOn Real.log (Ioo (0 : ℝ) 1) := by
        have himg_w : (fun w : ℝ ↦ Real.exp (-w)) '' Ioi (0 : ℝ) = Set.Ioo 0 1 := by
          ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
            fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
              by rw [neg_neg, Real.exp_log h0]⟩⟩
        have hd_w : ∀ w ∈ Ioi (0 : ℝ),
            HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) (Ioi 0) w :=
          fun w _ ↦ (((hasDerivAt_neg w).exp).congr_deriv
            (g' := -Real.exp (-w)) (by ring)).hasDerivWithinAt
        have hneg : IntegrableOn (fun t : ℝ ↦ -Real.log t) (Set.Ioo 0 1) := by
          rw [← himg_w, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
            hd_w (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
          have hgam : IntegrableOn (fun w : ℝ ↦ Real.exp (-w) * w ^ (1 : ℝ)) (Ioi 0) := by
            simpa only [add_sub_cancel_right] using
              Real.GammaIntegral_convergent (s := (1 : ℝ) + 1) (by positivity)
          refine hgam.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
          simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-w)), Real.log_exp, neg_neg,
            Real.rpow_one]
        simpa using hneg.neg
      refine (hlog01.mono_set (Ioo_subset_Ioo_right (by norm_num))).congr_fun
        (fun x _ ↦ ?_) measurableSet_Ioo
      simp [smul_eq_mul]
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.log (1 - y) / y)
        (volume.restrict (Ioo (1 / 2) 1)) :=
      ContinuousOn.aestronglyMeasurable (fun y hy ↦ by
        have hy0 : 0 < y := by linarith [hy.1]
        have h1y : 0 < 1 - y := sub_pos.mpr hy.2
        exact ((ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x)
          (Real.continuousAt_log h1y.ne') (by fun_prop)).div
          continuousAt_id hy0.ne').continuousWithinAt) measurableSet_Ioo
    refine (hlog1.const_mul 2).mono hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    have hy0 : 0 < y := by linarith [hy.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    nlinarith [abs_nonneg (Real.log (1 - y)), hy.1]
  have hi_c : IntegrableOn (fun y : ℝ ↦ Real.log 2 * (Real.log (1 - y) / y)) (Ioo (1 / 2) 1) :=
    hdiv.const_mul (Real.log 2)
  have hi_d : IntegrableOn (fun y : ℝ ↦ Real.log y * Real.log (1 - y) / y) (Ioo (1 / 2) 1) := by
    have hmeas_d : AEStronglyMeasurable (fun y : ℝ ↦ Real.log y * Real.log (1 - y) / y)
        (volume.restrict (Ioo (1 / 2) 1)) :=
      ContinuousOn.aestronglyMeasurable (fun y hy ↦ by
        have hy0 : 0 < y := by linarith [hy.1]
        have h1y : 0 < 1 - y := sub_pos.mpr hy.2
        exact (((ContinuousAt.log continuousAt_id hy0.ne').mul
          (ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x)
            (Real.continuousAt_log h1y.ne') (by fun_prop))).div
          continuousAt_id hy0.ne').continuousWithinAt) measurableSet_Ioo
    refine Integrable.mono hdiv hmeas_d (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    have hy0 : 0 < y := by linarith [hy.1]
    have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy.2.le
    have hlog_le : |Real.log y| ≤ 1 := by
      rw [abs_of_nonpos hlog_neg]
      have hli := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy0)
      rw [one_div, Real.log_inv] at hli
      have hinv : y⁻¹ - 1 ≤ 1 := by
        rw [← one_div, div_sub_one hy0.ne', div_le_iff₀ hy0]; linarith [hy.1]
      linarith
    have heq_y : Real.log y * Real.log (1 - y) / y = Real.log y * (Real.log (1 - y) / y) := by ring
    rw [heq_y, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hlog_le
  have hint_a : (∫ y in Ioo (1 / 2 : ℝ) 1, (Real.log 2) ^ 2 / y) = (Real.log 2) ^ 3 := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (Real.log 2) ^ 2 * Real.log y) (Icc (1 / 2) 1) :=
      fun y hy ↦ (continuousAt_const.mul (ContinuousAt.log continuousAt_id
        (by linarith [hy.1] : y ≠ 0))).continuousWithinAt
    have hd : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (Real.log 2) ^ 2 * Real.log t) ((Real.log 2) ^ 2 / y) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      refine (((hasDerivAt_id' y).log hy0).const_mul ((Real.log 2) ^ 2)).congr_deriv ?_
      ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hcont hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi_a)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.log_one,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one] at h1
    rw [h1]; ring
  have hint_b : (∫ y in Ioo (1 / 2 : ℝ) 1, Real.log 2 * (Real.log y / y)) =
      -(1 / 2 : ℝ) * (Real.log 2) ^ 3 := by
    have hcont : ContinuousOn (fun y : ℝ ↦ Real.log 2 * ((Real.log y) ^ 2 / 2)) (Icc (1 / 2) 1) :=
      fun y hy ↦ (continuousAt_const.mul (((ContinuousAt.log continuousAt_id
        (by linarith [hy.1] : y ≠ 0)).pow 2).div_const 2)).continuousWithinAt
    have hd : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log 2 * ((Real.log t) ^ 2 / 2))
          (Real.log 2 * (Real.log y / y)) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      refine (((((hasDerivAt_id' y).log hy0).pow 2).div_const 2).const_mul
        (Real.log 2)).congr_deriv ?_
      field_simp [hy0]; ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hcont hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi_b)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.log_one,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one] at h1
    rw [h1]; ring
  have hint_c : (∫ y in Ioo (1 / 2 : ℝ) 1, Real.log 2 * (Real.log (1 - y) / y)) =
      Real.log 2 * (-(Real.pi ^ 2 / 12) - (1 / 2 : ℝ) * (Real.log 2) ^ 2) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ -polylog 2 y) (Icc (1 / 2) 1) :=
      ((continuousOn_polylog_of_two_le le_rfl).mono
        fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).neg
    have hd : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -polylog 2 t) (Real.log (1 - y) / y) y := by
      intro y hy
      refine (hasDerivAt_polylog_two (by linarith [hy.1] : y ≠ 0)
        (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)).neg.congr_deriv ?_
      ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hcont hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hdiv)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, polylog_two_one, polylog_two_one_half] at h1
    rw [integral_const_mul, h1]; ring
  have hint_d : (∫ y in Ioo (1 / 2 : ℝ) 1, Real.log y * Real.log (1 - y) / y) =
      (1 / 8 : ℝ) * multipleZeta [3] + (1 / 3 : ℝ) * (Real.log 2) ^ 3 := by
    have hc1 : ContinuousOn (polylog 3) (Icc (1 / 2) 1) :=
      (continuousOn_polylog_of_two_le (by decide : 2 ≤ 3)).mono
        fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hc2 : ContinuousOn (fun y : ℝ ↦ Real.log y * polylog 2 y) (Icc (1 / 2) 1) :=
      (ContinuousOn.log continuousOn_id fun y hy ↦ by change y ≠ 0; linarith [hy.1]).mul
        ((continuousOn_polylog_of_two_le le_rfl).mono
          fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hcont : ContinuousOn (fun y : ℝ ↦ polylog 3 y - Real.log y * polylog 2 y)
        (Icc (1 / 2) 1) := hc1.sub hc2
    have hd : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ polylog 3 t - Real.log t * polylog 2 t)
          (Real.log y * Real.log (1 - y) / y) y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      have habs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
      have hd1 := hasDerivAt_polylog_three hy0 habs
      have hd2 := ((hasDerivAt_id' y).log hy0).mul (hasDerivAt_polylog_two hy0 habs)
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [hy0]; ring
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hcont hd ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi_d)
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.log_one,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one,
      polylog_three_one, polylog_three_one_half, polylog_two_one_half] at h1
    rw [h1]; ring
  have hi_na : IntegrableOn (fun y : ℝ ↦ -((Real.log 2) ^ 2 / y)) (Ioo (1 / 2) 1) := hi_a.neg
  have hi_ab :
      IntegrableOn (fun y : ℝ ↦ -((Real.log 2) ^ 2 / y) - Real.log 2 * (Real.log y / y))
        (Ioo (1 / 2) 1) := hi_na.sub hi_b
  have hi_abc :
      IntegrableOn
        (fun y : ℝ ↦ -((Real.log 2) ^ 2 / y) - Real.log 2 * (Real.log y / y) -
          Real.log 2 * (Real.log (1 - y) / y))
        (Ioo (1 / 2) 1) := hi_ab.sub hi_c
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sub hinj_sub,
    setIntegral_congr_fun measurableSet_Ioo hcongr_sub,
    integral_sub hi_abc hi_d, integral_sub hi_ab hi_c, integral_sub hi_na hi_b,
    integral_neg, hint_a, hint_b, hint_c, hint_d] at hftc
  have h11 : eulerSum [.neg 1, .neg 1] = (Real.log 2) ^ 2 / 2 - Real.pi ^ 2 / 12 := by
    have hst : eulerSum [.neg 1] * eulerSum [.neg 1] =
        2 * eulerSum [.neg 1, .neg 1] + eulerSum [.pos 2] := by
      have h1 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1]) (by simp)
      have h11' := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1]) (by simp)
      have h2 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2]) (by simp)
      have hlhs := h1.mul h1
      have hrhs := (tendsto_const_nhds (x := (2 : ℝ)).mul h11').add h2
      have hmul : ∀ n : ℕ, multipleHarmonic n [.neg 1] * multipleHarmonic n [.neg 1] =
          2 * multipleHarmonic n [.neg 1, .neg 1] + multipleHarmonic n [.pos 2] := by
        intro n
        induction n with
        | zero => simp [multipleHarmonic_def]
        | succ m ihm =>
          have ha : multipleHarmonic (m + 1) [.neg 1] =
              multipleHarmonic m [.neg 1] + (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) := by
            rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]
            simp
          have hab : multipleHarmonic (m + 1) [.neg 1, .neg 1] =
              multipleHarmonic m [.neg 1, .neg 1] +
                ((-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * multipleHarmonic m [.neg 1] := by
            rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
          have hc : multipleHarmonic (m + 1) [.pos 2] =
              multipleHarmonic m [.pos 2] + 1 / ((m + 1 : ℝ) ^ 2) := by
            rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]
            simp
          have hsq : ((-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) =
              1 / ((m + 1 : ℝ) ^ 2) := by
            rw [div_mul_div_comm, ← pow_add, ← two_mul, (even_two_mul (m + 1)).neg_pow, one_pow, sq]
          rw [ha, hab, hc]
          linear_combination ihm + hsq
      simp_rw [hmul] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    have hz2 : eulerSum [.pos 2] = Real.pi ^ 2 / 6 := by
      have hp := eulerSum_map_pos_eq_multipleZeta (l := [2]) (by decide)
      rw [← polylog_two_one, polylog_def, multipleZeta_singleton] at *
      simpa using hp
    rw [eulerSum_neg_one, hz2] at hst
    linarith
  rw [h11] at hftc
  linarith

end WeightThreeEulerSums

end Papers.arxiv_2403_18075
