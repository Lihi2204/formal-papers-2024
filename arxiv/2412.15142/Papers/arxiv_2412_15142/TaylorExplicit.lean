module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.IMEXDefs
public import Papers.arxiv_2412_15142.ExplicitMDRK

/-!
# Explicit Taylor-Series SSP MDRK Methods: Example and Theory (Section 3.2)

Formalization of Section 3.2 motivating example, Theorem 2,
and comparison with Theorem 1 in `arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Section 3.2 motivating example (`Fin N → ℝ` with canonical
  `NumericalAnalysis.periodicTotalVariation` and `upwindFirstDeriv N dx` from `ExplicitMDRK`):
  `upwindFdot`, `upwindFdot_def`, `upwindFdot_apply`, `upwind_satisfiesTaylorSeries`,
  `not_upwindFdot_satisfiesSecondDerivative`.
- Theorem 2 (Taylor-series SSP theorem, both for arbitrary stage solutions and explicit steps) and
  inclusion/strictness comparisons with Theorem 1:
  `SatisfiesTSMatrixConds`, `satisfiesTSMatrixConds_def`, `satisfiesTSMatrixConds_iff`,
  `SatisfiesSDMatrixConds`, `satisfiesSDMatrixConds_def`, `satisfiesSDMatrixConds_iff`,
  `tsMatrix_decomp`, `ssp_of_tsCond_of_isStageSolution`, `explicitStep_ssp_of_tsCond`,
  `satisfiesSDMatrixConds_of_ts`, `method2s4p_satisfiesSDMatrixConds`,
  `not_method2s4p_satisfiesTSMatrixConds`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`, Section 3.2):
  - Example 2 (`upwindFdot`, `upwind_satisfiesTaylorSeries`,
    `not_upwindFdot_satisfiesSecondDerivative`),
  - Theorem 2 (lines 781–797: `ssp_of_tsCond_of_isStageSolution`,
    `explicitStep_ssp_of_tsCond`),
  - Inclusion and strictness (`satisfiesSDMatrixConds_of_ts`,
    `not_method2s4p_satisfiesTSMatrixConds`).

## Formalization Notes

None for this portion of Section 3.2.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: Section 3.2 Motivating Example (`upwindFirstDeriv`, `upwindFdot`) -/

section Example2

private lemma periodicNext_eq_add_one {N : ℕ} [NeZero N] (j : Fin N) :
    NumericalAnalysis.periodicNext j = j + 1 := by
  ext
  rw [NumericalAnalysis.periodicNext_val, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Repeated upwind second-derivative discretization
`Fdot(u)_j = (u_{j+2} - 2 u_{j+1} + u_j) / dx^2`. -/
noncomputable def upwindFdot {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (u (j + 2) - 2 * u (j + 1) + u j) / dx ^ 2

lemma upwindFdot_def {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) :
    upwindFdot dx u = fun j ↦ (u (j + 2) - 2 * u (j + 1) + u j) / dx ^ 2 := by rfl

@[simp, grind =] lemma upwindFdot_apply {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    upwindFdot dx u j = (u (j + 2) - 2 * u (j + 1) + u j) / dx ^ 2 := by rfl

private lemma upwind_taylor_diff {N : ℕ} [NeZero N] {dx dt : ℝ} (hdx : 0 < dx)
    (u : Fin N → ℝ) (j : Fin N) :
    let c := dt / dx
    let v := u + dt • upwindFirstDeriv N dx u + (dt ^ 2 / 2) • upwindFdot dx u
    v (j + 1) - v j =
      (1 - c + c ^ 2 / 2) * (u (j + 1) - u j) +
        (c - c ^ 2) * (u (j + 2) - u (j + 1)) +
        (c ^ 2 / 2) * (u (j + 3) - u (j + 2)) := by
  dsimp
  simp only [upwindFirstDeriv_apply, upwindFdot_apply]
  have h1 : j + 1 + 1 = j + 2 := by ext; simp [Fin.val_add]
  have h2 : j + 1 + 2 = j + 3 := by ext; simp [Fin.val_add]
  rw [h1, h2]
  have hdxne : dx ≠ 0 := hdx.ne'
  field_simp
  ring

/-- Repeated upwind pair `(upwindFirstDeriv N dx, upwindFdot dx)` satisfies
`SatisfiesTaylorSeries NumericalAnalysis.periodicTotalVariation _ _ dx` (`κ = 1`) for any
`dx > 0`. -/
theorem upwind_satisfiesTaylorSeries {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 < dx) :
    SatisfiesTaylorSeries (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ)
      (upwindFirstDeriv N dx) (upwindFdot dx) dx := by
  rw [satisfiesTaylorSeries_iff]
  intro dt hdt u
  rcases hdt with ⟨h0, hle⟩
  let c : ℝ := dt / dx
  have hc0 : 0 ≤ c := div_nonneg h0 hdx.le
  have hc1 : c ≤ 1 := (div_le_one hdx).mpr hle
  have hw0 : 0 ≤ 1 - c + c ^ 2 / 2 := by nlinarith [sq_nonneg c]
  have hw1 : 0 ≤ c - c ^ 2 := by nlinarith
  have hw2 : 0 ≤ c ^ 2 / 2 := by positivity
  let v := u + dt • upwindFirstDeriv N dx u + (dt ^ 2 / 2) • upwindFdot dx u
  have hsum : (∑ j : Fin N, |v (j + 1) - v j|) ≤
      ∑ j : Fin N, ((1 - c + c ^ 2 / 2) * |u (j + 1) - u j| +
        (c - c ^ 2) * |u (j + 2) - u (j + 1)| +
        (c ^ 2 / 2) * |u (j + 3) - u (j + 2)|) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [upwind_taylor_diff hdx u j]
    calc |(1 - c + c ^ 2 / 2) * (u (j + 1) - u j) + (c - c ^ 2) * (u (j + 2) - u (j + 1)) +
          (c ^ 2 / 2) * (u (j + 3) - u (j + 2))|
        ≤ |(1 - c + c ^ 2 / 2) * (u (j + 1) - u j) + (c - c ^ 2) * (u (j + 2) - u (j + 1))| +
            |(c ^ 2 / 2) * (u (j + 3) - u (j + 2))| := abs_add_le _ _
      _ ≤ |(1 - c + c ^ 2 / 2) * (u (j + 1) - u j)| + |(c - c ^ 2) * (u (j + 2) - u (j + 1))| +
            |(c ^ 2 / 2) * (u (j + 3) - u (j + 2))| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = (1 - c + c ^ 2 / 2) * |u (j + 1) - u j| + (c - c ^ 2) * |u (j + 2) - u (j + 1)| +
            (c ^ 2 / 2) * |u (j + 3) - u (j + 2)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1, abs_of_nonneg hw2]
  rw [NumericalAnalysis.periodicTotalVariation_apply,
    NumericalAnalysis.periodicTotalVariation_apply]
  simp_rw [periodicNext_eq_add_one]
  calc ∑ j : Fin N, |v (j + 1) - v j|
      ≤ ∑ j : Fin N, ((1 - c + c ^ 2 / 2) * |u (j + 1) - u j| +
          (c - c ^ 2) * |u (j + 2) - u (j + 1)| +
          (c ^ 2 / 2) * |u (j + 3) - u (j + 2)|) := hsum
    _ = (1 - c + c ^ 2 / 2) * (∑ j : Fin N, |u (j + 1) - u j|) +
          (c - c ^ 2) * (∑ j : Fin N, |u (j + 2) - u (j + 1)|) +
          (c ^ 2 / 2) * (∑ j : Fin N, |u (j + 3) - u (j + 2)|) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ((1 - c + c ^ 2 / 2) + (c - c ^ 2) + (c ^ 2 / 2)) *
          (∑ j : Fin N, |u (j + 1) - u j|) := by
        have hs1 : (∑ j : Fin N, |u (j + 2) - u (j + 1)|) =
            ∑ j : Fin N, |u (j + 1) - u j| := by
          have h := NumericalAnalysis.sum_periodicNext (fun j : Fin N ↦ |u (j + 1) - u j|)
          simp only [periodicNext_eq_add_one] at h
          have hfun : (fun j : Fin N ↦ |u (j + 1 + 1) - u (j + 1)|) =
              fun j : Fin N ↦ |u (j + 2) - u (j + 1)| := by
            ext j; rw [show j + 1 + 1 = j + 2 from by ext; simp [Fin.val_add]]
          simpa only [hfun] using h
        have hs2 : (∑ j : Fin N, |u (j + 3) - u (j + 2)|) =
            ∑ j : Fin N, |u (j + 1) - u j| := by
          have h := NumericalAnalysis.sum_periodicNext (fun j : Fin N ↦ |u (j + 2) - u (j + 1)|)
          simp only [periodicNext_eq_add_one] at h
          have hfun : (fun j : Fin N ↦ |u (j + 1 + 2) - u (j + 1 + 1)|) =
              fun j : Fin N ↦ |u (j + 3) - u (j + 2)| := by
            ext j
            rw [show j + 1 + 2 = j + 3 from by ext; simp [Fin.val_add],
              show j + 1 + 1 = j + 2 from by ext; simp [Fin.val_add]]
          rw [hfun] at h
          exact h.trans hs1
        rw [hs1, hs2]; ring
    _ = ∑ j : Fin N, |u (j + 1) - u j| := by ring

/-- Failure of the pure second-derivative condition for `upwindFdot dx`: for any `N ≥ 3`,
`dx > 0`, and `dtSD > 0`, `upwindFdot dx` fails
`SatisfiesSecondDerivative NumericalAnalysis.periodicTotalVariation _ dtSD`. -/
theorem not_upwindFdot_satisfiesSecondDerivative {N : ℕ} [NeZero N] (hN : 3 ≤ N) {dx dtSD : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dtSD) :
    ¬ SatisfiesSecondDerivative (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ)
      (upwindFdot dx) dtSD := by
  intro hSD
  rw [satisfiesSecondDerivative_iff] at hSD
  let u : Fin N → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  have hu := hSD dtSD ⟨hdt.le, le_rfl⟩ u
  let a : ℝ := dtSD ^ 2 / dx ^ 2
  have ha : 0 < a := by positivity
  let v := u + dtSD ^ 2 • upwindFdot dx u
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let iLast : Fin N := ⟨N - 1, by omega⟩
  have h1val : (1 : Fin N).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N)]
  have h2val : (2 : Fin N).1 = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < N)]
  have h10 : (i0 + 1 : Fin N) = i1 := by
    ext; rw [Fin.val_add, h1val]; dsimp [i0, i1]; exact Nat.mod_eq_of_lt (by omega)
  have h20 : (i0 + 2 : Fin N) = i2 := by
    ext; rw [Fin.val_add, h2val]; dsimp [i0, i2]; exact Nat.mod_eq_of_lt (by omega)
  have h1Last : (iLast + 1 : Fin N) = i0 := by
    ext; rw [Fin.val_add, h1val]; dsimp [iLast, i0]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have h2Last : (iLast + 2 : Fin N) = i1 := by
    ext
    rw [Fin.val_add, h2val]
    dsimp [iLast, i1]
    rw [show N - 1 + 2 = N + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hu_tv : (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ) u = 2 := by
    rw [NumericalAnalysis.periodicTotalVariation_apply]
    simp_rw [periodicNext_eq_add_one]
    have hterm : ∀ j : Fin N, |u (j + 1) - u j| =
        if j = i0 then 1 else if j = iLast then 1 else 0 := by
      intro j
      by_cases hj0 : j = i0
      · subst hj0; rw [h10]; simp [u, i0, i1]
      · by_cases hjl : j = iLast
        · subst hjl; rw [h1Last]; simp [u, iLast, i0, show N - 1 ≠ 0 by omega]
        · have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hj1v : (j + 1).1 ≠ 0 := by
            intro h
            apply hjl
            ext
            have hjlt := j.2
            rw [Fin.val_add, h1val] at h
            have hlt : j.1 + 1 < N ∨ j.1 + 1 = N := by omega
            rcases hlt with hsmall | heq
            · rw [Nat.mod_eq_of_lt hsmall] at h; omega
            · dsimp [iLast]; omega
          have hu1 : u (j + 1) = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hj1v)
          have hu0 : u j = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hjv)
          rw [hu1, hu0, sub_zero, abs_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjl)]
    simp_rw [hterm]
    have hne : i0 ≠ iLast := by
      intro h; have := congrArg Fin.val h; simp [i0, iLast] at this; omega
    simp [Finset.sum_ite, Finset.filter_eq', hne.symm]
    norm_num
  have hdxne : dx ≠ 0 := hdx.ne'
  have hvi0 : v i0 = 1 + a := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, upwindFdot_apply, h10, h20]
    have h0' : u i0 = 1 := rfl
    have h1' : u i1 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [i1]))
    have h2' : u i2 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [i2]))
    rw [h0', h1', h2']
    dsimp [a]; field_simp; ring
  have hviLast : v iLast = -2 * a := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, upwindFdot_apply, h1Last, h2Last]
    have h0' : u i0 = 1 := rfl
    have h1' : u i1 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [i1]))
    have hl' : u iLast = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [iLast]; omega))
    rw [h0', h1', hl']
    dsimp [a]; field_simp; ring
  have hne0L : i0 ≠ iLast := by
    intro h; have := congrArg Fin.val h; simp [i0, iLast] at this; omega
  have hne01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hne1L : i1 ≠ iLast := by
    intro h; have := congrArg Fin.val h; simp [i1, iLast] at this; omega
  have hsplit : (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ) v =
      |v (i0 + 1) - v i0| + |v (iLast + 1) - v iLast| + |v (i1 + 1) - v i1| +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≠ i0 ∧ j ≠ iLast ∧ j ≠ i1),
          |v (j + 1) - v j| := by
    rw [NumericalAnalysis.periodicTotalVariation_apply]
    simp_rw [periodicNext_eq_add_one]
    have hm1 : i0 ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hm1]
    have hm2 : iLast ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hne0L.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hm2]
    have hm3 : i1 ∈ (Finset.univ.erase i0).erase iLast :=
      Finset.mem_erase.mpr ⟨hne1L, Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase ((Finset.univ.erase i0).erase iLast) _ hm3]
    have hset : ((Finset.univ.erase i0).erase iLast).erase i1 =
        Finset.univ.filter (fun j : Fin N ↦ j ≠ i0 ∧ j ≠ iLast ∧ j ≠ i1) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, ne_eq]
      tauto
    rw [hset]; ring
  have hterm_last : |v (iLast + 1) - v iLast| = 1 + 3 * a := by
    rw [h1Last, hvi0, hviLast]
    have hlin : (1 + a) - (-2 * a) = 1 + 3 * a := by ring
    rw [hlin, abs_of_pos (by positivity)]
  have hterm_01 : |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1| ≥ |v (i1 + 1) - v i0| := by
    calc |v (i1 + 1) - v i0| = |(v (i1 + 1) - v i1) + (v i1 - v i0)| := by ring_nf
      _ ≤ |v (i1 + 1) - v i1| + |v i1 - v i0| := abs_add_le _ _
      _ = |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1| := by rw [h10, add_comm]
  have hsum_rem : 0 ≤ ∑ j ∈ Finset.univ.filter
      (fun j : Fin N ↦ j ≠ i0 ∧ j ≠ iLast ∧ j ≠ i1), |v (j + 1) - v j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv_ge : 2 + 2 * a ≤ (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ) v := by
    by_cases h3 : N = 3
    · have h11 : (i1 + 1 : Fin N) = iLast := by
        ext; rw [Fin.val_add, h1val]; dsimp [i1, iLast]; subst h3; norm_num
      have htri : |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1| ≥ 1 + 3 * a := by
        calc |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1|
            ≥ |v (i1 + 1) - v i0| := hterm_01
          _ = |v iLast - v i0| := by rw [h11]
          _ = |-2 * a - (1 + a)| := by rw [hviLast, hvi0]
          _ = 1 + 3 * a := by
              rw [show -2 * a - (1 + a) = -(1 + 3 * a) by ring, abs_neg,
                abs_of_pos (by positivity)]
      linarith
    · have h4 : 4 ≤ N := by omega
      have h11 : (i1 + 1 : Fin N) = i2 := by
        ext; rw [Fin.val_add, h1val]; dsimp [i1, i2]; exact Nat.mod_eq_of_lt (by omega)
      have h12 : (i2 + 1 : Fin N).1 = 3 := by
        rw [Fin.val_add, h1val]; dsimp [i2]; exact Nat.mod_eq_of_lt (by omega)
      have hvi2_le : v i2 ≤ a := by
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, upwindFdot_apply]
        have hu2 : u i2 = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [i2]))
        have hu3 : u (i2 + 1) = 0 := ite_eq_right_iff.mpr (fun h ↦ by rw [h12] at h; omega)
        rw [hu2, hu3]
        simp only [mul_zero, sub_zero, add_zero, zero_add]
        have hu4 : u (i2 + 2) ≤ 1 := by dsimp [u]; split_ifs <;> norm_num
        calc dtSD ^ 2 * (u (i2 + 2) / dx ^ 2) ≤ dtSD ^ 2 * (1 / dx ^ 2) := by gcongr
          _ = a := by dsimp [a]; ring
      have hge1 : 1 ≤ |v i2 - v i0| := by
        rw [hvi0]
        have hle : v i2 - (1 + a) ≤ -1 := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      have htri : |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1| ≥ 1 := by
        calc |v (i0 + 1) - v i0| + |v (i1 + 1) - v i1|
            ≥ |v (i1 + 1) - v i0| := hterm_01
          _ = |v i2 - v i0| := by rw [h11]
          _ ≥ 1 := hge1
      linarith
  linarith

end Example2

/-! ### Part 2: Theorem 2 (`thmTS`), Inclusion, and Strictness (`method2s4p`) -/

section Theorem2

/-- Matrix condition of Theorem 2 for an `s`-stage `MDRKMethod` with
parameters `κ > 0` and `r > 0` and invertible `1 + r S + (2 r^2 / κ^2)(1 - κ) Sdot`. -/
def SatisfiesTSMatrixConds {s : ℕ} (M : MDRKMethod s) (κ r : ℝ) : Prop :=
  let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
  let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
  let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
  0 < κ ∧ 0 < r ∧
    IsUnit (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot) ∧
    (∀ i : Fin (s + 1), 0 ≤ (T *ᵥ 1) i) ∧
    (∀ i j : Fin (s + 1), 0 ≤ P i j) ∧
    (∀ i j : Fin (s + 1), 0 ≤ Q i j)

lemma satisfiesTSMatrixConds_def {s : ℕ} (M : MDRKMethod s) (κ r : ℝ) :
    SatisfiesTSMatrixConds M κ r =
      (let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
       let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
       let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
       0 < κ ∧ 0 < r ∧
         IsUnit (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot) ∧
         (∀ i : Fin (s + 1), 0 ≤ (T *ᵥ 1) i) ∧
         (∀ i j : Fin (s + 1), 0 ≤ P i j) ∧
         (∀ i j : Fin (s + 1), 0 ≤ Q i j)) := by rfl

@[simp, grind =] lemma satisfiesTSMatrixConds_iff {s : ℕ} {M : MDRKMethod s} {κ r : ℝ} :
    SatisfiesTSMatrixConds M κ r ↔
      0 < κ ∧ 0 < r ∧
        IsUnit (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot) ∧
        (∀ i : Fin (s + 1),
          0 ≤ ((1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹ *ᵥ 1) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ ((r • ((1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹ *
            (M.augS - (2 * r / κ) • M.augSdot))) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) i j) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (((2 * r ^ 2 / κ ^ 2) • ((1 + r • M.augS +
            ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹ * M.augSdot)) :
            Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) i j) := Iff.rfl

/-- Matrix condition of Theorem 1 for an `s`-stage `MDRKMethod` with
parameters `K > 0` and `r > 0` and invertible `1 + r S + (r^2 / K^2) Sdot`. -/
def SatisfiesSDMatrixConds {s : ℕ} (M : MDRKMethod s) (K r : ℝ) : Prop :=
  let T := (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹
  let P := r • (T * M.augS)
  let Q := (r ^ 2 / K ^ 2) • (T * M.augSdot)
  0 < K ∧ 0 < r ∧ IsUnit (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot) ∧
    (∀ i : Fin (s + 1), 0 ≤ (T *ᵥ 1) i) ∧
    (∀ i j : Fin (s + 1), 0 ≤ P i j) ∧
    (∀ i j : Fin (s + 1), 0 ≤ Q i j)

lemma satisfiesSDMatrixConds_def {s : ℕ} (M : MDRKMethod s) (K r : ℝ) :
    SatisfiesSDMatrixConds M K r =
      (let T := (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹
       let P := r • (T * M.augS)
       let Q := (r ^ 2 / K ^ 2) • (T * M.augSdot)
       0 < K ∧ 0 < r ∧ IsUnit (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot) ∧
         (∀ i : Fin (s + 1), 0 ≤ (T *ᵥ 1) i) ∧
         (∀ i j : Fin (s + 1), 0 ≤ P i j) ∧
         (∀ i j : Fin (s + 1), 0 ≤ Q i j)) := by rfl

@[simp, grind =] lemma satisfiesSDMatrixConds_iff {s : ℕ} {M : MDRKMethod s} {K r : ℝ} :
    SatisfiesSDMatrixConds M K r ↔
      0 < K ∧ 0 < r ∧ IsUnit (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot) ∧
        (∀ i : Fin (s + 1), 0 ≤ ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ *ᵥ 1) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ ((r • ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augS)) :
            Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) i j) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (((r ^ 2 / K ^ 2) •
            ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augSdot)) :
            Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) i j) := Iff.rfl

lemma tsMatrix_decomp {s : ℕ} {M : MDRKMethod s} {κ r : ℝ} (hκ : κ ≠ 0) (hr : r ≠ 0)
    (hUnit : IsUnit (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)) :
    let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
    let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
    let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
    T + P + Q = 1 ∧ P + κ • Q = r • (T * M.augS) := by
  intro T P Q
  have hT_eq : T * (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hPQ : T + P + Q =
      T * (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot) := by
    dsimp [P, Q]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub,
      smul_smul]
    have hc : r * (2 * r / κ) = (2 * r ^ 2 / κ ^ 2) * κ := by field_simp
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hc]; ring
  have hS : P + κ • Q = r • (T * M.augS) := by
    dsimp [P, Q]
    simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
    have hc1 : r * (2 * r / κ) = κ * (2 * r ^ 2 / κ ^ 2) := by field_simp
    rw [hc1]; abel
  exact ⟨hPQ.trans hT_eq, hS⟩

lemma tsMatrix_PQ_strictLower {s : ℕ} {M : MDRKMethod s} (hExp : M.IsExplicit) (κ r : ℝ) :
    let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
    let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
    let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
    ∀ i j : Fin (s + 1), i ≤ j → P i j = 0 ∧ Q i j = 0 := by
  intro T P Q i j hij
  have hL : (r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot).IsStrictlyLower :=
    Matrix.isStrictlyLower_iff.mpr fun x y hxy ↦ by
      obtain ⟨hS, hSd⟩ := M.augS_eq_zero_of_le hExp hxy
      simp [hS, hSd]
  have hT_up : ∀ a b : Fin (s + 1), a < b → T a b = 0 := fun a b hab ↦ by
    simpa [T, add_assoc] using isLower_inv_one_add_of_isStrictlyLower hL hab
  have hmul : ∀ X : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ,
      (∀ x y, x ≤ y → X x y = 0) → ∀ a b, a ≤ b → (T * X) a b = 0 := by
    intro X hX a b hab
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases ham : a < m
    · rw [hT_up a m ham, zero_mul]
    · rw [hX m b ((le_of_not_gt ham).trans hab), mul_zero]
  have hP0 : (T * (M.augS - (2 * r / κ) • M.augSdot)) i j = 0 :=
    hmul _ (fun x y hxy ↦ by
      obtain ⟨hS, hSd⟩ := M.augS_eq_zero_of_le hExp hxy
      simp [hS, hSd]) i j hij
  have hQ0 : (T * M.augSdot) i j = 0 :=
    hmul _ (fun x y hxy ↦ (M.augS_eq_zero_of_le hExp hxy).2) i j hij
  exact ⟨by simp [P, hP0], by simp [Q, hQ0]⟩

/-- General Theorem 2 for arbitrary (possibly implicit) `MDRKMethod s` stage
solutions: if `J` is convex, `F` satisfies the forward Euler condition with `dtFE`, `(F, Fdot)`
satisfies the Taylor-series condition with `κ * dtFE`, `SatisfiesTSMatrixConds M κ r` holds, and
`0 ≤ dt ≤ r * dtFE`, then every stage solution `M.IsStageSolution F Fdot dt u0 y u1` satisfies
`(∀ i, J (y i) ≤ J u0) ∧ J u1 ≤ J u0`. -/
theorem ssp_of_tsCond_of_isStageSolution {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J) {M : MDRKMethod s}
    {F Fdot : E → E} {dtFE κ r : ℝ}
    (hFE : SatisfiesForwardEuler J F dtFE)
    (hTS : SatisfiesTaylorSeries J F Fdot (κ * dtFE))
    (hMat : SatisfiesTSMatrixConds M κ r)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt_le : dt ≤ r * dtFE)
    {u0 : E} {y : Fin s → E} {u1 : E}
    (hSol : M.IsStageSolution F Fdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  rcases satisfiesTSMatrixConds_iff.mp hMat with ⟨hκ, hr, hUnit, hTe, hPnn, hQnn⟩
  let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
  let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
  let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
  obtain ⟨hTPQ, hPQ_S⟩ := tsMatrix_decomp hκ.ne' hr.ne' hUnit
  have hUnit_PQ : IsUnit (1 - (P + Q)) := by
    rw [show 1 - (P + Q) = T from (eq_sub_of_add_eq (by rw [← add_assoc, hTPQ])).symm]
    exact isUnit_iff_exists_inv.mpr
      ⟨1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)⟩
  have hTe_sum : ∀ i : Fin (s + 1),
      (T *ᵥ (1 : Fin (s + 1) → ℝ)) i + ∑ j : Fin (s + 1), P i j +
        ∑ j : Fin (s + 1), Q i j = 1 := fun i ↦ by
    have hi : ((T + P + Q) *ᵥ (1 : Fin (s + 1) → ℝ)) i = 1 := by
      rw [hTPQ, Matrix.one_mulVec]; rfl
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  let Z : Fin (s + 1) → E := Fin.lastCases u1 y
  let FZ : Fin (s + 1) → E := Fin.lastCases 0 (fun j ↦ F (y j))
  let FdotZ : Fin (s + 1) → E := Fin.lastCases 0 (fun j ↦ Fdot (y j))
  rcases MDRKMethod.isStageSolution_iff.mp hSol with ⟨hstage, hu1⟩
  have hZ_eq : ∀ i : Fin (s + 1), Z i = u0 + ∑ j : Fin (s + 1), (dt * M.augS i j) • FZ j +
      ∑ j : Fin (s + 1), (dt ^ 2 * M.augSdot i j) • FdotZ j :=
    Fin.lastCases (by simp [Z, FZ, FdotZ, Fin.sum_univ_castSucc, hu1])
      (fun i' ↦ by simp [Z, FZ, FdotZ, Fin.sum_univ_castSucc, hstage i'])
  have hZ_decomp : ∀ i : Fin (s + 1),
      Z i = (T *ᵥ (1 : Fin (s + 1) → ℝ)) i • u0 +
        ∑ j : Fin (s + 1), P i j • (Z j + (dt / r) • FZ j) +
        ∑ j : Fin (s + 1), Q i j •
          (Z j + (κ * dt / r) • FZ j + ((κ * dt / r) ^ 2 / 2) • FdotZ j) := by
    intro i
    have hκne := hκ.ne'; have hrne := hr.ne'
    have hT_row : ∑ m : Fin (s + 1), T i m • Z m =
        (T *ᵥ (1 : Fin (s + 1) → ℝ)) i • u0 +
          ∑ j : Fin (s + 1), (dt * (T * M.augS) i j) • FZ j +
          ∑ j : Fin (s + 1), (dt ^ 2 * (T * M.augSdot) i j) • FdotZ j := by
      calc ∑ m : Fin (s + 1), T i m • Z m
          = ∑ m : Fin (s + 1), T i m • (u0 + ∑ j : Fin (s + 1), (dt * M.augS m j) • FZ j +
              ∑ j : Fin (s + 1), (dt ^ 2 * M.augSdot m j) • FdotZ j) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hZ_eq m]
        _ = (∑ m : Fin (s + 1), T i m) • u0 +
              ∑ j : Fin (s + 1), (dt * ∑ m : Fin (s + 1), T i m * M.augS m j) • FZ j +
              ∑ j : Fin (s + 1), (dt ^ 2 * ∑ m : Fin (s + 1), T i m * M.augSdot m j) •
                FdotZ j := by
            simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
              ← Finset.sum_smul]
            congr 1
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, ← Finset.sum_smul]
              exact congrArg (· • FZ j) (Finset.sum_congr rfl fun m _ ↦ by ring)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, ← Finset.sum_smul]
              exact congrArg (· • FdotZ j) (Finset.sum_congr rfl fun m _ ↦ by ring)
        _ = (T *ᵥ (1 : Fin (s + 1) → ℝ)) i • u0 +
              ∑ j : Fin (s + 1), (dt * (T * M.augS) i j) • FZ j +
              ∑ j : Fin (s + 1), (dt ^ 2 * (T * M.augSdot) i j) • FdotZ j := by
            simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.mul_apply]
    have hT_lhs : ∑ m : Fin (s + 1), T i m • Z m =
        Z i - ∑ j : Fin (s + 1), (P i j + Q i j) • Z j := by
      have hsum1 : ∑ m : Fin (s + 1), (T i m + P i m + Q i m) • Z m = Z i := by
        have hrow1 : ∀ m : Fin (s + 1), T i m + P i m + Q i m = if i = m then 1 else 0 := fun m ↦ by
          simpa [T, P, Q, Matrix.add_apply, Matrix.one_apply] using congrFun (congrFun hTPQ i) m
        simp_rw [hrow1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      rw [← hsum1]; simp only [add_smul, Finset.sum_add_distrib]; abel
    have hF_coef : ∑ j : Fin (s + 1), (dt * (T * M.augS) i j) • FZ j =
        ∑ j : Fin (s + 1), (P i j * (dt / r) + Q i j * (κ * dt / r)) • FZ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hS_ij := congrFun (congrFun hPQ_S i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hS_ij
      have heq : dt * (T * M.augS) i j = P i j * (dt / r) + Q i j * (κ * dt / r) := by
        calc dt * (T * M.augS) i j = (dt / r) * (r * (T * M.augS) i j) := by field_simp
          _ = (dt / r) * (P i j + κ * Q i j) := by
              dsimp only [P, Q]
              simp only [Matrix.smul_apply, smul_eq_mul]
              rw [← hS_ij]
          _ = P i j * (dt / r) + Q i j * (κ * dt / r) := by ring
      rw [heq]
    have hFd_coef : ∑ j : Fin (s + 1), (dt ^ 2 * (T * M.augSdot) i j) • FdotZ j =
        ∑ j : Fin (s + 1), (Q i j * ((κ * dt / r) ^ 2 / 2)) • FdotZ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hQ_ij : Q i j = (2 * r ^ 2 / κ ^ 2) * (T * M.augSdot) i j := rfl
      rw [show dt ^ 2 * (T * M.augSdot) i j = Q i j * ((κ * dt / r) ^ 2 / 2) by
        rw [hQ_ij]; field_simp]
    rw [hT_lhs] at hT_row
    rw [eq_add_of_sub_eq hT_row, hF_coef, hFd_coef]
    simp only [smul_add, add_smul, Finset.sum_add_distrib, smul_smul]; abel
  have hFE' := satisfiesForwardEuler_iff.mp hFE
  have hTS' := satisfiesTaylorSeries_iff.mp hTS
  have hdt_FE : dt / r ∈ Set.Icc 0 dtFE :=
    ⟨div_nonneg hdt0 hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩
  have hdt_TS : κ * dt / r ∈ Set.Icc 0 (κ * dtFE) :=
    ⟨div_nonneg (mul_nonneg hκ.le hdt0) hr.le, (div_le_iff₀ hr).mpr (by nlinarith [hκ.le])⟩
  have hPQ_nn : ∀ i j : Fin (s + 1), 0 ≤ (P + Q) i j := fun i j ↦
    add_nonneg (hPnn i j) (hQnn i j)
  have hPQ_row : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), (P + Q) i j) ≤ 1 := fun i ↦ by
    have hTe_i : 0 ≤ (T *ᵥ (1 : Fin (s + 1) → ℝ)) i := hTe i
    simp only [Matrix.add_apply, Finset.sum_add_distrib]; linarith [hTe_sum i]
  have hf_ineq : ∀ i : Fin (s + 1),
      J (Z i) - J u0 ≤ ((P + Q) *ᵥ (fun j ↦ J (Z j) - J u0)) i := fun i ↦ by
    let w0 := (T *ᵥ (1 : Fin (s + 1) → ℝ)) i
    let v1 : Fin (s + 1) → E := fun j ↦ Z j + (dt / r) • FZ j
    let v2 : Fin (s + 1) → E :=
      fun j ↦ Z j + (κ * dt / r) • FZ j + ((κ * dt / r) ^ 2 / 2) • FdotZ j
    have hv1_le : ∀ j : Fin (s + 1), J (v1 j) ≤ J (Z j) := fun j ↦ by
      dsimp [v1]; induction j using Fin.lastCases with
      | last => simp [FZ]
      | cast j' =>
        simp only [Z, FZ, Fin.lastCases_castSucc]
        exact hFE' (dt / r) hdt_FE (y j')
    have hv2_le : ∀ j : Fin (s + 1), J (v2 j) ≤ J (Z j) := fun j ↦ by
      dsimp [v2]; induction j using Fin.lastCases with
      | last => simp [FZ, FdotZ]
      | cast j' =>
        simp only [Z, FZ, FdotZ, Fin.lastCases_castSucc]
        exact hTS' (κ * dt / r) hdt_TS (y j')
    let idx := Unit ⊕ (Fin (s + 1) ⊕ Fin (s + 1))
    let w : idx → ℝ := Sum.elim (fun _ ↦ w0) (Sum.elim (P i) (Q i))
    let pts : idx → E := Sum.elim (fun _ ↦ u0) (Sum.elim v1 v2)
    have hw0 : ∀ x ∈ (Finset.univ : Finset idx), 0 ≤ w x := fun x _ ↦ by
      rcases x with _ | j | j
      · exact hTe i
      · exact hPnn i j
      · exact hQnn i j
    have hjensen := hJ.map_sum_le (p := pts) hw0 (by
      simp only [idx, w, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr]; rw [← add_assoc]; exact hTe_sum i) (fun _ _ ↦ Set.mem_univ _)
    have hZ_comb : Z i = ∑ x : idx, w x • pts x := by
      simp only [idx, w, pts, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr]; rw [← add_assoc]; exact hZ_decomp i
    rw [← hZ_comb] at hjensen
    have hsum_le : J (Z i) ≤
        w0 * J u0 + (∑ j : Fin (s + 1), P i j * J (Z j)) + ∑ j : Fin (s + 1), Q i j * J (Z j) := by
      refine hjensen.trans ?_
      simp only [idx, w, pts, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr, smul_eq_mul]; rw [add_assoc]
      exact add_le_add le_rfl (add_le_add
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv1_le j) (hPnn i j))
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv2_le j) (hQnn i j)))
    have hrhs_eq : w0 * J u0 + (∑ j : Fin (s + 1), P i j * J (Z j)) +
        ∑ j : Fin (s + 1), Q i j * J (Z j) - J u0 =
        ((P + Q) *ᵥ (fun j ↦ J (Z j) - J u0)) i := by
      have hw_sum : w0 = 1 - ((∑ j : Fin (s + 1), P i j) + ∑ j : Fin (s + 1), Q i j) := by
        linarith [hTe_sum i]
      rw [Matrix.mulVec, dotProduct, hw_sum]
      simp only [Matrix.add_apply, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]; ring
    linarith
  have hZ_le : ∀ i : Fin (s + 1), J (Z i) ≤ J u0 := fun i ↦
    sub_nonpos.mp (nonpos_of_le_mulVec_of_isUnit_one_sub hPQ_nn hPQ_row hUnit_PQ hf_ineq i)
  exact ⟨fun i ↦ by simpa [Z] using hZ_le (Fin.castSucc i), by simpa [Z] using hZ_le (Fin.last s)⟩

/-- **Theorem 2**: For an explicit `s`-stage method `M`, if `F` satisfies the
forward Euler condition with `dtFE`, `(F, Fdot)` satisfies the Taylor-series condition with
`κ * dtFE` (`κ > 0`), `J` is convex, and `M` satisfies `SatisfiesTSMatrixConds M κ r` (`r > 0`),
then `J (M.explicitStep F Fdot dt u0) ≤ J u0` for all `0 ≤ dt ≤ r * dtFE`. -/
theorem explicitStep_ssp_of_tsCond {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {M : MDRKMethod s} (hExp : M.IsExplicit)
    {F Fdot : E → E} {dtFE κ r : ℝ}
    (_hκ : 0 < κ) (_hr : 0 < r)
    (hFE : SatisfiesForwardEuler J F dtFE)
    (hTS : SatisfiesTaylorSeries J F Fdot (κ * dtFE))
    (hMat : SatisfiesTSMatrixConds M κ r) :
    ∀ dt ∈ Set.Icc 0 (r * dtFE), ∀ u0 : E, J (M.explicitStep F Fdot dt u0) ≤ J u0 :=
  fun dt hdt u0 ↦
    (ssp_of_tsCond_of_isStageSolution hJ hFE hTS hMat hdt.1 hdt.2
      (M.isStageSolution_explicitStages hExp F Fdot dt u0)).2

/-- Any `MDRKMethod s` satisfying `SatisfiesTSMatrixConds M κ r` (`κ > 0, r > 0`)
satisfies `SatisfiesSDMatrixConds` with `r_SD = r / (2 * κ + 2)` and `K_SD = κ / (2 * κ + 2)`. -/
theorem satisfiesSDMatrixConds_of_ts {s : ℕ} {M : MDRKMethod s}
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hTS : SatisfiesTSMatrixConds M κ r) :
    SatisfiesSDMatrixConds M (κ / (2 * κ + 2)) (r / (2 * κ + 2)) := by
  rcases satisfiesTSMatrixConds_iff.mp hTS with ⟨_, _, hUnit, hTe, hPnn, hQnn⟩
  let rSD : ℝ := r / (2 * κ + 2)
  let KSD : ℝ := κ / (2 * κ + 2)
  have hden : 0 < 2 * κ + 2 := by positivity
  have hrSD : 0 < rSD := div_pos hr hden
  have hKSD : 0 < KSD := div_pos hκ hden
  let L_TS := 1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot
  let T := L_TS⁻¹
  let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
  let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
  let L_SD := 1 + rSD • M.augS + (rSD ^ 2 / KSD ^ 2) • M.augSdot
  let TSD := L_SD⁻¹
  have hdec := tsMatrix_decomp hκ.ne' hr.ne' hUnit
  have hTPQ : T + P + Q = 1 := hdec.1
  have hPQ_S : P + κ • Q = r • (T * M.augS) := hdec.2
  let α : ℝ := 1 - rSD / r
  let β : ℝ := 1 - κ * rSD / r - (rSD ^ 2 * κ ^ 2) / (2 * r ^ 2 * KSD ^ 2)
  have hα_val : α = 1 - 1 / (2 * κ + 2) := by
    dsimp [α, rSD]
    have hdiv : r / (2 * κ + 2) / r = 1 / (2 * κ + 2) := by
      have := hr.ne'; field_simp
    rw [hdiv]
  have hα : 0 ≤ α := by
    rw [hα_val]
    have hle : 1 / (2 * κ + 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have hα_lt : α < 1 := by
    rw [hα_val]
    have hpos : (0 : ℝ) < 1 / (2 * κ + 2) := one_div_pos.mpr hden
    linarith
  have hβ_val : β = 1 / 2 - κ / (2 * κ + 2) := by
    dsimp [β, rSD, KSD]
    have hκne := hκ.ne'; have hrne := hr.ne'; have hden_ne := hden.ne'
    have h1 : κ * (r / (2 * κ + 2)) / r = κ / (2 * κ + 2) := by field_simp
    have h2 : (r / (2 * κ + 2)) ^ 2 * κ ^ 2 / (2 * r ^ 2 * (κ / (2 * κ + 2)) ^ 2) = 1 / 2 := by
      field_simp
    rw [h1, h2]; ring
  have hβ : 0 ≤ β := by
    rw [hβ_val]
    have hle : κ / (2 * κ + 2) ≤ 1 / 2 := (div_le_div_iff₀ hden (by norm_num)).mpr (by linarith)
    linarith
  have hβ_lt : β < 1 := by
    rw [hβ_val]
    have hpos : (0 : ℝ) < κ / (2 * κ + 2) := div_pos hκ hden
    linarith
  let D : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := α • P + β • Q
  have hD_nn : ∀ i j : Fin (s + 1), 0 ≤ D i j := fun i j ↦
    add_nonneg (mul_nonneg hα (hPnn i j)) (mul_nonneg hβ (hQnn i j))
  have hPQ_sum_le : ∀ i : Fin (s + 1), ∑ j : Fin (s + 1), (P i j + Q i j) ≤ 1 := fun i ↦ by
    have hrow : ((T + P + Q) *ᵥ (1 : Fin (s + 1) → ℝ)) i =
        ((1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) *ᵥ (1 : Fin (s + 1) → ℝ)) i := by
      rw [hTPQ]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hrow
    simp only [Pi.add_apply, Pi.one_apply, Matrix.mulVec, dotProduct, mul_one] at hrow
    have hTe_i : 0 ≤ ∑ j : Fin (s + 1), T i j := by
      simpa [Matrix.mulVec, dotProduct, mul_one] using hTe i
    have hsum : ∑ j : Fin (s + 1), (P i j + Q i j) =
        (∑ j : Fin (s + 1), P i j) + ∑ j : Fin (s + 1), Q i j := Finset.sum_add_distrib
    linarith
  have hD_row_lt : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), D i j) < 1 := fun i ↦ by
    let m := max α β
    have hm_lt : m < 1 := max_lt hα_lt hβ_lt
    have hm_nn : 0 ≤ m := le_trans hα (le_max_left α β)
    have hle : ∑ j : Fin (s + 1), D i j ≤ m * ∑ j : Fin (s + 1), (P i j + Q i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : α * P i j ≤ m * P i j := mul_le_mul_of_nonneg_right (le_max_left α β) (hPnn i j)
      have h2 : β * Q i j ≤ m * Q i j := mul_le_mul_of_nonneg_right (le_max_right α β) (hQnn i j)
      linarith
    have hmul_le : m * ∑ j : Fin (s + 1), (P i j + Q i j) ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (hPQ_sum_le i) hm_nn
    linarith
  have hD_row_le : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), D i j) ≤ 1 :=
    fun i ↦ (hD_row_lt i).le
  have hUnit_D : IsUnit (1 - D) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hne_univ : (Finset.univ : Finset (Fin (s + 1))).Nonempty :=
      ⟨0, Finset.mem_univ 0⟩
    obtain ⟨iMax, _, hiMax⟩ := Finset.univ.exists_max_image (fun i ↦ |v i|) hne_univ
    have hv_pos : 0 < |v iMax| := by
      by_contra hle
      have h0 : |v iMax| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      apply hv_ne; ext i
      exact abs_eq_zero.mp (le_antisymm ((hiMax i (Finset.mem_univ i)).trans h0.le) (abs_nonneg _))
    have hmul_eq : v iMax = (D *ᵥ v) iMax := by
      have h0 := congrFun hv_zero iMax
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply] at h0
      linarith
    have hbound : |v iMax| ≤ (∑ j : Fin (s + 1), D iMax j) * |v iMax| := by
      calc |v iMax| = |∑ j : Fin (s + 1), D iMax j * v j| := by
            simpa [Matrix.mulVec, dotProduct] using congrArg abs hmul_eq
        _ ≤ ∑ j : Fin (s + 1), |D iMax j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (s + 1), D iMax j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hD_nn iMax j)]
        _ ≤ ∑ j : Fin (s + 1), D iMax j * |v iMax| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hiMax j (Finset.mem_univ j)) (hD_nn iMax j)
        _ = (∑ j : Fin (s + 1), D iMax j) * |v iMax| := (Finset.sum_mul _ _ _).symm
    have hlt : (∑ j : Fin (s + 1), D iMax j) * |v iMax| < 1 * |v iMax| :=
      mul_lt_mul_of_pos_right (hD_row_lt iMax) hv_pos
    linarith
  have hID_nn : ∀ i j : Fin (s + 1), 0 ≤ (1 - D)⁻¹ i j := fun i j ↦ by
    let f : Fin (s + 1) → ℝ := fun k ↦ -((1 - D)⁻¹ k j)
    have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp hUnit_D
    have hf : ∀ k : Fin (s + 1), f k ≤ (D *ᵥ f) k := fun k ↦ by
      have hmul : ((1 - D) * (1 - D)⁻¹) k j = (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) k j := by
        rw [Matrix.mul_nonsing_inv _ hdetD]
      have hle_zero : -((1 - D) * (1 - D)⁻¹) k j ≤ 0 := by
        rw [hmul]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Matrix.one_apply_ne hkj]
      have hsub : ((1 - D) *ᵥ f) k = f k - (D *ᵥ f) k := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hneg : ((1 - D) *ᵥ f) k = -((1 - D) * (1 - D)⁻¹) k j := by
        simp only [Matrix.mulVec, dotProduct, f, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib]
      linarith
    have hnonpos := nonpos_of_le_mulVec_of_isUnit_one_sub hD_nn hD_row_le hUnit_D hf i
    dsimp [f] at hnonpos
    linarith
  have hT_prod : T * L_SD = 1 - D := by
    have hS1 : rSD • (T * M.augS) = (rSD / r) • (P + κ • Q) := by
      rw [hPQ_S, smul_smul, show (rSD / r) * r = rSD by have := hr.ne'; field_simp]
    have hSd1 : (rSD ^ 2 / KSD ^ 2) • (T * M.augSdot) =
        ((rSD ^ 2 * κ ^ 2) / (2 * r ^ 2 * KSD ^ 2)) • Q := by
      dsimp [Q]; rw [smul_smul]
      have hκne := hκ.ne'; have hrne := hr.ne'; have hKne := hKSD.ne'
      congr 1; field_simp
    calc T * L_SD
        = T + rSD • (T * M.augS) + (rSD ^ 2 / KSD ^ 2) • (T * M.augSdot) := by
          simp [L_SD, Matrix.mul_add]
      _ = (1 - P - Q) + (rSD / r) • (P + κ • Q) +
            ((rSD ^ 2 * κ ^ 2) / (2 * r ^ 2 * KSD ^ 2)) • Q := by
          have hT' : T = 1 - P - Q := eq_sub_of_add_eq (eq_sub_of_add_eq (by
            calc T + Q + P = T + P + Q := by abel
              _ = 1 := hTPQ))
          rw [hS1, hSd1, ← hT']
      _ = 1 - D := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D, α, β]
          ring
  have hL_SD_eq : L_SD = L_TS * (1 - D) := by
    have hdetTS := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    calc L_SD = (L_TS * T) * L_SD := by
          rw [Matrix.mul_nonsing_inv _ hdetTS, Matrix.one_mul]
      _ = L_TS * (T * L_SD) := Matrix.mul_assoc _ _ _
      _ = L_TS * (1 - D) := by rw [hT_prod]
  have hUnit_SD : IsUnit L_SD := by
    rw [hL_SD_eq]
    exact hUnit.mul hUnit_D
  have hTSD_eq : TSD = (1 - D)⁻¹ * T := by
    have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp hUnit_D
    have hdetSD := (Matrix.isUnit_iff_isUnit_det _).mp hUnit_SD
    have hmul : (1 - D)⁻¹ * T * L_SD = 1 := by
      rw [Matrix.mul_assoc, hT_prod, Matrix.nonsing_inv_mul _ hdetD]
    calc TSD = 1 * TSD := (Matrix.one_mul _).symm
      _ = ((1 - D)⁻¹ * T * L_SD) * TSD := by rw [hmul]
      _ = (1 - D)⁻¹ * T * (L_SD * TSD) := Matrix.mul_assoc _ _ _
      _ = (1 - D)⁻¹ * T := by rw [Matrix.mul_nonsing_inv _ hdetSD, Matrix.mul_one]
  rw [satisfiesSDMatrixConds_iff]
  refine ⟨hKSD, hrSD, ?_, ?_, ?_, ?_⟩
  · simpa [L_SD, add_assoc] using hUnit_SD
  · intro i
    change 0 ≤ (TSD *ᵥ 1) i
    rw [hTSD_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hID_nn i m) (hTe m)
  · intro i j
    change 0 ≤ (rSD • (TSD * M.augS)) i j
    have hmat : rSD • (TSD * M.augS) = (1 - D)⁻¹ * ((rSD / r) • (P + κ • Q)) := by
      rw [hTSD_eq, Matrix.mul_assoc, ← Matrix.mul_smul, hPQ_S, smul_smul,
        show (rSD / r) * r = rSD by have := hr.ne'; field_simp]
    rw [hmat, Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hID_nn i m) ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hrSD.le hr.le)
      (add_nonneg (hPnn m j) (mul_nonneg hκ.le (hQnn m j)))
  · intro i j
    change 0 ≤ ((rSD ^ 2 / KSD ^ 2) • (TSD * M.augSdot)) i j
    have hmat : (rSD ^ 2 / KSD ^ 2) • (TSD * M.augSdot) =
        (1 - D)⁻¹ * ((1 / 2 : ℝ) • Q) := by
      have hκne := hκ.ne'; have hrne := hr.ne'; have hKne := hKSD.ne'
      have hc : (rSD ^ 2 / KSD ^ 2) = (1 / 2 : ℝ) * (2 * r ^ 2 / κ ^ 2) := by
        dsimp [rSD, KSD]; field_simp
      rw [hTSD_eq, Matrix.mul_assoc, ← Matrix.mul_smul]
      congr 1; dsimp [Q]; rw [smul_smul, hc]
    rw [hmat, Matrix.mul_apply]
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (hID_nn i m) ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hQnn m j)

private lemma method2s4p_augS_entries :
    method2s4p.augS = !![0, 0, 0; (1 / 2 : ℝ), 0, 0; 1, 0, 0] ∧
      method2s4p.augSdot = !![0, 0, 0; (1 / 8 : ℝ), 0, 0; (1 / 6 : ℝ), (1 / 3 : ℝ), 0] := by
  have hS01 : (0 : Fin 3) ≤ 1 := by decide
  have hS02 : (0 : Fin 3) ≤ 2 := by decide
  have hS12 : (1 : Fin 3) ≤ 2 := by decide
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit le_rfl).1
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS01).1
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS02).1
  · exact (method2s4p.augS_castSucc_castSucc 1 0).trans (by simp [method2s4p_def])
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit le_rfl).1
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS12).1
  · exact (method2s4p.augS_last_castSucc 0).trans (by simp [method2s4p_def])
  · exact (method2s4p.augS_last_castSucc 1).trans (by simp [method2s4p_def])
  · exact method2s4p.augS_last_right (Fin.last 2)
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit le_rfl).2
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS01).2
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS02).2
  · exact (method2s4p.augSdot_castSucc_castSucc 1 0).trans (by simp [method2s4p_def])
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit le_rfl).2
  · exact (method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hS12).2
  · exact (method2s4p.augSdot_last_castSucc 0).trans (by simp [method2s4p_def])
  · exact (method2s4p.augSdot_last_castSucc 1).trans (by simp [method2s4p_def])
  · exact method2s4p.augSdot_last_right (Fin.last 2)

/-- Positive separation witness: `method2s4p` satisfies `SatisfiesSDMatrixConds` at `K = 1`
and `r = 1 / 2`. -/
theorem method2s4p_satisfiesSDMatrixConds :
    SatisfiesSDMatrixConds method2s4p 1 (1 / 2) := by
  have hL_str : ((1 / 2 : ℝ) • method2s4p.augS +
      ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot).IsStrictlyLower :=
    Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ by
      obtain ⟨hS, hSd⟩ := method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hij
      simp [hS, hSd]
  obtain ⟨hS_mat, hSd_mat⟩ := method2s4p_augS_entries
  let T0 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, 0, 0; (-9 / 32 : ℝ), 1, 0; (-199 / 384 : ℝ), (-1 / 12 : ℝ), 1]
  have hT_eq : (1 + (1 / 2 : ℝ) • method2s4p.augS +
      ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot)⁻¹ = T0 := by
    have hcancel := one_add_inv_mul_cancel hL_str
    have h1 : (1 + (1 / 2 : ℝ) • method2s4p.augS +
        ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot) * T0 = 1 := by
      rw [hS_mat, hSd_mat]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T0, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    have h2 : (1 + ((1 / 2 : ℝ) • method2s4p.augS +
        ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot))⁻¹ *
        (1 + ((1 / 2 : ℝ) • method2s4p.augS +
        ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot)) = 1 := hcancel.1
    rw [← add_assoc] at h2
    calc (1 + (1 / 2 : ℝ) • method2s4p.augS +
            ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot)⁻¹
        = _ * 1 := (Matrix.mul_one _).symm
      _ = _ * ((1 + (1 / 2 : ℝ) • method2s4p.augS +
            ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2) • method2s4p.augSdot) * T0) := by rw [h1]
      _ = (_ * _) * T0 := (Matrix.mul_assoc _ _ _).symm
      _ = T0 := by rw [h2, Matrix.one_mul]
  rw [satisfiesSDMatrixConds_iff]
  refine ⟨zero_lt_one, by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa only [add_assoc] using
      method2s4p.isUnit_one_add_augS_add_augSdot method2s4p_isExplicit (1 / 2)
        ((1 / 2 : ℝ) ^ 2 / (1 : ℝ) ^ 2)
  · intro i
    rw [hT_eq]
    fin_cases i <;> simp [T0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i j
    rw [hT_eq, hS_mat]
    fin_cases i <;> fin_cases j <;> simp [T0]
    norm_num
  · intro i j
    rw [hT_eq, hSd_mat]
    fin_cases i <;> fin_cases j <;> simp [T0]
    norm_num

/-- Strict separation (negative half): `method2s4p` fails `SatisfiesTSMatrixConds` for EVERY
`κ > 0` and `r > 0`, because entry `(2, 1)` of `r T (S - (2 r / κ) Sdot)` equals
`-2 r^2 / (3 κ) < 0`. -/
theorem not_method2s4p_satisfiesTSMatrixConds {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ¬ SatisfiesTSMatrixConds method2s4p κ r := by
  intro hTS
  rcases satisfiesTSMatrixConds_iff.mp hTS with ⟨_, _, _, _, hP, _⟩
  have h21 := hP (Fin.last 2) (Fin.castSucc 1)
  have hT_diag : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + r • method2s4p.augS +
      ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • method2s4p.augSdot)⁻¹ (Fin.last 2) (Fin.last 2) = 1 := by
    have hL : (r • method2s4p.augS +
        ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • method2s4p.augSdot).IsStrictlyLower :=
      Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ by
        obtain ⟨hS, hSd⟩ := method2s4p.augS_eq_zero_of_le method2s4p_isExplicit hij
        simp [hS, hSd]
    simpa [add_assoc] using inv_one_add_diag_eq_one_of_isStrictlyLower hL (Fin.last 2)
  obtain ⟨hS_mat, hSd_mat⟩ := method2s4p_augS_entries
  have hcalc : (r • (((1 : Matrix (Fin 3) (Fin 3) ℝ) + r • method2s4p.augS +
      ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • method2s4p.augSdot)⁻¹ *
      (method2s4p.augS - (2 * r / κ) • method2s4p.augSdot))) (Fin.last 2) (Fin.castSucc 1) =
      -(2 * r ^ 2 / (3 * κ)) := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
      smul_eq_mul]
    rw [show Fin.last 2 = (2 : Fin 3) from rfl] at hT_diag
    rw [show Fin.castSucc (1 : Fin 2) = (1 : Fin 3) from rfl,
      show Fin.last 2 = (2 : Fin 3) from rfl]
    have hS01 : method2s4p.augS 0 1 = 0 := by rw [hS_mat]; rfl
    have hS11 : method2s4p.augS 1 1 = 0 := by rw [hS_mat]; rfl
    have hS21 : method2s4p.augS 2 1 = 0 := by rw [hS_mat]; rfl
    have hSd01 : method2s4p.augSdot 0 1 = 0 := by rw [hSd_mat]; rfl
    have hSd11 : method2s4p.augSdot 1 1 = 0 := by rw [hSd_mat]; rfl
    have hSd21 : method2s4p.augSdot 2 1 = 1 / 3 := by rw [hSd_mat]; rfl
    rw [hS01, hS11, hS21, hSd01, hSd11, hSd21, hT_diag]
    ring
  rw [hcalc] at h21
  have hneg : -(2 * r ^ 2 / (3 * κ)) < 0 := by
    have : 0 < 2 * r ^ 2 / (3 * κ) := by positivity
    linarith
  linarith

end Theorem2

end Papers.arxiv_2412_15142
