module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_21890.DiscreteMultiDim

/-!
# Multi-Dimensional Discrete Lyapunov Decay

This module proves the single-direction slice dissipation bound, polynomial directional/time
recursion, and exponential multi-dimensional discrete Lyapunov decay theorem of Herty, Hinzmann,
Müller, and Thein (`arXiv:2410.21890v1`, Theorem 2.7 and Section 3.2). The 2D control
counterexample, Section 4.2 quadrature / EoC identities, and 2D benchmark live in
`Papers.arxiv_2410_21890.DiscreteMultiDimBenchmark`.

## Main declarations

* `Papers.arxiv_2410_21890.discLyapunovMD_stage_step`: single-direction multi-dimensional Lyapunov
  dissipation bound
  $\mathcal{L}(w_{\mathrm{post}}) \le (1 - (C_L / d)\Delta t)\mathcal{L}(w_{\mathrm{pre}})
  + \Delta t\,\mathcal{R}^k$.
* `Papers.arxiv_2410_21890.discLyapunovMD_poly_decay`,
  `Papers.arxiv_2410_21890.decay_discLyapunovMD`,
  `Papers.arxiv_2410_21890.decay_discLyapunovMD_wStage`: polynomial and exponential discrete
  Lyapunov decay theorems for any stage sequence and for `wStage`.

## Source correspondence

* Section 2.2, Theorem 2.7, and Section 3.2
  (`\label{subsec:Analysis-multiD}`, lines 1210–1286):
  `discLyapunovMD_stage_step`, `discLyapunovMD_poly_decay`, `decay_discLyapunovMD`,
  `decay_discLyapunovMD_wStage`.

## Formalization Notes

* In Theorem 2.7, equation `\label{eq:Bed_u_discr-multid}` writes the start-of-step state
  $w^n_{\mathbf{j} \pm (M_k + 1)\mathbf{e}_k}$ on the outflow right-hand side instead of the
  pre-sweep stage state $w^{n,k-1}_{\mathbf{j} \pm (M_k + 1)\mathbf{e}_k}$ from
  `\label{eq:ed_BC_discr-multid}`. `decay_discLyapunovMD` formalizes the repaired bound under
  the pre-sweep stage state $w^{n,k-1}$; see `DiscreteMultiDimBenchmark.lean` for the
  counterexample to the literal $w^n$ condition.
* In Theorem 2.7, equation `\label{eq:discr_decay_rate-multid}` writes $k = 1, \dots, d$ (line
  746) with residual $\mathcal{R}^{n-i, d-k}$ matching lines 1245–1276 (`Fin.rev k` in 0-based
  `Fin d`).
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set
open scoped BigOperators

section MultiDimDecay

variable {d : ℕ}

private lemma sum_Icc_succ_sub_pred_MD (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (f (i + 1) - f (i - 1)) =
      -f 0 - f 1 + f m + f (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero =>
    simp
    ring
  | succ r ih =>
    have hr1 : 1 ≤ 1 + r := Nat.le_add_right 1 r
    have hins : Finset.Icc 1 (1 + (r + 1)) = insert (1 + r + 1) (Finset.Icc 1 (1 + r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 1 + r + 1 ∉ Finset.Icc 1 (1 + r) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih hr1]
    simp only [Nat.add_sub_cancel]
    have : 1 + (r + 1) = 1 + r + 1 := by omega
    rw [this]
    ring

private lemma sum_Icc_succ_add_pred_MD (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (f (i + 1) + f (i - 1)) =
      2 * (∑ i ∈ Finset.Icc 1 m, f i) + f 0 - f 1 - f m + f (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero =>
    simp
    ring
  | succ r ih =>
    have hr1 : 1 ≤ 1 + r := Nat.le_add_right 1 r
    have hins : Finset.Icc 1 (1 + (r + 1)) = insert (1 + r + 1) (Finset.Icc 1 (1 + r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 1 + r + 1 ∉ Finset.Icc 1 (1 + r) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih hr1]
    simp only [Nat.add_sub_cancel]
    have : 1 + (r + 1) = 1 + r + 1 := by omega
    rw [this]
    ring

/-- One-dimensional slice dissipation inequality along coordinate direction $k$. -/
private lemma sliceLyapunovMD_step_le {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {dt : ℝ} (hdt : 0 < dt) {a q : Fin d → ℝ} {C_L : ℝ}
    {μComp : Fin d → ℝ → ℝ} (k : Fin d) (ha : a k ≠ 0)
    (hDiff : Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    {wPre wPost uDir : (Fin d → ℕ) → ℝ}
    {jRest : {l : Fin d // l ≠ k} → ℕ} (hjRest : jRest ∈ sliceBox M k)
    (hScheme : ∀ i ∈ Finset.Icc 1 (M k),
      wPost (insertCoord k jRest i) =
        splitUpdate k (courantRatioMD aBar bBar M dt) a q wPre (insertCoord k jRest i))
    (hGhostL : (0 < a k → wPre (insertCoord k jRest 0) = uDir (insertCoord k jRest 0)) ∧
      (a k < 0 → wPre (insertCoord k jRest 0) = wPre (insertCoord k jRest 1)))
    (hGhostR : (a k < 0 → wPre (insertCoord k jRest (M k + 1)) =
        uDir (insertCoord k jRest (M k + 1))) ∧
      (0 < a k → wPre (insertCoord k jRest (M k + 1)) = wPre (insertCoord k jRest (M k))))
    (hCtrl : if 0 < a k then
        a k * uDir (insertCoord k jRest 0) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k 0)) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k 1))) / 2 ≤
          a k * wPre (insertCoord k jRest (M k + 1)) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k))) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k + 1)))) / 2
      else
        a k * wPre (insertCoord k jRest 0) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k 0)) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k 1))) / 2 ≤
          a k * uDir (insertCoord k jRest (M k + 1)) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k))) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k + 1)))) / 2) :
    sliceLyapunovMD aBar bBar M μComp k wPost jRest ≤
      (1 - C_L / (d : ℝ) * dt) * sliceLyapunovMD aBar bBar M μComp k wPre jRest +
        dt * sliceResidualWithXi aBar bBar M dt a q C_L μComp k
          (taylorXiPlus aBar bBar M a C_L μComp k)
          (taylorXiMinus aBar bBar M a C_L μComp k) wPre uDir jRest := by
  let _ := hjRest
  let dx := meshWidthMD aBar bBar M k
  let lam := courantRatioMD aBar bBar M dt k
  let E := fun j ↦ Real.exp (μComp k (cellCenterCoord aBar bBar M k j))
  let wS := fun j ↦ wPre (insertCoord k jRest j)
  let uS := if 0 < a k then uDir (insertCoord k jRest 0) else uDir (insertCoord k jRest (M k + 1))
  have hdx : 0 < dx := meshWidthMD_pos hab hM k
  have hlam : lam = dt / dx := rfl
  have hM1 : 1 ≤ M k := Nat.succ_le_of_lt (hM k)
  -- Part I: algebraic finite-volume difference identity
  have hPart1 : (sliceLyapunovMD aBar bBar M μComp k wPost jRest -
        sliceLyapunovMD aBar bBar M μComp k wPre jRest) / dt =
      -(∑ i ∈ Finset.Icc 1 (M k), a k * wS i * (wS (i + 1) - wS (i - 1)) * E i) +
        sliceR1 aBar bBar M dt a q μComp k wS := by
    rw [sliceLyapunovMD_def, sliceLyapunovMD_def, ← Finset.sum_sub_distrib, Finset.sum_div,
      sliceR1_def, ← Finset.sum_neg_distrib]
    have hsum1 : 1 / courantRatioMD aBar bBar M dt k *
          ∑ i ∈ Finset.Icc 1 (M k),
            q k * wS i * (wS (i + 1) - 2 * wS i + wS (i - 1)) * E i +
        1 / courantRatioMD aBar bBar M dt k *
          ∑ i ∈ Finset.Icc 1 (M k),
            (-(courantRatioMD aBar bBar M dt k * a k / 2) * (wS (i + 1) - wS (i - 1)) +
              q k / 2 * (wS (i + 1) - 2 * wS i + wS (i - 1))) ^ 2 * E i =
        ∑ i ∈ Finset.Icc 1 (M k),
          (1 / lam * (q k * wS i * (wS (i + 1) - 2 * wS i + wS (i - 1)) * E i) +
            1 / lam * ((-(lam * a k / 2) * (wS (i + 1) - wS (i - 1)) +
              q k / 2 * (wS (i + 1) - 2 * wS i + wS (i - 1))) ^ 2 * E i)) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change 1 / lam * _ = _
      ring
    rw [hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsc := hScheme i hi
    simp only [splitUpdate_def, insertCoord_self, update_insertCoord] at hsc
    rw [hsc]
    have hdt_eq : dx / dt = 1 / lam := by
      rw [hlam]
      field_simp [hdt.ne', hdx.ne']
    have hlam_dt : lam * dx / dt = 1 := by
      rw [hlam]
      field_simp [hdt.ne', hdx.ne']
    calc ((wS i - a k * lam / 2 * (wS (i + 1) - wS (i - 1)) +
          q k / 2 * (wS (i - 1) - 2 * wS i + wS (i + 1))) ^ 2 * E i * dx -
          wS i ^ 2 * E i * dx) / dt
        = -(a k * wS i * (wS (i + 1) - wS (i - 1)) * E i) * (lam * dx / dt) +
            (dx / dt) * (q k * wS i * (wS (i + 1) - 2 * wS i + wS (i - 1)) * E i +
              (-(lam * a k / 2) * (wS (i + 1) - wS (i - 1)) +
                q k / 2 * (wS (i + 1) - 2 * wS i + wS (i - 1))) ^ 2 * E i) := by ring
      _ = _ := by rw [hlam_dt, mul_one, hdt_eq]; ring
  -- Part II: central difference rearrangement and telescoping boundary estimate
  let RE := a k / 2 * ∑ i ∈ Finset.Icc 1 (M k),
    (wS (i + 1) ^ 2 * (E (i + 1) - E i) + wS (i - 1) ^ 2 * (E i - E (i - 1)))
  have hPart2_eq : -(∑ i ∈ Finset.Icc 1 (M k), a k * wS i * (wS (i + 1) - wS (i - 1)) * E i) =
      -(a k / 2 * (-wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 + wS (M k) ^ 2 * E (M k) +
          wS (M k + 1) ^ 2 * E (M k + 1))) + RE + sliceR2 aBar bBar M a μComp k wS := by
    have htele := sum_Icc_succ_sub_pred_MD (fun j ↦ wS j ^ 2 * E j) hM1
    have hcell : ∀ i ∈ Finset.Icc 1 (M k),
        -(a k * wS i * (wS (i + 1) - wS (i - 1)) * E i) =
          -(a k / 2 * (wS (i + 1) ^ 2 * E (i + 1) - wS (i - 1) ^ 2 * E (i - 1))) +
            a k / 2 * (wS (i + 1) ^ 2 * (E (i + 1) - E i) + wS (i - 1) ^ 2 * (E i - E (i - 1))) +
            a k / 2 * (E i * (wS (i + 1) - wS (i - 1)) * (wS (i + 1) - 2 * wS i + wS (i - 1))) := by
      intro _ _
      ring
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl hcell, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, htele,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sliceR2_def]
    dsimp [RE, E]
    ring
  have hBdry : -(a k / 2 * (-wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 + wS (M k) ^ 2 * E (M k) +
      wS (M k + 1) ^ 2 * E (M k + 1))) ≤ sliceRu aBar bBar M a μComp k wS uS := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hnpos : ¬ 0 < a k := not_lt.mpr hneg.le
      have hw0 : wS 0 = wS 1 := hGhostL.2 hneg
      have hwM1 : wS (M k + 1) = uS := by
        dsimp [wS, uS]
        rw [ite_eq_right hnpos]
        exact hGhostR.1 hneg
      rw [ite_eq_right hnpos] at hCtrl
      rw [sliceRu_def]
      dsimp [E]
      rw [ite_eq_right hnpos, ← hw0, hwM1]
      change _ ≤ _
      have hCtrl' : a k * wS 0 ^ 2 * (E 0 + E 1) / 2 ≤
          a k * uS ^ 2 * (E (M k) + E (M k + 1)) / 2 := by
        simpa [wS, uS, E, ite_eq_right hnpos] using hCtrl
      linarith
    · have hw0 : wS 0 = uS := by
        dsimp [wS, uS]
        rw [ite_eq_left hpos]
        exact hGhostL.1 hpos
      have hwM1 : wS (M k) = wS (M k + 1) := (hGhostR.2 hpos).symm
      rw [ite_eq_left hpos] at hCtrl
      rw [sliceRu_def]
      dsimp [E]
      rw [ite_eq_left hpos, hw0, hwM1]
      have hCtrl' : a k * uS ^ 2 * (E 0 + E 1) / 2 ≤
          a k * wS (M k + 1) ^ 2 * (E (M k) + E (M k + 1)) / 2 := by
        simpa [wS, uS, E, ite_eq_left hpos] using hCtrl
      linarith
  -- Part III: third-order Taylor expansion of E(i+1) - E(i) and E(i) - E(i-1)
  have hPart3 : RE = -(C_L / (d : ℝ)) * sliceLyapunovMD aBar bBar M μComp k wPre jRest +
      sliceR0 aBar bBar M C_L μComp k wS * dx +
      sliceRE1 aBar bBar M a C_L μComp k wS * dx ^ 2 +
      sliceRE2 M a C_L μComp k (taylorXiPlus aBar bBar M a C_L μComp k)
        (taylorXiMinus aBar bBar M a C_L μComp k) wS * dx ^ 3 := by
    have hEach : ∀ i ∈ Finset.Icc 1 (M k),
        a k / 2 * (wS (i + 1) ^ 2 * (E (i + 1) - E i) + wS (i - 1) ^ 2 * (E i - E (i - 1))) =
          -(C_L / (d : ℝ)) / 2 * dx * (wS (i + 1) ^ 2 * E (i + 1) + wS (i - 1) ^ 2 * E (i - 1)) -
            (C_L / (d : ℝ)) ^ 2 / (4 * a k) * dx ^ 2 *
              (wS (i + 1) ^ 2 * E (i + 1) - wS (i - 1) ^ 2 * E (i - 1)) -
            1 / 12 * (C_L / (d : ℝ)) ^ 3 / a k ^ 2 * dx ^ 3 *
              (wS (i + 1) ^ 2 * Real.exp (μComp k (taylorXiPlus aBar bBar M a C_L μComp k i)) +
                wS (i - 1) ^ 2 *
                  Real.exp (μComp k (taylorXiMinus aBar bBar M a C_L μComp k i))) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hP := (taylorXiPlus_spec hab hM k ha hDiff hMuDeriv i).2
      have hM_spec := (taylorXiMinus_spec hab hM k ha hDiff hMuDeriv hi1).2
      dsimp [E, dx] at hP hM_spec ⊢
      rw [hP, hM_spec]
      field_simp [ha]
      ring
    rw [show RE = ∑ i ∈ Finset.Icc 1 (M k),
        a k / 2 * (wS (i + 1) ^ 2 * (E (i + 1) - E i) + wS (i - 1) ^ 2 * (E i - E (i - 1))) from
      Finset.mul_sum _ _ _, Finset.sum_congr rfl hEach]
    have hsum_add : ∑ x ∈ Finset.Icc 1 (M k), (wS (x + 1) ^ 2 * E (x + 1) +
          wS (x - 1) ^ 2 * E (x - 1)) =
        2 * (∑ i ∈ Finset.Icc 1 (M k), wS i ^ 2 * E i) + wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 -
          wS (M k) ^ 2 * E (M k) + wS (M k + 1) ^ 2 * E (M k + 1) :=
      sum_Icc_succ_add_pred_MD (fun j ↦ wS j ^ 2 * E j) hM1
    have hsum_sub : ∑ x ∈ Finset.Icc 1 (M k), (wS (x + 1) ^ 2 * E (x + 1) -
          wS (x - 1) ^ 2 * E (x - 1)) =
        -(wS 0 ^ 2 * E 0) - wS 1 ^ 2 * E 1 + wS (M k) ^ 2 * E (M k) +
          wS (M k + 1) ^ 2 * E (M k + 1) := by
      simpa using sum_Icc_succ_sub_pred_MD (fun j ↦ wS j ^ 2 * E j) hM1
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hsum_add' : ∑ x ∈ Finset.Icc 1 (M k), wS (x + 1) ^ 2 * E (x + 1) +
          ∑ x ∈ Finset.Icc 1 (M k), wS (x - 1) ^ 2 * E (x - 1) =
        2 * (∑ i ∈ Finset.Icc 1 (M k), wS i ^ 2 * E i) + wS 0 ^ 2 * E 0 - wS 1 ^ 2 * E 1 -
          wS (M k) ^ 2 * E (M k) + wS (M k + 1) ^ 2 * E (M k + 1) := by
      simpa [← Finset.sum_add_distrib] using hsum_add
    have hsum_sub' : ∑ x ∈ Finset.Icc 1 (M k), wS (x + 1) ^ 2 * E (x + 1) +
          -∑ x ∈ Finset.Icc 1 (M k), wS (x - 1) ^ 2 * E (x - 1) =
        -(wS 0 ^ 2 * E 0) - wS 1 ^ 2 * E 1 + wS (M k) ^ 2 * E (M k) +
          wS (M k + 1) ^ 2 * E (M k + 1) := by
      simpa [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] using hsum_sub
    rw [hsum_add', hsum_sub', ← Finset.sum_add_distrib]
    have hL : sliceLyapunovMD aBar bBar M μComp k wPre jRest =
        (∑ i ∈ Finset.Icc 1 (M k), wS i ^ 2 * E i) * dx := by
      rw [sliceLyapunovMD_def, Finset.sum_mul]
    rw [hL, sliceR0_def, sliceRE1_def, sliceRE2_def]
    dsimp [E, dx]
    simp only [sub_eq_add_neg, mul_add, add_mul, neg_add]
    ring
  have hCombined : (sliceLyapunovMD aBar bBar M μComp k wPost jRest -
        sliceLyapunovMD aBar bBar M μComp k wPre jRest) / dt ≤
      -(C_L / (d : ℝ)) * sliceLyapunovMD aBar bBar M μComp k wPre jRest +
        sliceResidualWithXi aBar bBar M dt a q C_L μComp k
          (taylorXiPlus aBar bBar M a C_L μComp k)
          (taylorXiMinus aBar bBar M a C_L μComp k) wPre uDir jRest := by
    rw [hPart1, hPart2_eq, hPart3, sliceResidualWithXi_def]
    dsimp [dx, wS, uS]
    linarith
  have hmul := (div_le_iff₀ hdt).mp hCombined
  linarith

/-- Single-direction multi-dimensional Lyapunov dissipation step:
$\mathcal{L}(w_{\mathrm{post}}) \le (1 - (C_L / d)\Delta t)\mathcal{L}(w_{\mathrm{pre}}) +
\Delta t\,\mathcal{R}^k$. -/
theorem discLyapunovMD_stage_step {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {dt : ℝ} (hdt : 0 < dt) {a q : Fin d → ℝ} {C_L : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {μComp : Fin d → ℝ → ℝ}
    (hMu : ∀ x, μ x = separableMu μComp x)
    (k : Fin d) (ha : a k ≠ 0)
    (hDiff : Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    {wPre wPost uDir : (Fin d → ℕ) → ℝ}
    (hScheme : ∀ j ∈ interiorBox M,
      wPost j = splitUpdate k (courantRatioMD aBar bBar M dt) a q wPre j)
    (hGhostL : ∀ j ∈ ghostLeft M k,
      (0 < a k → wPre j = uDir j) ∧ (a k < 0 → wPre j = wPre (Function.update j k 1)))
    (hGhostR : ∀ j ∈ ghostRight M k,
      (a k < 0 → wPre j = uDir j) ∧ (0 < a k → wPre j = wPre (Function.update j k (M k))))
    (hCtrlL : 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * uDir j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wPre (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2)
    (hCtrlR : a k < 0 → ∀ j ∈ ghostRight M k,
      a k * wPre (Function.update j k 0) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 0))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * uDir j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M j))) / 2) :
    discLyapunovMD aBar bBar M μ wPost ≤
      (1 - C_L / (d : ℝ) * dt) * discLyapunovMD aBar bBar M μ wPre +
        dt * stageResidualMD aBar bBar M dt a q C_L μComp wPre uDir k := by
  rw [discLyapunovMD_eq_sum_slice hab hM hMu k wPost,
    discLyapunovMD_eq_sum_slice hab hM hMu k wPre, stageResidualMD_def, stageResidualMDWithXi_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun jRest hjRest ↦ ?_
  have hjL : insertCoord k jRest 0 ∈ ghostLeft M k := by
    refine ⟨insertCoord_self k jRest 0, fun l hl ↦ ?_⟩
    rw [mem_sliceBox_iff] at hjRest
    simpa [hl] using hjRest ⟨l, hl⟩
  have hjR : insertCoord k jRest (M k + 1) ∈ ghostRight M k := by
    refine ⟨insertCoord_self k jRest (M k + 1), fun l hl ↦ ?_⟩
    rw [mem_sliceBox_iff] at hjRest
    simpa [hl] using hjRest ⟨l, hl⟩
  have htw : 0 < transverseWeight aBar bBar M μComp k jRest :=
    transverseWeight_pos aBar bBar M μComp k jRest
  have hvol : 0 ≤ cellVol aBar bBar M / meshWidthMD aBar bBar M k *
      transverseWeight aBar bBar M μComp k jRest :=
    mul_nonneg (div_nonneg (cellVol_pos hab hM).le (meshWidthMD_pos hab hM k).le) htw.le
  have hSliceCtrl : if 0 < a k then
        a k * uDir (insertCoord k jRest 0) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k 0)) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k 1))) / 2 ≤
          a k * wPre (insertCoord k jRest (M k + 1)) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k))) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k + 1)))) / 2
      else
        a k * wPre (insertCoord k jRest 0) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k 0)) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k 1))) / 2 ≤
          a k * uDir (insertCoord k jRest (M k + 1)) ^ 2 *
            (Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k))) +
              Real.exp (μComp k (cellCenterCoord aBar bBar M k (M k + 1)))) / 2 := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hnpos : ¬ 0 < a k := not_lt.mpr hneg.le
      rw [ite_eq_right hnpos]
      have hc := hCtrlR hneg (insertCoord k jRest (M k + 1)) hjR
      simp only [update_insertCoord, hMu, exp_separableMu_insertCoord] at hc
      nlinarith
    · rw [ite_eq_left hpos]
      have hc := hCtrlL hpos (insertCoord k jRest 0) hjL
      simp only [update_insertCoord, hMu, exp_separableMu_insertCoord] at hc
      nlinarith
  have hSlice := sliceLyapunovMD_step_le hab hM hdt k ha hDiff hMuDeriv hjRest
    (fun i hi ↦ hScheme (insertCoord k jRest i) (by
      rw [mem_interiorBox_iff]
      intro l
      by_cases hlk : l = k
      · subst hlk
        simpa using Finset.mem_Icc.mp hi
      · rw [mem_sliceBox_iff] at hjRest
        simpa [hlk] using hjRest ⟨l, hlk⟩))
    (by
      have hg := hGhostL (insertCoord k jRest 0) hjL
      simpa only [update_insertCoord] using hg)
    (by
      have hg := hGhostR (insertCoord k jRest (M k + 1)) hjR
      simpa only [update_insertCoord] using hg)
    hSliceCtrl
  have hmul := mul_le_mul_of_nonneg_left hSlice hvol
  linarith

/-- Generic $d$-stage directional affine recursion helper: if
$L_{k+1} \le \alpha L_k + \Delta t R_k$ with $\alpha \ge 0$, then
$L_d \le \alpha^d L_0 + \Delta t \sum_{k : \mathrm{Fin}\,d} \alpha^k R_{\mathrm{rev}\,k}$. -/
private lemma directional_affine_recursion {α dt : ℝ} (hα : 0 ≤ α)
    (L : Fin (d + 1) → ℝ) (R : Fin d → ℝ)
    (hstep : ∀ k : Fin d, L k.succ ≤ α * L k.castSucc + dt * R k) :
    L (Fin.last d) ≤ α ^ d * L 0 + dt * ∑ k : Fin d, α ^ (k : ℕ) * R (Fin.rev k) := by
  have hgen : ∀ m : ℕ, (hm : m ≤ d) →
      L ⟨m, Nat.lt_succ_of_le hm⟩ ≤
        α ^ m * L 0 +
          dt * ∑ r : Fin m, α ^ (r : ℕ) * R ⟨m - 1 - (r : ℕ), by omega⟩ := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hm' : m ≤ d := Nat.le_of_succ_le hm
      let km : Fin d := ⟨m, hm⟩
      have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (d + 1)) = km.succ := rfl
      have hcast : (⟨m, Nat.lt_succ_of_le hm'⟩ : Fin (d + 1)) = km.castSucc := rfl
      rw [hsucc]
      have h1 := hstep km
      rw [← hcast] at h1
      have h2 := mul_le_mul_of_nonneg_left (ih hm') hα
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero,
        Fin.val_succ]
      have hsum_eq : α * (dt * ∑ r : Fin m, α ^ (r : ℕ) * R ⟨m - 1 - (r : ℕ), by omega⟩) =
          dt * ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩ := by
        rw [← mul_assoc, mul_comm α dt, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hidx : (⟨m - 1 - (x : ℕ), by omega⟩ : Fin d) = ⟨m - ((x : ℕ) + 1), by omega⟩ := by
          ext
          dsimp
          omega
        rw [hidx, pow_succ]
        ring
      have hrw : (⟨m, hm⟩ : Fin d) = km := rfl
      have hrw' : R km + ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩ =
          R ⟨m, hm⟩ + ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩ := by
        rw [hrw]
      have hcomb : L km.succ ≤
          α ^ (m + 1) * L 0 +
            dt * (R ⟨m, hm⟩ +
              ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩) := by
        calc L km.succ ≤ α * L ⟨m, Nat.lt_succ_of_le hm'⟩ + dt * R km := h1
          _ ≤ α * (α ^ m * L 0 +
                dt * ∑ r : Fin m, α ^ (r : ℕ) * R ⟨m - 1 - (r : ℕ), by omega⟩) + dt * R km :=
              by linarith [h2]
          _ = α ^ (m + 1) * L 0 +
                dt * (R km + ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩) := by
              rw [mul_add, hsum_eq, pow_succ]
              ring
          _ = α ^ (m + 1) * L 0 +
                dt * (R ⟨m, hm⟩ +
                  ∑ x : Fin m, α ^ ((x : ℕ) + 1) * R ⟨m - ((x : ℕ) + 1), by omega⟩) := by
              rw [hrw']
      exact hcomb
  have hd := hgen d le_rfl
  change L (Fin.last d) ≤ α ^ d * L 0 + dt * ∑ k : Fin d, α ^ (k : ℕ) * R (Fin.rev k)
  calc L (Fin.last d) ≤ α ^ d * L 0 +
        dt * ∑ r : Fin d, α ^ (r : ℕ) * R ⟨d - 1 - (r : ℕ), by omega⟩ := hd
    _ = α ^ d * L 0 + dt * ∑ k : Fin d, α ^ (k : ℕ) * R (Fin.rev k) := by
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrev : (⟨d - 1 - (k : ℕ), by omega⟩ : Fin d) = Fin.rev k := by
        ext
        simp [Fin.val_rev]
        omega
      rw [hrev]

/-- Generic multi-step time recursion helper: if $A_{m+1} \le \alpha^d A_m + \Delta t S_m$ with
$\alpha \ge 0$, then
$A_n \le \alpha^{n d} A_0 + \Delta t \sum_{i \in \mathrm{Icc}\,1\,n} \alpha^{(i-1)d} S_{n-i}$. -/
private lemma time_affine_recursion {α dt : ℝ} (hα : 0 ≤ α)
    (A : ℕ → ℝ) (R : ℕ → Fin d → ℝ)
    (hstep : ∀ m, A (m + 1) ≤ α ^ d * A m + dt * ∑ k : Fin d, α ^ (k : ℕ) * R m (Fin.rev k))
    (n : ℕ) :
    A n ≤ α ^ (n * d) * A 0 +
      dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
        α ^ ((k : ℕ) + (i - 1) * d) * R (n - i) (Fin.rev k) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 := hstep n
    have hαd : 0 ≤ α ^ d := pow_nonneg hα d
    have h2 := mul_le_mul_of_nonneg_left ih hαd
    have hsplit : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ k : Fin d,
          α ^ ((k : ℕ) + (i - 1) * d) * R (n + 1 - i) (Fin.rev k) =
        (∑ k : Fin d, α ^ (k : ℕ) * R n (Fin.rev k)) +
          ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
            α ^ d * (α ^ ((k : ℕ) + (i - 1) * d) * R (n - i) (Fin.rev k)) := by
      have hbij : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ k : Fin d,
            α ^ ((k : ℕ) + (i - 1) * d) * R (n + 1 - i) (Fin.rev k) =
          ∑ j ∈ Finset.range (n + 1), ∑ k : Fin d,
            α ^ ((k : ℕ) + j * d) * R (n - j) (Fin.rev k) := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨h1i, h2i⟩
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          have := (Finset.mem_Icc.mp hi₁).1
          have := (Finset.mem_Icc.mp hi₂).1
          omega
        · intro j hj
          have hjn := Finset.mem_range.mp hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have h1i := (Finset.mem_Icc.mp hi).1
          have hsub : n + 1 - i = n - (i - 1) := by omega
          rw [hsub]
      rw [hbij, Finset.sum_range_succ', add_comm]
      simp only [zero_mul, add_zero, Nat.sub_zero]
      congr 1
      symm
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1i, h2i⟩
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have := (Finset.mem_Icc.mp hi₁).1
        have := (Finset.mem_Icc.mp hi₂).1
        omega
      · intro j hj
        have hjn := Finset.mem_range.mp hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have h1i := (Finset.mem_Icc.mp hi).1
        have hi_eq : i - 1 + 1 = i := by omega
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hi_eq]
        have hexp : (k : ℕ) + i * d = d + ((k : ℕ) + (i - 1) * d) := by
          have : i * d = d + (i - 1) * d := by
            conv_lhs => rw [← hi_eq]
            ring
          omega
        rw [hexp, pow_add]
        ring
    have hpow : α ^ ((n + 1) * d) = α ^ d * α ^ (n * d) := by
      rw [Nat.succ_mul, add_comm, pow_add]
    have hsum_mul : α ^ d * (dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          α ^ ((k : ℕ) + (i - 1) * d) * R (n - i) (Fin.rev k)) =
        dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          α ^ d * (α ^ ((k : ℕ) + (i - 1) * d) * R (n - i) (Fin.rev k)) := by
      rw [← mul_assoc, mul_comm (α ^ d) dt, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.mul_sum (Finset.univ : Finset (Fin d)) _ (α ^ d)
    rw [hsplit, mul_add, ← hsum_mul, hpow]
    linarith

/-- Polynomial multi-dimensional discrete Lyapunov decay bound: under the repaired pre-sweep stage
boundary control condition ($w^{n,k-1}$ on the outflow side),
$\mathcal{L}^n \le (1 - (C_L / d)\Delta t)^{nd} \mathcal{L}^0 + \Delta t \sum_{i=1}^n \sum_{k :
\mathrm{Fin}\,d} (1 - (C_L / d)\Delta t)^{k + (i - 1)d} \mathcal{R}^{n-i, \mathrm{rev}\,k}$. -/
theorem discLyapunovMD_poly_decay (hd : 0 < d) {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {dt : ℝ} (hdt : 0 < dt) {a q : Fin d → ℝ} {C_L : ℝ}
    (hCL : 0 < C_L) (hStep : 0 < 1 - C_L * dt)
    {μ : (Fin d → ℝ) → ℝ} {μComp : Fin d → ℝ → ℝ}
    (hMu : ∀ x, μ x = separableMu μComp x)
    (ha : ∀ k, a k ≠ 0)
    (hDiff : ∀ k, Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ k s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    (wS : ℕ → Fin (d + 1) → (Fin d → ℕ) → ℝ)
    (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (hScheme : ∀ m, ∀ k : Fin d, ∀ j ∈ interiorBox M,
      wS m k.succ j = splitUpdate k (courantRatioMD aBar bBar M dt) a q (wS m k.castSucc) j)
    (hSucc : ∀ m, wS (m + 1) 0 = wS m (Fin.last d))
    (hGhostL : ∀ m, ∀ k : Fin d, ∀ j ∈ ghostLeft M k,
      (0 < a k → wS m k.castSucc j = u m k j) ∧
      (a k < 0 → wS m k.castSucc j = wS m k.castSucc (Function.update j k 1)))
    (hGhostR : ∀ m, ∀ k : Fin d, ∀ j ∈ ghostRight M k,
      (a k < 0 → wS m k.castSucc j = u m k j) ∧
      (0 < a k → wS m k.castSucc j = wS m k.castSucc (Function.update j k (M k))))
    (hCtrlL : ∀ m, ∀ k : Fin d, 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wS m k.castSucc (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2)
    (hCtrlR : ∀ m, ∀ k : Fin d, a k < 0 → ∀ j ∈ ghostRight M k,
      a k * wS m k.castSucc (Function.update j k 0) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 0))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M j))) / 2)
    (n : ℕ) :
    discLyapunovMD aBar bBar M μ (wS n 0) ≤
      (1 - C_L / (d : ℝ) * dt) ^ (n * d) * discLyapunovMD aBar bBar M μ (wS 0 0) +
        dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          (1 - C_L / (d : ℝ) * dt) ^ ((k : ℕ) + (i - 1) * d) *
            stageResidualMD aBar bBar M dt a q C_L μComp
              (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k) := by
  have hα : 0 ≤ 1 - C_L / (d : ℝ) * dt := (one_sub_div_mul_pos hd hCL hdt hStep).le
  refine time_affine_recursion hα
    (fun m ↦ discLyapunovMD aBar bBar M μ (wS m 0))
    (fun m k ↦ stageResidualMD aBar bBar M dt a q C_L μComp
      (wS m k.castSucc) (u m k) k)
    (fun m ↦ ?_) n
  rw [hSucc m]
  exact directional_affine_recursion hα
    (fun s ↦ discLyapunovMD aBar bBar M μ (wS m s))
    (fun k ↦ stageResidualMD aBar bBar M dt a q C_L μComp (wS m k.castSucc) (u m k) k)
    (fun k ↦ discLyapunovMD_stage_step hab hM hdt hMu k (ha k) (hDiff k) (hMuDeriv k)
      (hScheme m k) (hGhostL m k) (hGhostR m k) (hCtrlL m k) (hCtrlR m k))

/-- **Multi-dimensional discrete Lyapunov decay theorem (repaired pre-sweep boundary control)**:
along any dimensional-splitting trajectory satisfying the CFL-step condition $1 - C_L \Delta t > 0$,
separable weight ODEs $a_k \mu_k' = -C_L / d$, and pre-sweep stage dissipation inequalities
(`wS m k.castSucc` on the outflow boundary),
$\mathcal{L}^n \le \exp(-C_L n \Delta t)\mathcal{L}^0 + \Delta t \sum_{i=1}^n \sum_{k :
\mathrm{Fin}\,d} \exp(-C_L (k + (i - 1)d)\Delta t / d)\,\mathcal{R}^{n-i, \mathrm{rev}\,k}$. -/
theorem decay_discLyapunovMD (hd : 0 < d) {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {dt : ℝ} (hdt : 0 < dt) {a q : Fin d → ℝ} {C_L : ℝ}
    (hCL : 0 < C_L) (hStep : 0 < 1 - C_L * dt)
    {μ : (Fin d → ℝ) → ℝ} {μComp : Fin d → ℝ → ℝ}
    (hMu : ∀ x, μ x = separableMu μComp x)
    (ha : ∀ k, a k ≠ 0)
    (hDiff : ∀ k, Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ k s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    (wS : ℕ → Fin (d + 1) → (Fin d → ℕ) → ℝ)
    (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (hScheme : ∀ m, ∀ k : Fin d, ∀ j ∈ interiorBox M,
      wS m k.succ j = splitUpdate k (courantRatioMD aBar bBar M dt) a q (wS m k.castSucc) j)
    (hSucc : ∀ m, wS (m + 1) 0 = wS m (Fin.last d))
    (hGhostL : ∀ m, ∀ k : Fin d, ∀ j ∈ ghostLeft M k,
      (0 < a k → wS m k.castSucc j = u m k j) ∧
      (a k < 0 → wS m k.castSucc j = wS m k.castSucc (Function.update j k 1)))
    (hGhostR : ∀ m, ∀ k : Fin d, ∀ j ∈ ghostRight M k,
      (a k < 0 → wS m k.castSucc j = u m k j) ∧
      (0 < a k → wS m k.castSucc j = wS m k.castSucc (Function.update j k (M k))))
    (hCtrlL : ∀ m, ∀ k : Fin d, 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wS m k.castSucc (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2)
    (hCtrlR : ∀ m, ∀ k : Fin d, a k < 0 → ∀ j ∈ ghostRight M k,
      a k * wS m k.castSucc (Function.update j k 0) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 0))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M j))) / 2)
    (n : ℕ) :
    discLyapunovMD aBar bBar M μ (wS n 0) ≤
      Real.exp (-C_L * (n : ℝ) * dt) * discLyapunovMD aBar bBar M μ (wS 0 0) +
        dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          Real.exp (-C_L * ((k : ℝ) + ((i : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
            stageResidualMD aBar bBar M dt a q C_L μComp
              (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hα : 0 ≤ 1 - C_L / (d : ℝ) * dt := (one_sub_div_mul_pos hd hCL hdt hStep).le
  have hexp_ge : 1 - C_L / (d : ℝ) * dt ≤ Real.exp (-(C_L / (d : ℝ) * dt)) := by
    linarith [Real.add_one_le_exp (-(C_L / (d : ℝ) * dt))]
  have htime := time_affine_recursion (α := Real.exp (-(C_L / (d : ℝ) * dt))) (dt := dt)
    (Real.exp_pos _).le
    (fun m ↦ discLyapunovMD aBar bBar M μ (wS m 0))
    (fun m k ↦ stageResidualMD aBar bBar M dt a q C_L μComp
      (wS m k.castSucc) (u m k) k)
    (fun m ↦ by
      rw [hSucc m]
      refine directional_affine_recursion (α := Real.exp (-(C_L / (d : ℝ) * dt))) (dt := dt)
        (Real.exp_pos _).le
        (fun s ↦ discLyapunovMD aBar bBar M μ (wS m s))
        (fun k ↦ stageResidualMD aBar bBar M dt a q C_L μComp (wS m k.castSucc) (u m k) k)
        fun k ↦ ?_
      have hstage := discLyapunovMD_stage_step hab hM hdt hMu k (ha k) (hDiff k) (hMuDeriv k)
        (hScheme m k) (hGhostL m k) (hGhostR m k) (hCtrlL m k) (hCtrlR m k)
      have hL_nn : 0 ≤ discLyapunovMD aBar bBar M μ (wS m k.castSucc) :=
        discLyapunovMD_nonneg hab hM μ _
      have hprod := mul_le_mul_of_nonneg_right hexp_ge hL_nn
      linarith)
    n
  have hpow0 : Real.exp (-(C_L / (d : ℝ) * dt)) ^ (n * d) = Real.exp (-C_L * (n : ℝ) * dt) := by
    rw [← Real.exp_nat_mul, Nat.cast_mul]
    congr 1
    field_simp [hd0]
  have hsum_eq :
      (∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          Real.exp (-(C_L / (d : ℝ) * dt)) ^ ((k : ℕ) + (i - 1) * d) *
            stageResidualMD aBar bBar M dt a q C_L μComp
              (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k)) =
        ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          Real.exp (-C_L * ((k : ℝ) + ((i : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
            stageResidualMD aBar bBar M dt a q C_L μComp
              (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    congr 1
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hi1, Nat.cast_one]
    congr 1
    field_simp [hd0]
  rw [hpow0, hsum_eq] at htime
  exact htime

/-- Specialization of `decay_discLyapunovMD` to the executable dimensional-splitting trajectory
`wStage`. -/
theorem decay_discLyapunovMD_wStage (hd : 0 < d) {aBar bBar : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ l, aBar l < bBar l) (hM : ∀ l, 0 < M l)
    {dt : ℝ} (hdt : 0 < dt) {a q : Fin d → ℝ} {C_L : ℝ}
    (hCL : 0 < C_L) (hStep : 0 < 1 - C_L * dt)
    {μ : (Fin d → ℝ) → ℝ} {μComp : Fin d → ℝ → ℝ}
    (hMu : ∀ x, μ x = separableMu μComp x)
    (ha : ∀ k, a k ≠ 0)
    (hDiff : ∀ k, Differentiable ℝ (μComp k))
    (hMuDeriv : ∀ k s, a k * deriv (μComp k) s = -(C_L / (d : ℝ)))
    (wInit : (Fin d → ℕ) → ℝ) (u : ℕ → Fin d → (Fin d → ℕ) → ℝ)
    (hCtrlL : ∀ m, ∀ k : Fin d, 0 < a k → ∀ j ∈ ghostLeft M k,
      a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M j)) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * wStage M (courantRatioMD aBar bBar M dt) a q wInit u m k.castSucc
            (Function.update j k (M k + 1)) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k + 1))))) / 2)
    (hCtrlR : ∀ m, ∀ k : Fin d, a k < 0 → ∀ j ∈ ghostRight M k,
      a k * wStage M (courantRatioMD aBar bBar M dt) a q wInit u m k.castSucc
            (Function.update j k 0) ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 0))) +
            Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k 1)))) / 2 ≤
        a k * u m k j ^ 2 *
          (Real.exp (μ (cellCenterPoint aBar bBar M (Function.update j k (M k)))) +
            Real.exp (μ (cellCenterPoint aBar bBar M j))) / 2)
    (n : ℕ) :
    let wS := wStage M (courantRatioMD aBar bBar M dt) a q wInit u
    discLyapunovMD aBar bBar M μ (wS n 0) ≤
      Real.exp (-C_L * (n : ℝ) * dt) * discLyapunovMD aBar bBar M μ (wS 0 0) +
        dt * ∑ i ∈ Finset.Icc 1 n, ∑ k : Fin d,
          Real.exp (-C_L * ((k : ℝ) + ((i : ℝ) - 1) * (d : ℝ)) * dt / (d : ℝ)) *
            stageResidualMD aBar bBar M dt a q C_L μComp
              (wS (n - i) (Fin.rev k).castSucc) (u (n - i) (Fin.rev k)) (Fin.rev k) :=
  decay_discLyapunovMD hd hab hM hdt hCL hStep hMu ha hDiff hMuDeriv
    (wStage M (courantRatioMD aBar bBar M dt) a q wInit u) u
    (fun m k _ hj ↦ wStage_succ_eq_splitUpdate _ a q wInit u m k hj)
    (fun m ↦ wStage_succ_zero M _ a q wInit u m)
    (fun m k _ hj ↦ wStage_ghostLeft hM _ q wInit u m k (ha k) hj)
    (fun m k _ hj ↦ wStage_ghostRight hM _ q wInit u m k (ha k) hj)
    hCtrlL hCtrlR n

end MultiDimDecay

end Papers.arxiv_2410_21890

