module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05144.PairedExplicitRK2Stability

/-!
# Third-Order Paired-Explicit Runge–Kutta Methods, Stability Polynomials, and Non-SSP Obstructions

Formalizes Sections 3.3 and 4.3.2 (`\label{eq:PERK_ThirdOrderProposed}`,
eq. `(4.9)`) of Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner, and Manuel
Torrilhon, *Multirate Time-Integration based on Dynamic ODE Partitioning through Adaptively Refined
Meshes for Compressible Fluid Dynamics* (`arXiv:2403.05144v2`, DOI `10.1016/j.jcp.2024.113223`)
in Lean with standard axioms.

## Main declarations

- `sanderseThirdOrderTableau`, `sanderseThirdOrderTableau_isExplicit`,
  `sanderseThirdOrderTableau_isNodeConsistent`, `sanderseThirdOrderTableau_isOrderThree`,
  `sanderseThirdOrderTableau_neg_matrix_entry`,
  `sanderseThirdOrderTableau_not_isAbsolutelyMonotonicAt`, `perk3LinearNodes`,
  `perk3LinearNodes_properties`, `perk3Weights`, `perk3Tableau`,
  `perk3Tableau_three_eq_shuOsherRK3Tableau`, `perk3Tableau_isOrderTwo`,
  `perk3Tableau_isOrderThree_iff`, `perk3Tableau_stabilityFunction`,
  `perk3Tableau_matrix_nonneg_iff`, `perk3Tableau_not_exists_isAbsolutelyMonotonicAt`,
  `perk3Tableau_nonautonomous_interval_violation`, `perk3FourStageWitness`,
  `perk3FourStageWitness_properties`.

## Source correspondence

- Section 3.3: `sanderseThirdOrderTableau`,
  `sanderseThirdOrderTableau_not_isAbsolutelyMonotonicAt`, `perk3LinearNodes`,
  `perk3LinearNodes_properties`, `perk3Tableau`, `perk3Tableau_three_eq_shuOsherRK3Tableau`.
- Section 4.3.2 (`\label{eq:PERK3_StabPnom}`, eq. `(4.9)`): `perk3Tableau_isOrderThree_iff`,
  `perk3Tableau_stabilityFunction`, `perk3Tableau_matrix_nonneg_iff`,
  `perk3Tableau_not_exists_isAbsolutelyMonotonicAt`,
  `perk3Tableau_nonautonomous_interval_violation`, `perk3FourStageWitness_properties`.

## Formalization notes

In Section 4.3.2 of `arXiv:2403.05144v2`, `\label{eq:PERK3_StabPnom}` (line 1331) prints an
unbound upper limit $i$ instead of $S - 3$ in the final product $\prod_{j=1}^{S-3} a_{S-j}$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2403_05144

open ButcherTableau NumericalAnalysis.RungeKutta MultirateButcherTableau

section PERK3Methods
/-- Nasab–Sanderse 3-stage, 3rd-order P-ERK base Butcher tableau
(`\label{eq:PERK_ThirdOrderProposed}`, `c = ![0, 1/3, 1]`, `b = ![0, 3/4, 1/4]`). -/
noncomputable def sanderseThirdOrderTableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 3 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := ![0, 3 / 4, 1 / 4]
  nodes := ![0, 1 / 3, 1]
theorem sanderseThirdOrderTableau_def : sanderseThirdOrderTableau =
    ⟨Matrix.of fun i j ↦
      match i.1, j.1 with | 1, 0 => 1 / 3 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0,
      ![0, 3 / 4, 1 / 4], ![0, 1 / 3, 1]⟩ := rfl
/-- `sanderseThirdOrderTableau` is explicit. -/
theorem sanderseThirdOrderTableau_isExplicit : sanderseThirdOrderTableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sanderseThirdOrderTableau]
/-- `sanderseThirdOrderTableau` is node-consistent. -/
theorem sanderseThirdOrderTableau_isNodeConsistent :
    sanderseThirdOrderTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num [sanderseThirdOrderTableau]
/-- `sanderseThirdOrderTableau` satisfies all four classical order-3 Butcher conditions. -/
theorem sanderseThirdOrderTableau_isOrderThree : sanderseThirdOrderTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three]; norm_num [sanderseThirdOrderTableau]
/-- Downwinding negative matrix entry `A_{2, 0} = -1 < 0` in `sanderseThirdOrderTableau`. -/
theorem sanderseThirdOrderTableau_neg_matrix_entry :
    sanderseThirdOrderTableau.matrix 2 0 = -1 ∧ sanderseThirdOrderTableau.matrix 2 0 < 0 := by
  norm_num [sanderseThirdOrderTableau]
/-- By `kraaijevanger_neg_matrix_refutes`, `sanderseThirdOrderTableau` violates algebraic absolute
monotonicity throughout `(0, r₁)` for some `r₁ > 0`. -/
theorem sanderseThirdOrderTableau_not_isAbsolutelyMonotonicAt :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ r ∈ Set.Ioo 0 r₁, ¬ sanderseThirdOrderTableau.IsAbsolutelyMonotonicAt r := by
  obtain ⟨r₁, hr₁, hneg⟩ := ButcherTableau.kraaijevanger_neg_matrix_refutes
    sanderseThirdOrderTableau_isExplicit sanderseThirdOrderTableau_neg_matrix_entry.2
  exact ⟨r₁, hr₁, fun r hr hAM ↦
    (hneg r hr).2 (ButcherTableau.isAbsolutelyMonotonicAt_iff.mp hAM).2.1⟩
/-- Linear free abscissae together with `c_{s-2} = 1` and
`c_{s-1} = 1 / 2`. -/
noncomputable def perk3LinearNodes (s : ℕ) (i : Fin s) : ℝ :=
  if i.1 + 1 = s then 1 / 2 else if i.1 + 2 = s then 1 else (i.1 : ℝ) / ((s - 3 : ℕ) : ℝ)
theorem perk3LinearNodes_def (s : ℕ) : perk3LinearNodes s = fun i ↦
    if i.1 + 1 = s then 1 / 2 else if i.1 + 2 = s then 1 else (i.1 : ℝ) / ((s - 3 : ℕ) : ℝ) := rfl
/-- Boundary values, strict monotonicity on `0 ≤ i ≤ s - 3`, and `[0, 1]`-containment of
`perk3LinearNodes s` when `4 ≤ s`. -/
theorem perk3LinearNodes_properties {s : ℕ} (hs : 4 ≤ s) :
    perk3LinearNodes s ⟨0, by omega⟩ = 0 ∧ perk3LinearNodes s ⟨s - 3, by omega⟩ = 1 ∧
      perk3LinearNodes s ⟨s - 2, by omega⟩ = 1 ∧ perk3LinearNodes s ⟨s - 1, by omega⟩ = 1 / 2 ∧
      (∀ i j : Fin s, i.1 < j.1 → j.1 ≤ s - 3 → perk3LinearNodes s i < perk3LinearNodes s j) ∧
      ∀ i : Fin s, perk3LinearNodes s i ∈ Set.Icc (0 : ℝ) 1 := by
  have hs3 : (0 : ℝ) < ((s - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 3 by omega)
  refine ⟨by simp [perk3LinearNodes_def, show 0 + 1 ≠ s by omega, show 0 + 2 ≠ s by omega],
    by simp [perk3LinearNodes_def, show s - 3 + 1 ≠ s by omega, show s - 3 + 2 ≠ s by omega,
      div_self hs3.ne'],
    by simp [perk3LinearNodes_def, show s - 2 + 1 ≠ s by omega, show s - 2 + 2 = s by omega],
    by simp [perk3LinearNodes_def, show s - 1 + 1 = s by omega], fun i j hij hj ↦ ?_, fun i ↦ ?_⟩
  · simp only [perk3LinearNodes_def, show i.1 + 1 ≠ s by omega, show i.1 + 2 ≠ s by omega,
      show j.1 + 1 ≠ s by omega, show j.1 + 2 ≠ s by omega, ↓reduceIte]
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hs3
  · rw [perk3LinearNodes_def]; dsimp only
    by_cases h1 : i.1 + 1 = s; · rw [ite_eq_left h1]; norm_num
    rw [ite_eq_right h1]
    by_cases h2 : i.1 + 2 = s; · rw [ite_eq_left h2]; norm_num
    rw [ite_eq_right h2]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hs3.le,
      (div_le_one hs3).mpr (by exact_mod_cast (show i.1 ≤ s - 3 by omega))⟩
/-- Shared Shu–Osher quadrature weights for `s`-stage 3rd-order P-ERK schemes:
`b_0 = 1 / 6`, `b_{s-2} = 1 / 6`, `b_{s-1} = 2 / 3`, and `0` elsewhere (`3 ≤ s`). -/
noncomputable def perk3Weights (s : ℕ) (i : Fin s) : ℝ :=
  if i.1 + 1 = s then 2 / 3 else if i.1 = 0 then 1 / 6 else if i.1 + 2 = s then 1 / 6 else 0
theorem perk3Weights_def (s : ℕ) : perk3Weights s = fun i ↦ if i.1 + 1 = s then 2 / 3 else
    if i.1 = 0 then 1 / 6 else if i.1 + 2 = s then 1 / 6 else 0 := rfl
@[simp, grind =] theorem perk3Weights_apply (s : ℕ) (i : Fin s) : perk3Weights s i =
    if i.1 + 1 = s then 2 / 3 else if i.1 = 0 then 1 / 6 else if i.1 + 2 = s then 1 / 6 else 0 :=
  rfl
/-- Third-order (`p = 3`) two-column P-ERK Butcher tableau with `perk3Weights s`. -/
noncomputable def perk3Tableau (s : ℕ) (c aSub : Fin s → ℝ) : ButcherTableau s :=
  perkTwoColTableau s c (perk3Weights s) aSub
theorem perk3Tableau_def (s : ℕ) (c aSub : Fin s → ℝ) :
    perk3Tableau s c aSub = perkTwoColTableau s c (perk3Weights s) aSub := rfl
/-- At `s = 3` with `c = ![0, 1, 1/2]` and `aSub 2 = 1 / 4`, `perk3Tableau 3 c aSub` coincides
identically with `shuOsherRK3Tableau`. -/
theorem perk3Tableau_three_eq_shuOsherRK3Tableau {aSub : Fin 3 → ℝ} (ha2 : aSub 2 = 1 / 4) :
    perk3Tableau 3 ![0, 1, 1 / 2] aSub = shuOsherRK3Tableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      norm_num [perk3Tableau_def, perkTwoColTableau_def, shuOsherRK3Tableau_def, ha2]
  · fin_cases i <;> norm_num [perk3Tableau_def, perkTwoColTableau_def, perk3Weights_apply,
      shuOsherRK3Tableau_def]
  · fin_cases i <;> norm_num [perk3Tableau_def, perkTwoColTableau_def, shuOsherRK3Tableau_def]
private lemma sum_perk3Weights_mul {K : Type*} [CommRing K] {s : ℕ} (hs : 3 ≤ s)
    (castR : ℝ →+* K) (f : Fin s → K) :
    (∑ i : Fin s, castR (perk3Weights s i) * f i) =
      castR (1 / 6) * f ⟨0, by omega⟩ + castR (1 / 6) * f ⟨s - 2, by omega⟩ +
        castR (2 / 3) * f ⟨s - 1, by omega⟩ := by
  let i0 : Fin s := ⟨0, by omega⟩; let i1 : Fin s := ⟨s - 2, by omega⟩
  let i2 : Fin s := ⟨s - 1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have h02 : i0 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
  have h12 : i1 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i1, i2] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm,
      Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
  have hrest : (∑ i ∈ ((Finset.univ.erase i0).erase i1).erase i2,
      castR (perk3Weights s i) * f i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hn2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
    have hn1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hn0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hi).2).2).1
    simp [perk3Weights_apply, show i.1 + 1 ≠ s from fun h ↦ hn2 (Fin.ext (by dsimp [i2]; omega)),
      show i.1 ≠ 0 from fun h ↦ hn0 (Fin.ext h),
      show i.1 + 2 ≠ s from fun h ↦ hn1 (Fin.ext (by dsimp [i1]; omega))]
  rw [hrest, add_zero,
    show perk3Weights s i0 = 1 / 6 by simp [perk3Weights_apply, i0, show 0 + 1 ≠ s by omega],
    show perk3Weights s i1 = 1 / 6 by
      simp [perk3Weights_apply, i1, show s - 2 + 1 ≠ s by omega, show s - 2 ≠ 0 by omega,
        show s - 2 + 2 = s by omega],
    show perk3Weights s i2 = 2 / 3 by simp [perk3Weights_apply, i2, show s - 1 + 1 = s by omega],
    ← add_assoc]
/-- For `3 ≤ s` with `c 0 = 0`, `c ⟨s - 2, _⟩ = 1`, and `c ⟨s - 1, _⟩ = 1 / 2`,
`perk3Tableau s c aSub` is explicit, node-consistent, and satisfies classical order 2. -/
theorem perk3Tableau_isOrderTwo {s : ℕ} (hs : 3 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hc_pen : c ⟨s - 2, by omega⟩ = 1)
    (hc_last : c ⟨s - 1, by omega⟩ = 1 / 2) (aSub : Fin s → ℝ) :
    (perk3Tableau s c aSub).IsExplicit ∧
      (perk3Tableau s c aSub).IsNodeConsistent ∧ (perk3Tableau s c aSub).IsOrderTwo := by
  have : NeZero s := ⟨by omega⟩
  refine ⟨perkTwoColTableau_isExplicit s c (perk3Weights s) aSub,
    perkTwoColTableau_isNodeConsistent hc0 (perk3Weights s) aSub, ?_⟩
  rw [perk3Tableau_def, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [perkTwoColTableau_weights, perkTwoColTableau_nodes]
  refine ⟨?_, ?_⟩
  · simpa using (sum_perk3Weights_mul hs (RingHom.id ℝ) (fun _ ↦ (1 : ℝ))).trans (by norm_num)
  · simpa [hc0, hc_pen, hc_last] using
      (sum_perk3Weights_mul hs (RingHom.id ℝ) c).trans (by rw [hc0, hc_pen, hc_last]; norm_num)
/-- **Third-Order Consistency Criterion (`eq. (4.9)`, line 1338)**: for `4 ≤ s` with `c 0 = 0`,
`c ⟨s - 3, _⟩ = 1`, `c ⟨s - 2, _⟩ = 1`, and `c ⟨s - 1, _⟩ = 1 / 2`, `perk3Tableau s c aSub`
satisfies `IsOrderThree` iff `(2 / 3) * aSub ⟨s - 1, _⟩ + (1 / 6) * aSub ⟨s - 2, _⟩ = 1 / 6`. -/
theorem perk3Tableau_isOrderThree_iff {s : ℕ} (hs : 4 ≤ s) {c : Fin s → ℝ}
    (hc0 : c ⟨0, by omega⟩ = 0) (hc_antepen : c ⟨s - 3, by omega⟩ = 1)
    (hc_pen : c ⟨s - 2, by omega⟩ = 1) (hc_last : c ⟨s - 1, by omega⟩ = 1 / 2)
    (aSub : Fin s → ℝ) :
    (perk3Tableau s c aSub).IsOrderThree ↔
      (2 / 3 : ℝ) * aSub ⟨s - 1, by omega⟩ + (1 / 6 : ℝ) * aSub ⟨s - 2, by omega⟩ = 1 / 6 := by
  have h2 := (perk3Tableau_isOrderTwo (by omega) hc0 hc_pen hc_last aSub).2.2
  rw [ButcherTableau.isOrderThree_iff]
  have hquad3 : (∑ i : Fin s, (perk3Tableau s c aSub).weights i *
      (perk3Tableau s c aSub).nodes i ^ 2) = 1 / 3 := by
    simp only [perk3Tableau_def, perkTwoColTableau_weights, perkTwoColTableau_nodes]
    simpa using (sum_perk3Weights_mul (by omega) (RingHom.id ℝ) (fun i ↦ c i ^ 2)).trans
      (by rw [hc0, hc_pen, hc_last]; norm_num)
  have hrow_dot : ∀ m : Fin s, 2 ≤ m.1 →
      (∑ j : Fin s, (perk3Tableau s c aSub).matrix m j * c j) =
        aSub m * c ⟨m.1 - 1, by omega⟩ := fun m hm2 ↦ by
    rw [Finset.sum_eq_single ⟨m.1 - 1, by omega⟩]
    · simp only [perk3Tableau_def, perkTwoColTableau_matrix_apply, show m.1 ≠ 0 by omega,
        show m.1 ≠ 1 by omega, show m.1 - 1 ≠ 0 by omega, show m.1 - 1 + 1 = m.1 by omega,
        ↓reduceIte]
    · intro j _ hj
      by_cases hj0 : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hc0, mul_zero]
      · have hj1 : j.1 + 1 ≠ m.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [perk3Tableau_def, perkTwoColTableau_matrix_apply, show m.1 ≠ 0 by omega,
          show m.1 ≠ 1 by omega, hj0, hj1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow0 : (∑ j : Fin s, (perk3Tableau s c aSub).matrix ⟨0, by omega⟩ j * c j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [perk3Tableau_def, perkTwoColTableau_matrix_apply]
  have htree : (∑ i : Fin s, ∑ j : Fin s,
      (perk3Tableau s c aSub).weights i * (perk3Tableau s c aSub).matrix i j *
        (perk3Tableau s c aSub).nodes j) =
      (2 / 3 : ℝ) * aSub ⟨s - 1, by omega⟩ + (1 / 6 : ℝ) * aSub ⟨s - 2, by omega⟩ := by
    simp only [perk3Tableau_def, perkTwoColTableau_weights, perkTwoColTableau_nodes]
    have hfac : (∑ i : Fin s, ∑ j : Fin s,
        perk3Weights s i * (perkTwoColTableau s c (perk3Weights s) aSub).matrix i j * c j) =
        ∑ i : Fin s, perk3Weights s i * (∑ j : Fin s, (perk3Tableau s c aSub).matrix i j * c j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [perk3Tableau_def]; ring
    rw [hfac]
    have hsum := sum_perk3Weights_mul (by omega) (RingHom.id ℝ)
      (fun i ↦ ∑ j : Fin s, (perk3Tableau s c aSub).matrix i j * c j)
    dsimp only [RingHom.id_apply] at hsum
    rw [hsum, hrow0, hrow_dot ⟨s - 2, by omega⟩ (by dsimp; omega),
      hrow_dot ⟨s - 1, by omega⟩ (by dsimp; omega),
      show (⟨s - 2 - 1, by omega⟩ : Fin s) = ⟨s - 3, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨s - 1 - 1, by omega⟩ : Fin s) = ⟨s - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      hc_antepen, hc_pen]; ring
  rw [hquad3, htree]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h2, rfl, h⟩⟩

private lemma perk3_subsum_reindex {s : ℕ} (c aSub : Fin s → ℝ) (z : ℂ) (top : ℕ)
    (htops : top < s) (hi_top : 3 ≤ top + 1) (U : ℕ) (hU : 1 ≤ U) (hU_top : U ≤ top - 1) :
    (∑ r ∈ Finset.Ico 2 (U + 2),
      (perkFinAt c (top + 1 - r) : ℂ) *
        (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (top - j) : ℂ)) * z ^ r) =
      (c ⟨top - 1, by omega⟩ : ℂ) * (aSub ⟨top, htops⟩ : ℂ) * z ^ 2 +
        ∑ m ∈ Finset.Icc 1 (U - 1),
          (c ⟨top - 1 - m, by omega⟩ : ℂ) * ((aSub ⟨top, htops⟩ : ℂ) *
            (∏ j ∈ Finset.Icc 1 m, (aSub ⟨top - j, by omega⟩ : ℂ))) * z ^ (m + 2) := by
  have hprod_split : ∀ m : ℕ, m + 1 < top + 1 →
      (∏ j ∈ Finset.range (m + 1), (perkFinAt aSub (top - j) : ℂ)) =
        (aSub ⟨top, htops⟩ : ℂ) * ∏ j ∈ Finset.Icc 1 m, (aSub ⟨top - j, by omega⟩ : ℂ) := by
    intro m hm; rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero, perkFinAt_of_lt aSub htops, mul_comm]; congr 1
    refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun l hl ↦ ⟨l - 1, ?_, ?_⟩) (fun j hj ↦ ?_)
    · have hj' := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hl' := Finset.mem_Icc.mp hl; exact Finset.mem_range.mpr (by omega)
    · have hl' := Finset.mem_Icc.mp hl; omega
    · have hj' := Finset.mem_range.mp hj
      rw [perkFinAt_of_lt aSub (by omega : top - (j + 1) < s)]
  rw [show Finset.Ico 2 (U + 2) = insert 2 (Finset.Ico 3 (U + 2)) by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  congr 1
  · simp [perkFinAt_of_lt c (by omega : top - 1 < s), perkFinAt_of_lt aSub htops,
      show top + 1 - 2 = top - 1 by omega]
  · refine Finset.sum_bij (fun r _ ↦ r - 2) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun m hm ↦ ⟨m + 2, ?_, ?_⟩) (fun r hr ↦ ?_)
    · have hr' := Finset.mem_Ico.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hr₁' := Finset.mem_Ico.mp hr₁; have hr₂' := Finset.mem_Ico.mp hr₂; omega
    · have hm' := Finset.mem_Icc.mp hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hm' := Finset.mem_Icc.mp hm; omega
    · have hr' := Finset.mem_Ico.mp hr
      rw [perkFinAt_of_lt c (by omega : top + 1 - r < s),
        show (⟨top + 1 - r, by omega⟩ : Fin s) = ⟨top - 1 - (r - 2), by omega⟩ from
          Fin.ext (by dsimp; omega),
        show r - 1 = (r - 2) + 1 by omega, hprod_split (r - 2) (by omega),
        show r - 2 + 2 = r by omega]

/-- **Closed-Form Stability Polynomial for 3rd-Order P-ERK**
(lines 1326–1332, with the final product upper limit `s - 3`): for `4 ≤ s` with `c ⟨s - 3, _⟩ = 1`,
`c ⟨s - 2, _⟩ = 1`, `c ⟨s - 1, _⟩ = 1 / 2`, and
`(2 / 3) * aSub ⟨s - 1, _⟩ + (1 / 6) * aSub ⟨s - 2, _⟩ = 1 / 6`, `perk3Tableau s c aSub` has exact
degree-`s` polynomial stability function matching Equation (4.8). -/
theorem perk3Tableau_stabilityFunction {s : ℕ} (hs : 4 ≤ s) {c aSub : Fin s → ℝ}
    (hc_antepen : c ⟨s - 3, by omega⟩ = 1) (hc_pen : c ⟨s - 2, by omega⟩ = 1)
    (hc_last : c ⟨s - 1, by omega⟩ = 1 / 2)
    (hord3 : (2 / 3 : ℝ) * aSub ⟨s - 1, by omega⟩ + (1 / 6 : ℝ) * aSub ⟨s - 2, by omega⟩ =
      1 / 6) (z : ℂ) :
    (perk3Tableau s c aSub).stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3 +
        (∑ m ∈ Finset.Icc 1 (s - 4),
          ((c ⟨s - 2 - m, by omega⟩ : ℂ) * (2 / 3 : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) *
              (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ)) +
            (c ⟨s - 3 - m, by omega⟩ : ℂ) * (1 / 6 : ℂ) * (aSub ⟨s - 2, by omega⟩ : ℂ) *
              (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 2 - j, by omega⟩ : ℂ))) * z ^ (m + 3)) +
        (c ⟨1, by omega⟩ : ℂ) * (2 / 3 : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) *
          (∏ j ∈ Finset.Icc 1 (s - 3), (aSub ⟨s - 1 - j, by omega⟩ : ℂ)) * z ^ s := by
  have : NeZero s := ⟨by omega⟩
  have hdet : ((perk3Tableau s c aSub).stabilityPencil z).det ≠ 0 := by
    rw [perk3Tableau_def, det_perkTwoColTableau_stabilityPencil]; exact one_ne_zero
  rw [(perk3Tableau s c aSub).stabilityFunction_of_det_ne_zero hdet]
  let y : Fin s → ℂ := ((perk3Tableau s c aSub).stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)
  have hdot : dotProduct (perk3Tableau s c aSub).complexWeights y =
      (1 / 6 : ℂ) * y ⟨0, by omega⟩ + (1 / 6 : ℂ) * y ⟨s - 2, by omega⟩ +
        (2 / 3 : ℂ) * y ⟨s - 1, by omega⟩ := by
    simpa [dotProduct, perk3Tableau_def, ButcherTableau.complexWeights_apply,
      Complex.coe_algebraMap] using sum_perk3Weights_mul (by omega) (algebraMap ℝ ℂ) y
  change 1 + z * dotProduct (perk3Tableau s c aSub).complexWeights y = _
  rw [hdot]
  have hy0 : y ⟨0, by omega⟩ = 1 :=
    perkTwoColTableau_stabilityPencil_inv_mulVec_ones_zero c (perk3Weights s) aSub z
  have hypen : y ⟨s - 2, by omega⟩ = 1 + (c ⟨s - 2, by omega⟩ : ℂ) * z +
      ((c ⟨s - 3, by omega⟩ : ℂ) * (aSub ⟨s - 2, by omega⟩ : ℂ) * z ^ 2 +
        ∑ m ∈ Finset.Icc 1 (s - 4),
          (c ⟨s - 3 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 2, by omega⟩ : ℂ) *
            (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 2 - j, by omega⟩ : ℂ))) * z ^ (m + 2)) := by
    have h := perkTwoColTableau_stabilityPencil_inv_mulVec_ones_of_pos c (perk3Weights s) aSub z
      (m := ⟨s - 2, by omega⟩) (by dsimp; omega)
    rw [show y ⟨s - 2, by omega⟩ =
        (((perkTwoColTableau s c (perk3Weights s) aSub).stabilityPencil z)⁻¹ *ᵥ 1)
          ⟨s - 2, by omega⟩ from rfl, h]
    congr 1
    simpa [show s - 2 + 1 = s - 1 by omega, show s - 3 + 2 = s - 1 by omega,
      show s - 2 - 1 = s - 3 by omega, show s - 3 - 1 = s - 4 by omega] using
      perk3_subsum_reindex c aSub z (s - 2) (by omega) (by omega) (s - 3) (by omega) (by omega)
  have hylast : y ⟨s - 1, by omega⟩ = 1 + (c ⟨s - 1, by omega⟩ : ℂ) * z +
      ((c ⟨s - 2, by omega⟩ : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) * z ^ 2 +
        ∑ m ∈ Finset.Icc 1 (s - 3),
          (c ⟨s - 2 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
            (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ))) * z ^ (m + 2)) := by
    have h := perkTwoColTableau_stabilityPencil_inv_mulVec_ones_of_pos c (perk3Weights s) aSub z
      (m := ⟨s - 1, by omega⟩) (by dsimp; omega)
    rw [show y ⟨s - 1, by omega⟩ =
        (((perkTwoColTableau s c (perk3Weights s) aSub).stabilityPencil z)⁻¹ *ᵥ 1)
          ⟨s - 1, by omega⟩ from rfl, h]
    congr 1
    simpa [show s - 1 + 1 = s by omega, show s - 2 + 2 = s by omega,
      show s - 1 - 1 = s - 2 by omega, show s - 2 - 1 = s - 3 by omega] using
      perk3_subsum_reindex c aSub z (s - 1) (by omega) (by omega) (s - 2) (by omega) (by omega)
  have hsplit_last :
      (∑ m ∈ Finset.Icc 1 (s - 3),
        (c ⟨s - 2 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
          (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ))) * z ^ (m + 2)) =
      (∑ m ∈ Finset.Icc 1 (s - 4),
        (c ⟨s - 2 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
          (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ))) * z ^ (m + 2)) +
      (c ⟨1, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
        (∏ j ∈ Finset.Icc 1 (s - 3), (aSub ⟨s - 1 - j, by omega⟩ : ℂ))) * z ^ (s - 1) := by
    have hIcc : Finset.Icc 1 (s - 3) = insert (s - 3) (Finset.Icc 1 (s - 4)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
    congr 1
    rw [show (⟨s - 2 - (s - 3), by omega⟩ : Fin s) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega),
      show s - 3 + 2 = s - 1 by omega]
  let Spen : ℂ := ∑ m ∈ Finset.Icc 1 (s - 4),
    (c ⟨s - 3 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 2, by omega⟩ : ℂ) *
      (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 2 - j, by omega⟩ : ℂ))) * z ^ (m + 2)
  let Slast : ℂ := ∑ m ∈ Finset.Icc 1 (s - 4),
    (c ⟨s - 2 - m, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
      (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ))) * z ^ (m + 2)
  let Tail : ℂ := (c ⟨1, by omega⟩ : ℂ) * ((aSub ⟨s - 1, by omega⟩ : ℂ) *
    (∏ j ∈ Finset.Icc 1 (s - 3), (aSub ⟨s - 1 - j, by omega⟩ : ℂ)))
  have hord3_C : (2 / 3 : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) +
      (1 / 6 : ℂ) * (aSub ⟨s - 2, by omega⟩ : ℂ) = 1 / 6 := by
    simpa using congrArg Complex.ofReal hord3
  have hzs : z * z ^ (s - 1) = z ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hsum_comb : z * ((1 / 6 : ℂ) * Spen + (2 / 3 : ℂ) * Slast) =
      ∑ m ∈ Finset.Icc 1 (s - 4),
        ((c ⟨s - 2 - m, by omega⟩ : ℂ) * (2 / 3 : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) *
            (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 1 - j, by omega⟩ : ℂ)) +
          (c ⟨s - 3 - m, by omega⟩ : ℂ) * (1 / 6 : ℂ) * (aSub ⟨s - 2, by omega⟩ : ℂ) *
            (∏ j ∈ Finset.Icc 1 m, (aSub ⟨s - 2 - j, by omega⟩ : ℂ))) * z ^ (m + 3) := by
    dsimp only [Spen, Slast]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show m + 3 = (m + 2) + 1 by omega, pow_succ']; ring
  change 1 + z * ((1 / 6 : ℂ) * y ⟨0, by omega⟩ + (1 / 6 : ℂ) * y ⟨s - 2, by omega⟩ +
      (2 / 3 : ℂ) * y ⟨s - 1, by omega⟩) = _
  rw [hy0, hypen, hylast, hsplit_last, hc_antepen, hc_pen, hc_last]
  change 1 + z * ((1 / 6 : ℂ) * 1 + (1 / 6 : ℂ) * (1 + ↑(1 : ℝ) * z +
      (↑(1 : ℝ) * (aSub ⟨s - 2, by omega⟩ : ℂ) * z ^ 2 + Spen)) +
      (2 / 3 : ℂ) * (1 + ↑(1 / 2 : ℝ) * z +
        (↑(1 : ℝ) * (aSub ⟨s - 1, by omega⟩ : ℂ) * z ^ 2 + (Slast + Tail * z ^ (s - 1))))) = _
  push_cast
  calc
    1 + z * ((1 / 6 : ℂ) * 1 + (1 / 6 : ℂ) * (1 + 1 * z +
        (1 * (aSub ⟨s - 2, by omega⟩ : ℂ) * z ^ 2 + Spen)) +
        (2 / 3 : ℂ) * (1 + (1 / 2 : ℂ) * z +
          (1 * (aSub ⟨s - 1, by omega⟩ : ℂ) * z ^ 2 + (Slast + Tail * z ^ (s - 1)))))
        = 1 + z + (1 / 2 : ℂ) * z ^ 2 +
            ((2 / 3 : ℂ) * (aSub ⟨s - 1, by omega⟩ : ℂ) +
              (1 / 6 : ℂ) * (aSub ⟨s - 2, by omega⟩ : ℂ)) * z ^ 3 +
            z * ((1 / 6 : ℂ) * Spen + (2 / 3 : ℂ) * Slast) +
            (2 / 3 : ℂ) * Tail * (z * z ^ (s - 1)) := by ring
    _ = _ := by rw [hord3_C, hsum_comb, hzs]; dsimp only [Tail]; ring

/-- Non-downwinding matrix non-negativity criterion (`article.tex`, line 1342): when `2 ≤ s` and
`0 ≤ c ⟨1, _⟩`, all entries of `(perk3Tableau s c aSub).matrix` are non-negative iff
`0 ≤ aSub i ∧ aSub i ≤ c i` for every stage `i` with `2 ≤ i.1`. -/
theorem perk3Tableau_matrix_nonneg_iff {s : ℕ} (hs : 2 ≤ s) {c aSub : Fin s → ℝ}
    (hc1 : 0 ≤ c ⟨1, by omega⟩) :
    (∀ i j : Fin s, 0 ≤ (perk3Tableau s c aSub).matrix i j) ↔
      ∀ i : Fin s, 2 ≤ i.1 → 0 ≤ aSub i ∧ aSub i ≤ c i := by
  refine ⟨fun hnn i hi2 ↦ ?_, fun hcond i j ↦ ?_⟩
  · have hsub := hnn i ⟨i.1 - 1, by omega⟩; have hcol0 := hnn i ⟨0, by omega⟩
    simp only [perk3Tableau_def, perkTwoColTableau_matrix_apply, show i.1 ≠ 0 by omega,
      show i.1 ≠ 1 by omega, show i.1 - 1 ≠ 0 by omega, show i.1 - 1 + 1 = i.1 by omega,
      ↓reduceIte] at hsub hcol0
    exact ⟨hsub, sub_nonneg.mp hcol0⟩
  · rw [perk3Tableau_def, perkTwoColTableau_matrix_apply]
    by_cases hi0 : i.1 = 0; · simp [hi0]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_right hi0, ite_eq_left hi1]
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, show i = ⟨1, by omega⟩ from Fin.ext hi1]; exact hc1
      · simp [hj0]
    · obtain ⟨ha0, hac⟩ := hcond i (by omega)
      rw [ite_eq_right hi0, ite_eq_right hi1]; split_ifs <;> linarith

private lemma perk3Tableau_vecMul_antepenultimate {s : ℕ} (hs : 4 ≤ s) (c aSub : Fin s → ℝ) :
    (perk3Tableau s c aSub).weights ⟨s - 3, by omega⟩ = 0 ∧
      Matrix.vecMul (perk3Tableau s c aSub).weights
        (perk3Tableau s c aSub).matrix ⟨s - 3, by omega⟩ =
        (1 / 6 : ℝ) * aSub ⟨s - 2, by omega⟩ := by
  refine ⟨by simp [perk3Tableau_def, perk3Weights_apply, show s - 3 + 1 ≠ s by omega,
    show s - 3 ≠ 0 by omega, show s - 3 + 2 ≠ s by omega], ?_⟩
  rw [Matrix.vecMul, dotProduct]
  have h := sum_perk3Weights_mul (by omega) (RingHom.id ℝ)
    (fun i ↦ (perk3Tableau s c aSub).matrix i ⟨s - 3, by omega⟩)
  dsimp only [RingHom.id_apply] at h
  change (∑ i : Fin s, perk3Weights s i * (perk3Tableau s c aSub).matrix i ⟨s - 3, by omega⟩) = _
  rw [h, show (perk3Tableau s c aSub).matrix ⟨0, by omega⟩ ⟨s - 3, by omega⟩ = 0 by
      simp [perk3Tableau_def, perkTwoColTableau_matrix_apply],
    show (perk3Tableau s c aSub).matrix ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩ =
        aSub ⟨s - 2, by omega⟩ by
      simp [perk3Tableau_def, perkTwoColTableau_matrix_apply, show s - 2 ≠ 0 by omega,
        show s - 2 ≠ 1 by omega, show s - 3 ≠ 0 by omega, show s - 3 + 1 = s - 2 by omega],
    show (perk3Tableau s c aSub).matrix ⟨s - 1, by omega⟩ ⟨s - 3, by omega⟩ = 0 by
      simp [perk3Tableau_def, perkTwoColTableau_matrix_apply, show s - 1 ≠ 0 by omega,
        show s - 1 ≠ 1 by omega, show s - 3 ≠ 0 by omega, show s - 3 + 1 ≠ s - 1 by omega]]
  ring
/-- **Kraaijevanger Zero-Weight Non-SSP Theorem for Higher-Stage 3rd-Order P-ERK (`4 ≤ s`)**:
when `4 ≤ s` and `aSub ⟨s - 2, _⟩ ≠ 0`, stage `⟨s - 3, _⟩` has `b_{s-3} = 0` and
`(bᵀ A)_{s-3} = (1 / 6) * aSub ⟨s - 2, _⟩ ≠ 0`, refuting positive SSP radius. -/
theorem perk3Tableau_not_exists_isAbsolutelyMonotonicAt {s : ℕ} (hs : 4 ≤ s)
    (c aSub : Fin s → ℝ) (ha : aSub ⟨s - 2, by omega⟩ ≠ 0) :
    (perk3Tableau s c aSub).weights ⟨s - 3, by omega⟩ = 0 ∧
      Matrix.vecMul (perk3Tableau s c aSub).weights
        (perk3Tableau s c aSub).matrix ⟨s - 3, by omega⟩ ≠ 0 ∧
      ¬ ∃ r_star : ℝ, 0 < r_star ∧
        ∀ r ∈ Set.Ioo 0 r_star, (perk3Tableau s c aSub).IsAbsolutelyMonotonicAt r := by
  obtain ⟨hw, hvm⟩ := perk3Tableau_vecMul_antepenultimate hs c aSub
  have hvm_ne : Matrix.vecMul (perk3Tableau s c aSub).weights
      (perk3Tableau s c aSub).matrix ⟨s - 3, by omega⟩ ≠ 0 := by
    rw [hvm]; exact mul_ne_zero (by norm_num) ha
  refine ⟨hw, hvm_ne, fun ⟨r_star, hr_pos, hAM⟩ ↦ ?_⟩
  have hnec := ButcherTableau.kraaijevanger_positive_weights_necessary
    (perkTwoColTableau_isExplicit s c (perk3Weights s) aSub) hr_pos hAM
  have hvm_ne' : Matrix.vecMul (perk3Tableau s c aSub).weights
      ((perk3Tableau s c aSub).matrix ^ 1) ⟨s - 3, by omega⟩ ≠ 0 := by
    simpa [pow_one] using hvm_ne
  exact (hnec.2.2 ⟨s - 3, by omega⟩ (Or.inr ⟨1, le_rfl, hvm_ne'⟩)).ne' hw
/-- **Non-Autonomous `[0, 1]`-Preservation Violation for 3rd-Order P-ERK (`4 ≤ s`)**: under `A ≥ 0`,
injective abscissae `c`, and `aSub ⟨s - 2, _⟩ ≠ 0`, `perk3Tableau s c aSub` violates `[0, 1]`
invariance at every positive step ratio `c_step > 0`. -/
theorem perk3Tableau_nonautonomous_interval_violation {s : ℕ} (hs : 4 ≤ s)
    {c aSub : Fin s → ℝ} (hA : ∀ i j, 0 ≤ (perk3Tableau s c aSub).matrix i j)
    (hc_inj : Function.Injective c) (ha : aSub ⟨s - 2, by omega⟩ ≠ 0)
    {τFE c_step : ℝ} (hτFE : 0 < τFE) (hc_step : 0 < c_step) :
    ∃ (α β : ℝ → ℝ), (∀ t : ℝ, 0 ≤ α t ∧ 0 ≤ β t ∧ α t + β t ≤ τFE⁻¹) ∧
      (∀ t : ℝ, ∀ τ ∈ Set.Icc 0 τFE, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        u + τ * (α t * (1 - u) - β t * u) ∈ Set.Icc (0 : ℝ) 1) ∧
      (perk3Tableau s c aSub).explicitStepNonauto
        (fun t u ↦ α t * (1 - u) - β t * u) 0 (c_step * τFE) 0 < 0 := by
  obtain ⟨hw, hvm_ne, -⟩ := perk3Tableau_not_exists_isAbsolutelyMonotonicAt hs c aSub ha
  have hb : ∀ i : Fin s, 0 ≤ (perk3Tableau s c aSub).weights i := fun i ↦ by
    simp only [perk3Tableau_def, perkTwoColTableau_weights, perk3Weights_apply]
    split_ifs <;> norm_num
  have hvm_ne' : Matrix.vecMul (perk3Tableau s c aSub).weights
      ((perk3Tableau s c aSub).matrix ^ 1) ⟨s - 3, by omega⟩ ≠ 0 := by
    simpa [pow_one] using hvm_ne
  exact ButcherTableau.kraaijevanger_nonautonomous_interval_violation
    (perkTwoColTableau_isExplicit s c (perk3Weights s) aSub) hA hb hc_inj
    (k₀ := ⟨s - 3, by omega⟩) (m := 1) le_rfl hw hvm_ne' hτFE hc_step
/-- Concrete 4-stage (`E = 4, p = 3`) positive-entry 3rd-order P-ERK witness with
`c = perk3LinearNodes 4` (`![0, 1, 1, 1/2]`) and `aSub = ![0, 0, 1/2, 1/8]`. -/
noncomputable def perk3FourStageWitness : ButcherTableau 4 :=
  perk3Tableau 4 (perk3LinearNodes 4) ![0, 0, 1 / 2, 1 / 8]
theorem perk3FourStageWitness_def :
    perk3FourStageWitness = perk3Tableau 4 (perk3LinearNodes 4) ![0, 0, 1 / 2, 1 / 8] := rfl
/-- **Non-Vacuity & Exact Stability Polynomial for `perk3FourStageWitness`**:
`perk3FourStageWitness` is explicit, node-consistent, 3rd-order accurate, entrywise non-negative
(with strictly positive active entries in rows `1, 2, 3`), non-SSP, and realizes
`perkMonomialStabPolyComplex 3 4 (fun _ ↦ 1 / 24)` identically on `ℂ`. -/
theorem perk3FourStageWitness_properties :
    perk3FourStageWitness.IsExplicit ∧ perk3FourStageWitness.IsNodeConsistent ∧
      perk3FourStageWitness.IsOrderThree ∧ (∀ i j : Fin 4, 0 ≤ perk3FourStageWitness.matrix i j) ∧
      (¬ ∃ r_star : ℝ, 0 < r_star ∧
        ∀ r ∈ Set.Ioo 0 r_star, perk3FourStageWitness.IsAbsolutelyMonotonicAt r) ∧
      ∀ z : ℂ, perk3FourStageWitness.stabilityFunction z =
        (perkMonomialStabPolyComplex 3 4 (fun _ ↦ 1 / 24)).eval z := by
  obtain ⟨hc0, hc1, hc2, hc3, -, hc_Icc⟩ := perk3LinearNodes_properties (s := 4) le_rfl
  obtain ⟨hexp, hnc, _⟩ := perk3Tableau_isOrderTwo (s := 4) (by omega) hc0 hc2 hc3
    ![0, 0, 1 / 2, 1 / 8]
  refine ⟨hexp, hnc,
    (perk3Tableau_isOrderThree_iff (s := 4) le_rfl hc0 hc1 hc2 hc3 ![0, 0, 1 / 2, 1 / 8]).mpr
      (by norm_num),
    (perk3Tableau_matrix_nonneg_iff (s := 4) (by omega) (hc_Icc ⟨1, by omega⟩).1).mpr
      fun i hi2 ↦ by fin_cases i <;> simp_all <;> norm_num,
    (perk3Tableau_not_exists_isAbsolutelyMonotonicAt (s := 4) le_rfl
      (perk3LinearNodes 4) ![0, 0, 1 / 2, 1 / 8] (by norm_num)).2.2, fun z ↦ ?_⟩
  rw [perk3FourStageWitness_def,
    perk3Tableau_stabilityFunction (s := 4) le_rfl hc1 hc2 hc3 (by norm_num) z,
    show Finset.Icc 1 (4 - 4) = ∅ by decide, Finset.sum_empty, add_zero,
    show Finset.Icc 1 (4 - 3) = {1} by decide, Finset.prod_singleton, hc1,
    perkMonomialStabPolyComplex_def, Polynomial.eval_map, perkMonomialStabPoly_def,
    ← Polynomial.coe_eval₂RingHom, map_add,
    show Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (∑ i ∈ Finset.range (3 + 1), Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) =
      ∑ i ∈ Finset.range (3 + 1), Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) from map_sum _ _ _,
    show Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (∑ i ∈ Finset.Ico (3 + 1) (4 + 1), Polynomial.monomial i (1 / 24 : ℝ)) =
      ∑ i ∈ Finset.Ico (3 + 1) (4 + 1), Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (Polynomial.monomial i (1 / 24 : ℝ)) from map_sum _ _ _,
    Polynomial.coe_eval₂RingHom, show Finset.Ico (3 + 1) (4 + 1) = {4} by decide,
    Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]
end PERK3Methods

end Papers.arxiv_2403_05144
