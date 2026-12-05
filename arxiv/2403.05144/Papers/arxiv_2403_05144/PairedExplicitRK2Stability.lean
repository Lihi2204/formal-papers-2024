module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05144.PairedExplicitRK
public import Papers.arxiv_2403_05144.StabilityOptimization

/-!
# Second-Order P-ERK Stability Polynomials and Sequential Coefficient Reconstruction

Formalizes Sections 3.1 and 4.3.1 of
Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner, and Manuel Torrilhon, *Multirate
Time-Integration based on Dynamic ODE Partitioning through Adaptively Refined Meshes for
Compressible Fluid Dynamics* (`arXiv:2403.05144v1`, DOI `10.1016/j.jcp.2024.113223`) in Lean with
standard axioms.

## Main declarations

- `perkFinAt`, `det_perkTwoColTableau_stabilityPencil`,
  `perkTwoColTableau_stabilityPencil_inv_mulVec_ones_zero`,
  `perkTwoColTableau_stabilityPencil_inv_mulVec_ones_of_pos`,
  `perk2MidpointTableau_stabilityFunction`, `paperPerk2StabPolyVal`,
  `perk2_stabPoly_exponent_discrepancy`, `perk2SubdiagAux`, `perk2SubdiagFromAlpha`,
  `perk2MidpointTableau_perk2SubdiagFromAlpha_stabilityFunction`, `perkClassic46Nodes`,
  `perkClassic46Family`, `perkClassic46Family_properties`.

## Source correspondence

- `\label{eq:PERK_ButcherTableauClassic}`, `\label{eq:PERK_StabPolys}` (Section 3.1):
  `perkClassic46Nodes`, `perkClassic46Family`, `perkClassic46Family_properties`.
- `\label{eq:PERK2_StabPnom}`, `\label{eq:PERKCoeffsConstruction}` (Section 4.3.1):
  `perk2MidpointTableau_stabilityFunction`, `perk2_stabPoly_exponent_discrepancy`,
  `perk2SubdiagFromAlpha`, `perk2MidpointTableau_perk2SubdiagFromAlpha_stabilityFunction`.

## Formalization notes

In Section 4.3.1 of `arXiv:2403.05144v1`, `\label{eq:PERK2_StabPnom}` writes the final monomial
of $P_{2; E}(z)$ with exponent $z^{S - E + 2}$ instead of $z^E$
(`perk2_stabPoly_exponent_discrepancy`, `perk2MidpointTableau_stabilityFunction`). Also,
`\label{eq:PERK_ButcherTableauClassic}` prints $a_{6, 4}^{(2)}$ in row $6$, column $5$ of $A^{(2)}$
as a typo for $a_{6, 5}^{(2)}$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_05144

open ButcherTableau NumericalAnalysis.RungeKutta MultirateButcherTableau

private lemma sum_pair_fin {K : Type*} [AddCommMonoid K] {s : ℕ} {j₀ j₁ : Fin s} (hne : j₀ ≠ j₁)
    (g : Fin s → K) (hzero : ∀ j, j ≠ j₀ → j ≠ j₁ → g j = 0) :
    (∑ j : Fin s, g j) = g j₀ + g j₁ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₁⟩),
    Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      (Finset.mem_erase.mp hj).1, add_zero]

section PERK2StabilityAndReconstruction
/-- Totalized natural-number indexing into `Fin s → ℝ`, returning `v ⟨k, hk⟩` if `k < s`
else `0`. -/
def perkFinAt {s : ℕ} (v : Fin s → ℝ) (k : ℕ) : ℝ :=
  if hk : k < s then v ⟨k, hk⟩ else 0
theorem perkFinAt_def {s : ℕ} (v : Fin s → ℝ) (k : ℕ) :
    perkFinAt v k = if hk : k < s then v ⟨k, hk⟩ else 0 := by rfl
@[simp, grind =] theorem perkFinAt_of_lt {s : ℕ} (v : Fin s → ℝ) {k : ℕ} (hk : k < s) :
    perkFinAt v k = v ⟨k, hk⟩ := by simp [perkFinAt, hk]
/-- For every `s`, `c`, `b`, `aSub`, and `z : ℂ`, `(T.stabilityPencil z).det = 1` for
`T = perkTwoColTableau s c b aSub`. -/
theorem det_perkTwoColTableau_stabilityPencil (s : ℕ) (c b aSub : Fin s → ℝ) (z : ℂ) :
    ((perkTwoColTableau s c b aSub).stabilityPencil z).det = 1 := by
  have hexp := perkTwoColTableau_isExplicit s c b aSub
  have hlt : ((perkTwoColTableau s c b aSub).stabilityPencil z).IsLowerTriangular :=
    fun i j hij ↦ by
      have hij_fin : i < j := hij
      rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, ite_eq_right hij_fin.ne,
        ButcherTableau.isExplicit_iff.mp hexp i j hij_fin.le, Complex.ofReal_zero, mul_zero,
        sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, ite_eq_left rfl,
    ButcherTableau.isExplicit_iff.mp hexp i i le_rfl, Complex.ofReal_zero, mul_zero, sub_zero]
private lemma stabilityPencil_inv_mulVec_ones_recurrence {s : ℕ} {T : ButcherTableau s}
    (hdet : ∀ z : ℂ, (T.stabilityPencil z).det = 1) (z : ℂ) (i : Fin s) :
    (((T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) i) =
      1 + z * ∑ j : Fin s, (T.matrix i j : ℂ) *
        (((T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) j) := by
  let y : Fin s → ℂ := (T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)
  have hu : IsUnit (T.stabilityPencil z).det := (hdet z).symm ▸ isUnit_one
  have hy_eq : T.stabilityPencil z *ᵥ y = (1 : Fin s → ℂ) := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hi := congrFun hy_eq i
  rw [ButcherTableau.stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    sub_eq_iff_eq_add] at hi
  rw [show ((T.stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) i = y i from rfl, hi]
  simp only [Matrix.mulVec, dotProduct, ButcherTableau.complexMatrix_apply]; rfl
/-- Stage `0` of `(T.stabilityPencil z)⁻¹ *ᵥ 1` equals `1` for `perkTwoColTableau`. -/
@[simp, grind =] theorem perkTwoColTableau_stabilityPencil_inv_mulVec_ones_zero {s : ℕ} [NeZero s]
    (c b aSub : Fin s → ℝ) (z : ℂ) :
    (((perkTwoColTableau s c b aSub).stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) 0 = 1 := by
  rw [stabilityPencil_inv_mulVec_ones_recurrence
    (det_perkTwoColTableau_stabilityPencil s c b aSub) z 0]
  have h0 : (∑ j : Fin s, ((perkTwoColTableau s c b aSub).matrix 0 j : ℂ) *
      (((perkTwoColTableau s c b aSub).stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [perkTwoColTableau_matrix_apply]
  rw [h0, mul_zero, add_zero]
/-- Closed-form stage stability polynomial recursion for `perkTwoColTableau`: for every `m : Fin s`
with `1 ≤ m.1`, `((I - z A_ℂ)⁻¹ 1)_m` expands in powers `z ^ r` (`2 ≤ r ≤ m.1`) weighted by
`c_{m + 1 - r} * ∏_{j < r - 1} aSub_{m - j}`. -/
theorem perkTwoColTableau_stabilityPencil_inv_mulVec_ones_of_pos {s : ℕ}
    (c b aSub : Fin s → ℝ) (z : ℂ) {m : Fin s} (hm : 1 ≤ m.1) :
    (((perkTwoColTableau s c b aSub).stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)) m =
      1 + (c m : ℂ) * z +
        ∑ r ∈ Finset.Ico 2 (m.1 + 1),
          (perkFinAt c (m.1 + 1 - r) : ℂ) *
            (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (m.1 - j) : ℂ)) * z ^ r := by
  have : NeZero s := ⟨by omega⟩
  let y : Fin s → ℂ := ((perkTwoColTableau s c b aSub).stabilityPencil z)⁻¹ *ᵥ (1 : Fin s → ℂ)
  change y m = _
  suffices hrec : ∀ n : ℕ, 1 ≤ n → (hn : n < s) →
      y ⟨n, hn⟩ = 1 + (c ⟨n, hn⟩ : ℂ) * z +
        ∑ r ∈ Finset.Ico 2 (n + 1),
          (perkFinAt c (n + 1 - r) : ℂ) *
            (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (n - j) : ℂ)) * z ^ r from
    hrec m.1 hm m.2
  intro n; induction n with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ hk; cases k with
    | zero =>
      dsimp only [y]
      rw [stabilityPencil_inv_mulVec_ones_recurrence
        (det_perkTwoColTableau_stabilityPencil s c b aSub) z ⟨1, hk⟩,
        Finset.sum_eq_single (0 : Fin s)]
      · rw [show Finset.Ico 2 2 = ∅ by simp, Finset.sum_empty, add_zero,
          perkTwoColTableau_stabilityPencil_inv_mulVec_ones_zero]
        simp [perkTwoColTableau_matrix_apply]; ring
      · intro j _ hj0
        have hv0 : j.1 ≠ 0 := Fin.val_ne_of_ne hj0
        simp [perkTwoColTableau_matrix_apply, hv0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ d =>
      let idx : Fin s := ⟨d + 2, hk⟩; let j0 : Fin s := 0; let j1 : Fin s := ⟨d + 1, by omega⟩
      have hj01 : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j0, j1] at hv; omega
      have hstep : y idx =
          1 + z * (((c idx - aSub idx : ℝ) : ℂ) * y j0 + (aSub idx : ℂ) * y j1) := by
        dsimp only [y]
        rw [stabilityPencil_inv_mulVec_ones_recurrence
          (det_perkTwoColTableau_stabilityPencil s c b aSub) z idx,
          sum_pair_fin hj01 _ fun j h0 h1 ↦ by
            have hv0 : j.1 ≠ 0 := Fin.val_ne_of_ne h0
            have hv1 : j.1 + 1 ≠ d + 2 := fun h ↦ h1 (Fin.ext (by dsimp [j1]; omega))
            simp [perkTwoColTableau_matrix_apply, show idx.1 ≠ 0 by dsimp [idx]; omega,
              show idx.1 ≠ 1 by dsimp [idx]; omega, hv0,
              show j.1 + 1 ≠ idx.1 by dsimp [idx]; exact hv1]]
        have hj0v : j0.1 = 0 := rfl
        have hj1v : j1.1 ≠ 0 := by dsimp [j1]; omega
        have hj1s : j1.1 + 1 = idx.1 := by dsimp [j1, idx]
        have hidx0 : idx.1 ≠ 0 := by dsimp [idx]; omega
        have hidx1 : idx.1 ≠ 1 := by dsimp [idx]; omega
        simp [perkTwoColTableau_matrix_apply, hidx0, hidx1, hj0v, hj1v, hj1s]
      have hy0 : y j0 = 1 :=
        perkTwoColTableau_stabilityPencil_inv_mulVec_ones_zero c b aSub z
      rw [hstep, hy0, show y j1 = y ⟨d + 1, by omega⟩ from rfl, ih (Nat.succ_pos d) (by omega)]
      have hsplit_sum :
          (∑ r ∈ Finset.Ico 2 (d + 3),
            (perkFinAt c (d + 3 - r) : ℂ) *
              (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (d + 2 - j) : ℂ)) * z ^ r) =
            (c ⟨d + 1, by omega⟩ : ℂ) * (aSub idx : ℂ) * z ^ 2 +
              ∑ r ∈ Finset.Ico 2 (d + 2),
                z * ((aSub idx : ℂ) * ((perkFinAt c (d + 2 - r) : ℂ) *
                  (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (d + 1 - j) : ℂ)) * z ^ r)) := by
        rw [show Finset.Ico 2 (d + 3) = insert 2 (Finset.Ico 3 (d + 3)) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        congr 1
        · simp [perkFinAt_of_lt c (by omega : d + 1 < s),
            perkFinAt_of_lt aSub (by omega : d + 2 < s), idx]
        · refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
            (fun r' hr' ↦ ⟨r' + 1, ?_, by omega⟩) (fun r hr ↦ ?_)
          · simp only [Finset.mem_Ico] at hr ⊢; omega
          · simp only [Finset.mem_Ico] at hr₁ hr₂; omega
          · simp only [Finset.mem_Ico] at hr' ⊢; omega
          · have hr' := Finset.mem_Ico.mp hr
            have hc_eq : d + 3 - r = d + 2 - (r - 1) := by omega
            have hprod : (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (d + 2 - j) : ℂ)) =
                (aSub idx : ℂ) *
                  ∏ j ∈ Finset.range (r - 1 - 1), (perkFinAt aSub (d + 1 - j) : ℂ) := by
              rw [show r - 1 = (r - 1 - 1) + 1 by omega, Finset.prod_range_succ']
              simp only [Nat.sub_zero, perkFinAt_of_lt aSub (by omega : d + 2 < s), mul_comm]
              congr 1
              exact Finset.prod_congr rfl fun j _ ↦ by
                rw [show d + 2 - (j + 1) = d + 1 - j by omega]
            have hpow : z ^ r = z * z ^ (r - 1) := by
              conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
            rw [hc_eq, hprod, hpow]; ring
      rw [hsplit_sum, ← Finset.mul_sum, ← Finset.mul_sum]; push_cast; ring

private lemma prod_subdiag_eq_Icc {s : ℕ} (aSub : Fin s → ℝ) {k : ℕ} (hk3 : 3 ≤ k) (hks : k ≤ s) :
    (∏ j ∈ Finset.range (k - 2), (perkFinAt aSub (s - 1 - j) : ℂ)) =
      ∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ) := by
  refine Finset.prod_bij (fun j _ ↦ s - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun l hl ↦ ⟨s - 1 - l, ?_, ?_⟩) (fun _ _ ↦ rfl)
  · have hj' := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Nat.add_left_cancel (n := s - 1 - j₁) (by
      have hks' : k - 2 ≤ s - 1 := by omega
      rw [Nat.sub_add_cancel (Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj₁) hks')),
        h, Nat.sub_add_cancel (Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj₂) hks'))])
  · have hl' := Finset.mem_Icc.mp hl; exact Finset.mem_range.mpr (by omega)
  · have hl' := Finset.mem_Icc.mp hl; omega

/-- Repaired closed-form stability polynomial for `perk2MidpointTableau` (`2 ≤ E ≤ s`,
`c ⟨s - 1, _⟩ = 1 / 2`, and `aSub i = 0` for `2 ≤ i.1 ≤ s - E + 1`):
$$R(z) = 1 + z + \tfrac{1}{2} z^2 + \sum_{k=3}^E c_{S+1-k}
  \Bigl(\prod_{l=S+2-k}^{S-1} a^{\mathrm{sub}}_l\Bigr) z^k.$$ -/
theorem perk2MidpointTableau_stabilityFunction {s E : ℕ} (hE2 : 2 ≤ E) (hEs : E ≤ s)
    {c aSub : Fin s → ℝ} (hclast : c ⟨s - 1, by omega⟩ = 1 / 2)
    (hvanish : ∀ i : Fin s, 2 ≤ i.1 → i.1 ≤ s - E + 1 → aSub i = 0) (z : ℂ) :
    (perk2MidpointTableau s c aSub).stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 +
        ∑ k ∈ Finset.Icc 3 E,
          (perkFinAt c (s + 1 - k) : ℂ) *
            (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ k := by
  have hs2 : 2 ≤ s := hE2.trans hEs
  have hdet : ((perk2MidpointTableau s c aSub).stabilityPencil z).det ≠ 0 := by
    rw [perk2MidpointTableau_def, det_perkTwoColTableau_stabilityPencil]; exact one_ne_zero
  rw [(perk2MidpointTableau s c aSub).stabilityFunction_of_det_ne_zero hdet]
  have hdot : dotProduct (perk2MidpointTableau s c aSub).complexWeights
      (((perk2MidpointTableau s c aSub).stabilityPencil z)⁻¹ *ᵥ 1) =
      (((perkTwoColTableau s c (perk2MidpointWeights s) aSub).stabilityPencil z)⁻¹ *ᵥ 1)
        ⟨s - 1, by omega⟩ := by
    rw [dotProduct, Finset.sum_eq_single ⟨s - 1, by omega⟩]
    · simp [perk2MidpointTableau_def, ButcherTableau.complexWeights_apply,
        perk2MidpointWeights_apply, show s - 1 + 1 = s by omega]
    · intro i _ hi
      have hne : i.1 + 1 ≠ s := fun h ↦ hi (Fin.ext (by dsimp at h ⊢; omega))
      simp [perk2MidpointTableau_def, ButcherTableau.complexWeights_apply,
        perk2MidpointWeights_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdot, perkTwoColTableau_stabilityPencil_inv_mulVec_ones_of_pos _ _ _ z
    (m := ⟨s - 1, by omega⟩) (by dsimp; omega)]
  have hreidx :
      (∑ r ∈ Finset.Ico 2 (s - 1 + 1),
        (perkFinAt c (s - 1 + 1 - r) : ℂ) *
          (∏ j ∈ Finset.range (r - 1), (perkFinAt aSub (s - 1 - j) : ℂ)) * z ^ r) =
      ∑ k ∈ Finset.Icc 3 s,
        (perkFinAt c (s + 1 - k) : ℂ) *
          (∏ j ∈ Finset.range (k - 2), (perkFinAt aSub (s - 1 - j) : ℂ)) * z ^ (k - 1) := by
    refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, ?_, ?_⟩) (fun r hr ↦ ?_)
    · have hr' := Finset.mem_Ico.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hk' := Finset.mem_Icc.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hk' := Finset.mem_Icc.mp hk; omega
    · have hr' := Finset.mem_Ico.mp hr
      rw [show s - 1 + 1 - r = s + 1 - (r + 1) by omega]; simp
  rw [hreidx]
  have htrunc :
      (∑ k ∈ Finset.Icc 3 s,
        (perkFinAt c (s + 1 - k) : ℂ) *
          (∏ j ∈ Finset.range (k - 2), (perkFinAt aSub (s - 1 - j) : ℂ)) * z ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 3 E,
        (perkFinAt c (s + 1 - k) : ℂ) *
          (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ (k - 1) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hEs)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkE := Finset.mem_Icc.mp hk
      rw [prod_subdiag_eq_Icc aSub hkE.1 (hkE.2.trans hEs)]
    · intro k hk hnot
      have hk_s := Finset.mem_Icc.mp hk
      have hk_gt : E < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot hk_s.1
      have hzero_prod : (∏ j ∈ Finset.range (k - 2), (perkFinAt aSub (s - 1 - j) : ℂ)) = 0 := by
        refine Finset.prod_eq_zero (i := E - 2) (Finset.mem_range.mpr (by omega)) ?_
        have hzero_a := hvanish ⟨s - 1 - (E - 2), by omega⟩ (by dsimp; omega) (by dsimp; omega)
        simp [perkFinAt_of_lt aSub (by omega : s - 1 - (E - 2) < s), hzero_a]
      rw [hzero_prod, mul_zero, zero_mul]
  rw [htrunc, hclast]
  have hmul : z * (1 + ((1 / 2 : ℝ) : ℂ) * z +
      ∑ k ∈ Finset.Icc 3 E,
        (perkFinAt c (s + 1 - k) : ℂ) *
          (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ (k - 1)) =
      z + (1 / 2 : ℂ) * z ^ 2 +
      ∑ k ∈ Finset.Icc 3 E,
        (perkFinAt c (s + 1 - k) : ℂ) *
          (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ k := by
    rw [mul_add, mul_add, Finset.mul_sum]; congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← mul_assoc, mul_comm z, mul_assoc, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ k), ← mul_assoc]
  rw [hmul, ← add_assoc, ← add_assoc]

/-- Literal evaluation of Equation `\label{eq:PERK2_StabPnom}` (`article.tex`, line 1307) when
`3 ≤ E ≤ s`, where the final `k = E` monomial is printed with exponent `z ^ (s - E + 2)` instead of
`z ^ E`. -/
noncomputable def paperPerk2StabPolyVal (s E : ℕ) (c aSub : Fin s → ℝ) (z : ℂ) : ℂ :=
  1 + z + (1 / 2 : ℂ) * z ^ 2 +
    (∑ k ∈ Finset.Ico 3 E,
      (perkFinAt c (s + 1 - k) : ℂ) *
        (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ k) +
    (perkFinAt c (s + 1 - E) : ℂ) *
      (∏ l ∈ Finset.Icc (s + 2 - E) (s - 1), (perkFinAt aSub l : ℂ)) * z ^ (s - E + 2)

/-- **Statement Discrepancy Witness for Equation (4.6)**:
for `s = 5` stages and `E = 3` evaluations with `c = ![0, 1/8, 2/8, 3/8, 1/2]` and
`aSub = ![0, 0, 0, 0, 1/3]`, the genuine `perk2MidpointTableau` satisfies all standing assumptions
(`IsExplicit`, `IsNodeConsistent`, `IsOrderTwo`, non-negative matrix entries, and vanishing of
early subdiagonals), yet `s - E + 2 = 4 ≠ 3 = E`, its true stability polynomial is cubic
`1 + z + (1 / 2) z^2 + (1 / 8) z^3`, and at `z = 2` it evaluates to `6` whereas the literal printed
exponent `z ^ (s - E + 2)` gives `7`. -/
theorem perk2_stabPoly_exponent_discrepancy :
    let c : Fin 5 → ℝ := ![0, 1 / 8, 2 / 8, 3 / 8, 1 / 2]
    let aSub : Fin 5 → ℝ := ![0, 0, 0, 0, 1 / 3]
    let T : ButcherTableau 5 := perk2MidpointTableau 5 c aSub
    (5 - 3 + 2 : ℕ) = 4 ∧ (4 : ℕ) ≠ 3 ∧
      T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrderTwo ∧
      (∀ i j : Fin 5, 0 ≤ T.matrix i j) ∧
      (∀ z : ℂ, T.stabilityFunction z = 1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 8 : ℂ) * z ^ 3) ∧
      T.stabilityFunction 2 = 6 ∧
      paperPerk2StabPolyVal 5 3 c aSub 2 = 7 ∧
      T.stabilityFunction 2 ≠ paperPerk2StabPolyVal 5 3 c aSub 2 := by
  intro c aSub T
  have hexp : T.IsExplicit := perkTwoColTableau_isExplicit 5 c (perk2MidpointWeights 5) aSub
  have hnc : T.IsNodeConsistent := perkTwoColTableau_isNodeConsistent (by simp [c]) _ aSub
  have hord : T.IsOrderTwo := perk2MidpointTableau_isOrderTwo (by omega) (by simp [c]) aSub
  have hnn : ∀ i j : Fin 5, 0 ≤ T.matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [T, perk2MidpointTableau_def, perkTwoColTableau_def, c, aSub]
  have hstab : ∀ z : ℂ, T.stabilityFunction z =
      1 + z + (1 / 2 : ℂ) * z ^ 2 + (1 / 8 : ℂ) * z ^ 3 := fun z ↦ by
    have h := perk2MidpointTableau_stabilityFunction (s := 5) (E := 3) (by omega) (by omega)
      (c := c) (aSub := aSub) (by simp [c])
      (fun i hi2 hi3 ↦ by fin_cases i <;> simp_all [aSub]) z
    rw [h, show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton,
      show Finset.Icc (5 + 2 - 3) (5 - 1) = {4} by decide, Finset.prod_singleton,
      show (5 + 1 - 3 : ℕ) = 3 by omega, perkFinAt_of_lt c (by omega : 3 < 5),
      perkFinAt_of_lt aSub (by omega : 4 < 5)]
    have hc3 : c ⟨3, by omega⟩ = 3 / 8 := by simp [c]
    have ha4 : aSub ⟨4, by omega⟩ = 1 / 3 := by simp [aSub]
    rw [hc3, ha4]; push_cast; ring
  have hT2 : T.stabilityFunction 2 = 6 := by rw [hstab 2]; norm_num
  have hP2 : paperPerk2StabPolyVal 5 3 c aSub 2 = 7 := by
    rw [paperPerk2StabPolyVal, show Finset.Ico 3 3 = ∅ by simp, Finset.sum_empty, add_zero,
      show Finset.Icc (5 + 2 - 3) (5 - 1) = {4} by decide, Finset.prod_singleton,
      show (5 + 1 - 3 : ℕ) = 3 by omega, show (5 - 3 + 2 : ℕ) = 4 by omega,
      perkFinAt_of_lt c (by omega : 3 < 5), perkFinAt_of_lt aSub (by omega : 4 < 5)]
    have hc3 : c ⟨3, by omega⟩ = 3 / 8 := by simp [c]
    have ha4 : aSub ⟨4, by omega⟩ = 1 / 3 := by simp [aSub]
    rw [hc3, ha4]; norm_num
  exact ⟨rfl, by omega, hexp, hnc, hord, hnn, hstab, hT2, hP2, by rw [hT2, hP2]; norm_num⟩

/-- Sequential index-offset recurrence $a_{S - i} = \frac{\alpha_{3 + i}}{c_{S - i - 1}}
\prod_{j=0}^{i-1} \frac{1}{a_{S - j}}$ (`\label{eq:PERKCoeffsConstruction}`, line 1315) producing
the reverse-indexed subdiagonal entries from `i = 0` (`a_S`) up to `i = E - 3`. -/
noncomputable def perk2SubdiagAux (s : ℕ) (c : Fin s → ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | i =>
    if h : i + 2 ≤ s ∧ 0 < s then
      (α (3 + i) / c ⟨s - 2 - i, by omega⟩) *
        ∏ j : Fin i, (perk2SubdiagAux s c α j.1)⁻¹
    else 0
termination_by i => i
theorem perk2SubdiagAux_def (s : ℕ) (c : Fin s → ℝ) (α : ℕ → ℝ) (i : ℕ) :
    perk2SubdiagAux s c α i =
      if h : i + 2 ≤ s ∧ 0 < s then
        (α (3 + i) / c ⟨s - 2 - i, by omega⟩) *
          ∏ j : Fin i, (perk2SubdiagAux s c α j.1)⁻¹
      else 0 := by
  conv_lhs => rw [perk2SubdiagAux]
/-- Subdiagonal vector `aSub : Fin s → ℝ` reconstructed from monomial coefficients `α` via
Equation `\label{eq:PERKCoeffsConstruction}` for an `s`-stage, `E`-evaluation 2nd-order P-ERK
method (`0` on unused early stages `l < s + 2 - E`). -/
noncomputable def perk2SubdiagFromAlpha (s E : ℕ) (c : Fin s → ℝ) (α : ℕ → ℝ) : Fin s → ℝ :=
  fun l ↦ if 2 ≤ l.1 ∧ s + 2 - E ≤ l.1 then perk2SubdiagAux s c α (s - 1 - l.1) else 0
theorem perk2SubdiagFromAlpha_def (s E : ℕ) (c : Fin s → ℝ) (α : ℕ → ℝ) :
    perk2SubdiagFromAlpha s E c α =
      fun l ↦ if 2 ≤ l.1 ∧ s + 2 - E ≤ l.1 then perk2SubdiagAux s c α (s - 1 - l.1) else 0 :=
  by rfl
private lemma prod_perk2SubdiagAux {s E : ℕ} (hEs : E ≤ s) {c : Fin s → ℝ} {α : ℕ → ℝ}
    (hc : ∀ j : Fin s, 1 ≤ j.1 → j.1 ≤ s - 2 → c j ≠ 0)
    (hα : ∀ k : ℕ, 3 ≤ k → k ≤ E - 1 → α k ≠ 0) :
    ∀ m : ℕ, (hm : m + 3 ≤ E) →
      (c ⟨s - 2 - m, by omega⟩ * ∏ j ∈ Finset.range (m + 1), perk2SubdiagAux s c α j =
          α (3 + m)) ∧
        (m + 4 ≤ E → perk2SubdiagAux s c α m ≠ 0) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmE
    have hm_bound : m + 2 ≤ s ∧ 0 < s := ⟨by omega, by omega⟩
    have hc_ne : c ⟨s - 2 - m, by omega⟩ ≠ 0 :=
      hc ⟨s - 2 - m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hprod_prev_ne : (∏ j ∈ Finset.range m, perk2SubdiagAux s c α j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        have hj_lt : j < m := Finset.mem_range.mp hj
        exact (ih j hj_lt (by omega)).2 (by omega)
    have hfin_eq : (∏ j : Fin m, (perk2SubdiagAux s c α j.1)⁻¹) =
        (∏ j ∈ Finset.range m, perk2SubdiagAux s c α j)⁻¹ := by
      rw [← Fin.prod_univ_eq_prod_range (fun j ↦ perk2SubdiagAux s c α j) m,
        Finset.prod_inv_distrib]
    have hprod_eq : c ⟨s - 2 - m, by omega⟩ *
        ∏ j ∈ Finset.range (m + 1), perk2SubdiagAux s c α j = α (3 + m) := by
      rw [Finset.prod_range_succ, perk2SubdiagAux_def]
      split_ifs
      rw [hfin_eq]; field_simp [hc_ne, hprod_prev_ne]
    refine ⟨hprod_eq, fun hm4 hzero ↦ ?_⟩
    rw [Finset.prod_range_succ, hzero, mul_zero, mul_zero] at hprod_eq
    exact hα (3 + m) (by omega) (by omega) hprod_eq.symm
/-- **Exact Stability Polynomial Realization for Reconstructed 2nd-Order P-ERK Coefficients**:
for `2 ≤ E ≤ s`, `c ⟨s - 1, _⟩ = 1 / 2`, non-zero free
abscissae `c j ≠ 0` (`1 ≤ j ≤ s - 2`), and non-zero intermediate monomial coefficients `α k ≠ 0`
(`3 ≤ k ≤ E - 1`), `perk2MidpointTableau s c (perk2SubdiagFromAlpha s E c α)` has stability
function equal to `(perkMonomialStabPolyComplex 2 E α).eval z` for every `z : ℂ`. -/
theorem perk2MidpointTableau_perk2SubdiagFromAlpha_stabilityFunction {s E : ℕ}
    (hE2 : 2 ≤ E) (hEs : E ≤ s) {c : Fin s → ℝ} {α : ℕ → ℝ}
    (hclast : c ⟨s - 1, by omega⟩ = 1 / 2)
    (hc : ∀ j : Fin s, 1 ≤ j.1 → j.1 ≤ s - 2 → c j ≠ 0)
    (hα : ∀ k : ℕ, 3 ≤ k → k ≤ E - 1 → α k ≠ 0) (z : ℂ) :
    (perk2MidpointTableau s c (perk2SubdiagFromAlpha s E c α)).stabilityFunction z =
      (perkMonomialStabPolyComplex 2 E α).eval z := by
  have hvanish : ∀ i : Fin s, 2 ≤ i.1 → i.1 ≤ s - E + 1 → perk2SubdiagFromAlpha s E c α i = 0 :=
    fun i _ hi_le ↦ ite_eq_right (by omega : ¬ (2 ≤ i.1 ∧ s + 2 - E ≤ i.1))
  rw [perk2MidpointTableau_stabilityFunction hE2 hEs hclast hvanish z,
    perkMonomialStabPolyComplex_def, Polynomial.eval_map, perkMonomialStabPoly_def,
    ← Polynomial.coe_eval₂RingHom, map_add,
    show Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (∑ i ∈ Finset.range (2 + 1), Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) =
      ∑ i ∈ Finset.range (2 + 1), Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) from map_sum _ _ _,
    show Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (∑ i ∈ Finset.Ico (2 + 1) (E + 1), Polynomial.monomial i (α i)) =
      ∑ i ∈ Finset.Ico (2 + 1) (E + 1), Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
        (Polynomial.monomial i (α i)) from map_sum _ _ _,
    Polynomial.coe_eval₂RingHom]
  have hbase : (∑ i ∈ Finset.range (2 + 1),
      Polynomial.eval₂ (algebraMap ℝ ℂ) z (Polynomial.monomial i ((i.factorial : ℝ)⁻¹))) =
      1 + z + (1 / 2 : ℂ) * z ^ 2 := by simp [Finset.sum_range_succ, Nat.factorial]
  rw [hbase]; congr 1
  rw [show Finset.Icc 3 E = Finset.Ico (2 + 1) (E + 1) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds := Finset.mem_Ico.mp hk
  rw [Polynomial.eval₂_monomial, Complex.coe_algebraMap]
  have hprod_reidx :
      (∏ l ∈ Finset.Icc (s + 2 - k) (s - 1), (perkFinAt (perk2SubdiagFromAlpha s E c α) l : ℂ)) =
      ∏ j ∈ Finset.range (k - 2), (perk2SubdiagAux s c α j : ℂ) := by
    rw [← prod_subdiag_eq_Icc (perk2SubdiagFromAlpha s E c α) (by omega) (by omega)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    have hcond : 2 ≤ s - 1 - j ∧ s + 2 - E ≤ s - 1 - j := ⟨by omega, by omega⟩
    rw [perkFinAt_of_lt _ (by omega : s - 1 - j < s)]
    simp [perk2SubdiagFromAlpha_def, hcond, show s - 1 - (s - 1 - j) = j by omega]
  rw [hprod_reidx, perkFinAt_of_lt c (by omega : s + 1 - k < s),
    show (⟨s + 1 - k, by omega⟩ : Fin s) = ⟨s - 2 - (k - 3), by omega⟩ from
      Fin.ext (by dsimp; omega), show k - 2 = k - 3 + 1 by omega]
  have hrec := congrArg Complex.ofReal (prod_perk2SubdiagAux hEs hc hα (k - 3) (by omega)).1
  simpa [show 3 + (k - 3) = k by omega] using congrArg (· * z ^ k) hrec
/-- Shared 6-stage abscissa vector `c = ![0, 1/10, 2/10, 3/10, 4/10, 5/10]` of the classic `{4, 6}`
second-order P-ERK family (`\label{eq:PERK_ButcherTableauClassic}`, lines 663–678). -/
noncomputable def perkClassic46Nodes : Fin 6 → ℝ :=
  ![0, 1 / 10, 2 / 10, 3 / 10, 4 / 10, 5 / 10]
theorem perkClassic46Nodes_def :
    perkClassic46Nodes = ![0, 1 / 10, 2 / 10, 3 / 10, 4 / 10, 5 / 10] := by rfl
/-- The classic 2-partition, 6-stage `{4, 6}` second-order P-ERK family from Equation
`\label{eq:PERK_ButcherTableauClassic}` & `\label{eq:PERK_StabPolys}` reconstructed from monomial
coefficient vectors `α₁, α₂ : ℕ → ℝ` (with `A^{(2)}_{6, 5}` in column `5` of row `6`, repairing
the subscript typo `a_{6, 4}^{(2)}` printed in `article.tex` line 674). -/
noncomputable def perkClassic46Family (α₁ α₂ : ℕ → ℝ) : MultirateButcherTableau 2 6 :=
  perkTwoColFamily perkClassic46Nodes (perk2MidpointWeights 6)
    ![perk2SubdiagFromAlpha 6 4 perkClassic46Nodes α₁,
      perk2SubdiagFromAlpha 6 6 perkClassic46Nodes α₂]
theorem perkClassic46Family_def (α₁ α₂ : ℕ → ℝ) :
    perkClassic46Family α₁ α₂ =
      perkTwoColFamily perkClassic46Nodes (perk2MidpointWeights 6)
        ![perk2SubdiagFromAlpha 6 4 perkClassic46Nodes α₁,
          perk2SubdiagFromAlpha 6 6 perkClassic46Nodes α₂] := by rfl
/-- **Structural and Stability Polynomial Theorem for `perkClassic46Family`**:
`perkClassic46Family α₁ α₂`
is explicit, internally consistent, has shared weights, satisfies P-series order 2, and when
`α₁ 3 ≠ 0` and `α₂ 3, α₂ 4, α₂ 5 ≠ 0`, its component stability functions match
`perkMonomialStabPolyComplex 2 4 α₁` and `perkMonomialStabPolyComplex 2 6 α₂` on `ℂ`. -/
theorem perkClassic46Family_properties {α₁ α₂ : ℕ → ℝ} (hα₁ : α₁ 3 ≠ 0)
    (hα₂3 : α₂ 3 ≠ 0) (hα₂4 : α₂ 4 ≠ 0) (hα₂5 : α₂ 5 ≠ 0) :
    let P := perkClassic46Family α₁ α₂
    P.IsExplicit ∧ P.IsInternallyConsistent ∧ P.HasSharedWeights ∧ P.IsPSeriesOrderTwo ∧
      (∀ z : ℂ, (P.tableau 0).stabilityFunction z =
        (perkMonomialStabPolyComplex 2 4 α₁).eval z) ∧
      (∀ z : ℂ, (P.tableau 1).stabilityFunction z =
        (perkMonomialStabPolyComplex 2 6 α₂).eval z) := by
  intro P
  have hc0 : perkClassic46Nodes ⟨0, by omega⟩ = 0 := by simp [perkClassic46Nodes]
  have hclast : perkClassic46Nodes ⟨6 - 1, by omega⟩ = 1 / 2 := by norm_num [perkClassic46Nodes]
  have hc_ne : ∀ j : Fin 6, 1 ≤ j.1 → j.1 ≤ 6 - 2 → perkClassic46Nodes j ≠ 0 :=
    fun j hj1 hj4 ↦ by fin_cases j <;> simp_all [perkClassic46Nodes]
  refine ⟨perkTwoColFamily_isExplicit _ _ _, perkTwoColFamily_isInternallyConsistent hc0 _ _,
    perkTwoColFamily_hasSharedWeights _ _ _,
    perk2MidpointFamily_isPSeriesOrderTwo (by omega) hc0 hclast _, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact perk2MidpointTableau_perk2SubdiagFromAlpha_stabilityFunction (by omega) (by omega)
      hclast hc_ne (fun k hk3 hk3' ↦ by interval_cases k; exact hα₁) z
  · exact perk2MidpointTableau_perk2SubdiagFromAlpha_stabilityFunction (by omega) le_rfl
      hclast hc_ne (fun k hk3 hk5 ↦ by interval_cases k; exacts [hα₂3, hα₂4, hα₂5]) z
end PERK2StabilityAndReconstruction

end Papers.arxiv_2403_05144
