module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2408_03821.NonRadialStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Non-Radial Energetic Stability, Tensor Monotonicity, and Full Classification

Formalization of the remaining results of Section 6.2 (lines 2168–2181) and all of Section 6.3
(lines 2185–2205) from `arXiv:2408.03821v1`:

1. **Section 6.2 (`\eqref{snr}` along the non-radial curve & tensor vs. vector monotonicity)**:
   - Exact algebraic formulas for all four `\eqref{snr}` expressions at `![λ₁, λ₁, λ₂]`
     (`cgPrincipalBiot_two_equal_snr_eqs`), and their exact values along
     `λ₂ = nonRadialStretch2 M λ₁` (in particular `(T₁ - T₃)/(λ₁ - λ₂) = 0` identically on the
     equilibrium curve when `λ₁ ≠ λ*`, and `(T₁ + T₀)/(2 λ₁)` and `(T₁ + T₃)/(λ₁ + λ₂)` are
     strictly positive).
   - Full energetic stability characterization along the non-radial curve
     (`energeticStability_nonRadialCurve_iff`), genuinely non-radial characterization for
     `λ₁ ≠ λ*` (`energeticStability_nonRadialCurve_iff_of_ne_crit`), and branch characterizations
     (`nonRadialBranchUpper_energeticStable`, `nonRadialBranchLower_not_energeticStable`):
     energetic stability holds on the curve iff `λ^♭ ≤ λ₁ ∨ λ₁ = λ*` (and for `λ₁ ≠ λ*`, iff
     `λ^♭ ≤ λ₁`).
   - Failure of tensor-level `IsLocallyStronglyMonotoneAt (cgBiotStress M)` at every non-radial
     solution `U = Qᵀ * diagonal ![λ₁, λ₁, λ₂] * Q` (`λ₁ ≠ λ₂`) via planar `Matrix.givensMatrix`
     conjugations (`not_isLocallyStronglyMonotoneAt_cgBiotStress_of_nonRadial`), contrasted with
     strong vector monotonicity on `λ^♭ < λ₁` (`NonRadialStability`) and positive semidefiniteness
     of `D T̂` on `λ^♭ ≤ λ₁ ∨ λ₁ = λ*`.
2. **Section 6.3 (Unequal principal stretches and complete `Sym++(3)` classification)**:
   - Exact factored differences `T₁ - T₃` and `T₂ - T₃` and explicit `T₃` formula (`\eqref{pbs}` /
     lines 2196–2198).
   - Impossibility of three pairwise distinct positive stretches solving `T_Biot(U) = α • 1`
     (`not_pairwise_ne_cgPrincipalBiot_eq`, `no_three_distinct_cgBiotStress_sol`), proved without
     relying on numerical plots (`Figure \ref{bif2}`).
   - Complete `Sym++(3)` classification theorem (`cgBiotStress_eq_smul_one_classification`):
     every positive definite solution to `cgBiotStress M U = α • 1` (`M > 2 / 3`) is orthogonally
     conjugate (`U = Qᵀ * diagonal v * Q` with `Q ∈ O(3)`) to either the unique radial stretch
     `![radialStretchSol M α, radialStretchSol M α, radialStretchSol M α]` or (when
     `nonRadialMinLoad M ≤ α`) a coordinate permutation of one of the two non-radial branches.

## Main declarations

- `Papers.«arxiv-2408.03821».cgPrincipalBiot_two_equal_snr_eqs`,
  `Papers.«arxiv-2408.03821».cgPrincipalBiot_nonRadialCurve_snr_eqs`,
  `Papers.«arxiv-2408.03821».energeticStability_nonRadialCurve_iff`,
  `Papers.«arxiv-2408.03821».energeticStability_nonRadialCurve_iff_of_ne_crit`,
  `Papers.«arxiv-2408.03821».nonRadialBranchUpper_energeticStable`,
  `Papers.«arxiv-2408.03821».nonRadialBranchLower_not_energeticStable`,
  `Papers.«arxiv-2408.03821».not_isLocallyStronglyMonotoneAt_cgBiotStress_of_nonRadial`.
- `Papers.«arxiv-2408.03821».cgPrincipalBiot_sub_eq`,
  `Papers.«arxiv-2408.03821».cgPrincipalBiot_two_eq_two_of_eq`,
  `Papers.«arxiv-2408.03821».not_pairwise_ne_cgPrincipalBiot_eq`,
  `Papers.«arxiv-2408.03821».no_three_distinct_cgBiotStress_sol`,
  `Papers.«arxiv-2408.03821».cgBiotStress_eq_smul_one_classification`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), Section 6.2
  (lines 2168–2181) and Section 6.3 (lines 2185–2205).

## Formalization notes

- In `arXiv:2408.03821v1`, Section 6.2 line 2176 asserts that the first two inequalities of
  `\eqref{snr}` are both equivalent to `m₂^Biot > 0` (`λ₁ ≥ λ*`), whereas along the non-radial
  equilibrium curve `(T₁ - T₃)/(λ₁ - λ₂) = 0` identically (`T₁ = T₃ = α`), regardless of
  `m₂^Biot` (and `T₁ - T₃` is `(λ₁ - λ₂)` times a factor with opposite sign on `λ₁²` vs `λ₁ λ₂`).
- Line 2180 asserts both that non-radial energetic stability is equivalent to monotonicity of
  `U ↦ T_Biot(U)` at those points (whereas `IsLocallyStronglyMonotoneAt (cgBiotStress M)` fails at
  every non-radial solution `U = Qᵀ * diagonal ![λ₁, λ₁, λ₂] * Q`, `λ₁ ≠ λ₂`, because `T_Biot` is
  constant along `SO(3)` orbits `Rᵀ U R`, while vector monotonicity of `D T̂` characterizes
  `λ₁ ≥ λ^♭`) and reverses the radial inequality as `1 ≥ λ₁ ≥ λ*` (compare Eq. (1951):
  `1 ≤ λ₁ ≤ λ*`).
-/

public section

namespace Papers.arxiv_2408_03821

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Non-Radial `\eqref{snr}` Identities and Energetic Stability -/
section NonRadialEnergeticStability

/-- Exact algebraic formulas for all four `\eqref{snr}` expressions on a general
two-equal-stretch configuration `![lam1, lam1, lam2]` (`lam1 ≠ 0`, `lam2 ≠ 0`,
`lam1 ≠ lam2`, `lam1 + lam2 ≠ 0`). -/
theorem cgPrincipalBiot_two_equal_snr_eqs (M : ℝ) {lam1 lam2 : ℝ} (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0)
    (hne : lam1 ≠ lam2) (hsum : lam1 + lam2 ≠ 0) :
    let v : Fin 3 → ℝ := ![lam1, lam1, lam2]
    let J := cgPrincipalBiotJac M v
    let T := cgPrincipalBiot M v
    J 0 0 - J 0 1 =
        ((2 - 3 * M) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 ^ 2 + 4) / (6 * lam1 ^ 2) ∧
      (T 1 - T 2) / (lam1 - lam2) =
        ((2 - 3 * M) * lam1 ^ 4 * lam2 ^ 2 + 3 * M + 6 * lam1 * lam2 + 4) / (6 * lam1 * lam2) ∧
      (T 1 + T 0) / (2 * lam1) =
        ((3 * M - 2) * lam1 ^ 4 * lam2 ^ 2 - 3 * M + 6 * lam1 ^ 2 - 4) / (6 * lam1 ^ 2) ∧
      (T 1 + T 2) / (lam1 + lam2) =
        (1 / 6 : ℝ) * ((3 * M - 2) * lam1 ^ 3 * lam2 - (3 * M + 4) / (lam1 * lam2) + 6) := by
  have hsub : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨cgPrincipalBiotJac_two_equal_sub M h1, ?_, ?_, ?_⟩
  · simp only [cgPrincipalBiot_apply_one, cgPrincipalBiot_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1, h2, hsub]; ring
  · simp only [cgPrincipalBiot_apply_zero, cgPrincipalBiot_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; ring
  · simp only [cgPrincipalBiot_apply_one, cgPrincipalBiot_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1, h2, hsum]; ring

/-- Along the non-radial curve `lam2 = nonRadialStretch2 M lam1` (`M > 2 / 3`, `lam1 > 0`),
the four `\eqref{snr}` quantities simplify cleanly:
1. `J 0 0 - J 0 1 = (lam1 - lam2) / lam1` (nonnegative iff `critRadialStretch M ≤ lam1`);
2. whenever `lam1 ≠ lam2` (equivalently `lam1 ≠ critRadialStretch M`),
   `(T 1 - T 2) / (lam1 - lam2) = 0` identically on the equilibrium curve;
3. `(T 1 + T 0) / (2 * lam1) = nonRadialLoad M lam1 / lam1 > 0`;
4. `(T 1 + T 2) / (lam1 + lam2) = 2 * nonRadialLoad M lam1 / (lam1 + lam2) > 0`. -/
theorem cgPrincipalBiot_nonRadialCurve_snr_eqs {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1) :
    let lam2 := nonRadialStretch2 M lam1
    let v : Fin 3 → ℝ := ![lam1, lam1, lam2]
    let J := cgPrincipalBiotJac M v
    let T := cgPrincipalBiot M v
    J 0 0 - J 0 1 = (lam1 - lam2) / lam1 ∧
      (lam1 ≠ lam2 → (T 1 - T 2) / (lam1 - lam2) = 0) ∧
      (T 1 + T 0) / (2 * lam1) = nonRadialLoad M lam1 / lam1 ∧
      0 < (T 1 + T 0) / (2 * lam1) ∧
      (T 1 + T 2) / (lam1 + lam2) = 2 * nonRadialLoad M lam1 / (lam1 + lam2) ∧
      0 < (T 1 + T 2) / (lam1 + lam2) := by
  dsimp only
  set lam2 := nonRadialStretch2 M lam1
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hL : 0 < nonRadialLoad M lam1 := nonRadialLoad_pos hM h1
  have hT := cgPrincipalBiot_nonRadialCurve_eq hM h1
  have hsum : lam1 + lam2 ≠ 0 := (add_pos h1 h2).ne'
  refine ⟨cgPrincipalBiotJac_nonRadialCurve_sub hM h1, fun hne ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT 1, hT 2, sub_self, zero_div]
  · rw [hT 1, hT 0]; field_simp [h1.ne']; ring
  · rw [hT 1, hT 0]
    have heq : (nonRadialLoad M lam1 + nonRadialLoad M lam1) / (2 * lam1) =
        nonRadialLoad M lam1 / lam1 := by field_simp [h1.ne']; ring
    rw [heq]; exact div_pos hL h1
  · rw [hT 1, hT 2]; ring
  · rw [hT 1, hT 2]
    have heq : (nonRadialLoad M lam1 + nonRadialLoad M lam1) / (lam1 + lam2) =
        2 * nonRadialLoad M lam1 / (lam1 + lam2) := by ring
    rw [heq]; exact div_pos (mul_pos two_pos hL) (add_pos h1 h2)

/-- **Full energetic stability characterization along the non-radial equilibrium curve**:
for `M > 2 / 3`, `lam1 > 0`, and any `Q₁, Q₂ ∈ SO(3)`, with `lam2 = nonRadialStretch2 M lam1`
and `F = Q₁ * Matrix.diagonal ![lam1, lam1, lam2] * Q₂`, the nine-dimensional second variation
`secondVar (cgEnergy M) F H` is nonnegative for every `H : Matrix (Fin 3) (Fin 3) ℝ` if and only
if `nonRadialMinStretch M ≤ lam1 ∨ lam1 = critRadialStretch M` (the green branch `α ≥ α^♭`
together with the isolated radial bifurcation point `λ₁ = λ*` where `λ₂ = λ*` satisfies
`1 < λ* ≤ λ*`). -/
theorem energeticStability_nonRadialCurve_iff {M lam1 : ℝ} (hM : 2 / 3 < M) (h1 : 0 < lam1)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let lam2 := nonRadialStretch2 M lam1
    let v : Fin 3 → ℝ := ![lam1, lam1, lam2]
    let F : Matrix (Fin 3) (Fin 3) ℝ := Q₁ * Matrix.diagonal v * Q₂
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar (cgEnergy M) F H) ↔
      nonRadialMinStretch M ≤ lam1 ∨ lam1 = critRadialStretch M := by
  dsimp only
  set lam2 := nonRadialStretch2 M lam1
  set v : Fin 3 → ℝ := ![lam1, lam1, lam2]
  have h2 : 0 < lam2 := nonRadialStretch2_pos hM h1
  have hv : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> first | exact h1 | exact h2
  have hW_iso : ∀ P₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ P₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det → cgEnergy M (P₁ * A * P₂) = cgEnergy M A :=
    fun P₁ hP₁ P₂ hP₂ A _ ↦ by
      have h := neoHookeEnergy_specialOrthogonal_invariant 1 (hCGNormalized M) hP₁ hP₂ A
      simpa only [cgEnergy_def, neoHookeEnergy_apply] using h
  have hD_pos : 0 < (Matrix.diagonal v).det := by
    rw [det_diagonal, Fin.prod_univ_three]
    exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)
  have hconj : (∀ H : Matrix (Fin 3) (Fin 3) ℝ,
      0 ≤ secondVar (cgEnergy M) (Q₁ * Matrix.diagonal v * Q₂) H) ↔
      (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar (cgEnergy M) (Matrix.diagonal v) H) := by
    constructor
    · intro h H
      have h0 := h (Q₁ * H * Q₂)
      rw [secondVar_conj_SO3 hW_iso hQ₁ hQ₂ hD_pos] at h0
      have hQ₁_L : Q₁ᵀ * Q₁ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₁.1
      have hQ₂_R : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₂.1
      have hid : Q₁ᵀ * (Q₁ * H * Q₂) * Q₂ᵀ = H := by
        calc Q₁ᵀ * (Q₁ * H * Q₂) * Q₂ᵀ
            = (Q₁ᵀ * Q₁) * H * (Q₂ * Q₂ᵀ) := by simp only [Matrix.mul_assoc]
          _ = H := by rw [hQ₁_L, hQ₂_R, Matrix.one_mul, Matrix.mul_one]
      rwa [hid] at h0
    · intro h H
      rw [secondVar_conj_SO3 hW_iso hQ₁ hQ₂ hD_pos]
      exact h _
  rw [hconj]
  by_cases hcrit : lam1 = critRadialStretch M
  · subst hcrit
    have hlam2_eq : lam2 = critRadialStretch M := nonRadialStretch2_critRadialStretch hM
    have hdiag_eq : Matrix.diagonal v =
        critRadialStretch M • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [v, hlam2_eq]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag_eq, energeticStability_cgEnergy_radial_iff hM (critRadialStretch_pos M)]
    have hone := one_lt_critRadialStretch hM
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨hone.le, le_rfl⟩⟩
  · have hne : lam1 ≠ lam2 := fun h ↦
      hcrit ((nonRadialStretch2_eq_self_iff hM h1).mp h.symm)
    have h2eq := cgEnergy_energeticStability_two_equal_iff M h1 h2 hne
    dsimp only at h2eq
    rw [h2eq]
    obtain ⟨hdiff_eq, hq12_eq, _, h10_pos, _, h12_pos⟩ :=
      cgPrincipalBiot_nonRadialCurve_snr_eqs hM h1
    rw [posSemidef_cgPrincipalBiotJac_nonRadialCurve_iff hM h1]
    constructor
    · rintro ⟨hle_or_crit, _, _, _, _⟩
      exact hle_or_crit
    · rintro (hle | rfl)
      · have hgt_star : critRadialStretch M < lam1 :=
          (critRadialStretch_lt_nonRadialMinStretch hM).trans_le hle
        have hlam2_lt : lam2 < lam1 := (nonRadialStretch2_lt_iff hM h1).mpr hgt_star
        refine ⟨Or.inl hle, ?_, ?_, h10_pos.le, h12_pos.le⟩
        · rw [hdiff_eq]; exact div_nonneg (sub_nonneg.mpr hlam2_lt.le) h1.le
        · rw [hq12_eq hne]
      · exact absurd rfl hcrit

/-- Energetic stability at a genuinely non-radial point (`lam1 ≠ critRadialStretch M`) on the
equilibrium curve holds if and only if `nonRadialMinStretch M ≤ lam1` (the green branch
including `α = α^♭`). -/
theorem energeticStability_nonRadialCurve_iff_of_ne_crit {M lam1 : ℝ} (hM : 2 / 3 < M)
    (h1 : 0 < lam1) (hcrit : lam1 ≠ critRadialStretch M) {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let lam2 := nonRadialStretch2 M lam1
    let F : Matrix (Fin 3) (Fin 3) ℝ := Q₁ * Matrix.diagonal ![lam1, lam1, lam2] * Q₂
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar (cgEnergy M) F H) ↔
      nonRadialMinStretch M ≤ lam1 := by
  dsimp only
  have hiff := energeticStability_nonRadialCurve_iff hM h1 hQ₁ hQ₂
  dsimp only at hiff
  rw [hiff]
  exact ⟨fun h ↦ h.resolve_right hcrit, fun h ↦ Or.inl h⟩

/-- Every solution on the upper (green) branch `α ≥ α^♭` is energetically stable. -/
theorem nonRadialBranchUpper_energeticStable {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M ≤ α)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let lam1 := nonRadialBranchUpper M α
    let F : Matrix (Fin 3) (Fin 3) ℝ :=
      Q₁ * Matrix.diagonal ![lam1, lam1, nonRadialStretch2 M lam1] * Q₂
    ∀ H : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ secondVar (cgEnergy M) F H := by
  dsimp only
  have hmem := nonRadialBranchUpper_mem_Ici hM hα
  have h1 : 0 < nonRadialBranchUpper M α := (nonRadialMinStretch_pos M).trans_le hmem
  exact (energeticStability_nonRadialCurve_iff hM h1 hQ₁ hQ₂).mpr (Or.inl hmem)

/-- Every solution with `α > α^♭` and `α ≠ α*` on the lower (red) branch fails energetic
stability (`∃ H, secondVar (cgEnergy M) F H < 0`). Note that at `α = α*`, `nonRadialBranchLower`
coincides with the radial bifurcation point `critRadialStretch M • 1`, which is energetically
stable (`1 < λ* ≤ λ*`). -/
theorem nonRadialBranchLower_not_energeticStable {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M < α) (hcrit : α ≠ critLoad M)
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let lam1 := nonRadialBranchLower M α
    let F : Matrix (Fin 3) (Fin 3) ℝ :=
      Q₁ * Matrix.diagonal ![lam1, lam1, nonRadialStretch2 M lam1] * Q₂
    ∃ H : Matrix (Fin 3) (Fin 3) ℝ, secondVar (cgEnergy M) F H < 0 := by
  dsimp only
  have hmem := nonRadialBranchLower_mem_Ioc hM hα.le
  have hlt : nonRadialBranchLower M α < nonRadialMinStretch M :=
    lt_of_le_of_ne hmem.2 fun heq ↦ hα.ne (by
      rw [← nonRadialLoad_nonRadialBranchLower hM hα.le, heq, nonRadialMinLoad_def])
  have hne_crit : nonRadialBranchLower M α ≠ critRadialStretch M := fun heq ↦ hcrit <| by
    rw [← nonRadialLoad_nonRadialBranchLower hM hα.le, heq, nonRadialLoad_critRadialStretch hM]
  by_contra hnot; push Not at hnot
  have hge := (energeticStability_nonRadialCurve_iff_of_ne_crit hM hmem.1 hne_crit hQ₁ hQ₂).mp hnot
  linarith

/-- **Failure of tensor-level local strong monotonicity at every non-radial solution**:
for any `M` and any `U = Qᵀ * diagonal v * Q` (`Q ∈ O(3)`) with `∀ i, 0 < v i` and two distinct
principal stretches `v i₀ ≠ v j₀`, `IsLocallyStronglyMonotoneAt (cgBiotStress M) U` fails
whenever `cgBiotStress M U = α • 1`. Indeed, conjugating `U` by tiny planar Givens rotations
`R(θ) = Qᵀ * Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ) * Q` produces positive definite
tensors `V(θ) ≠ U` arbitrarily close to `U` with `cgBiotStress M (V θ) = α • 1 = cgBiotStress M U`,
forcing `⟪cgBiotStress M (V θ) - cgBiotStress M U, V θ - U⟫_ℝ = 0`. -/
theorem not_isLocallyStronglyMonotoneAt_cgBiotStress_of_nonRadial (M α : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) {i₀ j₀ : Fin 3} (hij : i₀ ≠ j₀) (hneq : v i₀ ≠ v j₀)
    (hsol : cgBiotStress M (Qᵀ * Matrix.diagonal v * Q) = α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ¬ IsLocallyStronglyMonotoneAt (cgBiotStress M) (Qᵀ * Matrix.diagonal v * Q) := by
  intro hmono
  obtain ⟨c, hc, ε, hε, hbound⟩ := hmono
  set U := Qᵀ * Matrix.diagonal v * Q
  have hQ_R : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_L : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hU_pd : U.PosDef := by
    let uQ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := ⟨Q, Qᵀ, hQ_R, hQ_L⟩
    have hu : IsUnit Q := ⟨uQ, rfl⟩
    change (Qᵀ * Matrix.diagonal v * Q).PosDef
    rw [show Qᵀ * Matrix.diagonal v * Q = star Q * Matrix.diagonal v * Q by
      simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]]
    exact hu.posDef_star_left_conjugate_iff.mpr (Matrix.posDef_diagonal_iff.mpr hv)
  let G : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun θ ↦ Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ)
  let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun θ ↦ Qᵀ * ((G θ)ᵀ * Matrix.diagonal v * G θ) * Q
  have hV_cont : Continuous V := by
    change Continuous fun θ ↦ Qᵀ * ((G θ)ᵀ * Matrix.diagonal v * G θ) * Q
    have hpr : Continuous G := by
      refine continuous_matrix fun a b ↦ ?_
      change Continuous fun θ ↦ Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ) a b
      rw [show (fun θ ↦ Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ) a b) = fun θ ↦
          if a = i₀ then if b = i₀ then Real.cos θ else if b = j₀ then Real.sin θ else 0
          else if a = j₀ then if b = i₀ then -Real.sin θ else if b = j₀ then Real.cos θ else 0
          else if a = b then (1 : ℝ) else 0 from funext fun θ ↦ by
        simp [Matrix.givensMatrix_def]]
      split_ifs <;> fun_prop
    exact (continuous_const.mul ((hpr.matrix_transpose.mul continuous_const).mul hpr)).mul
      continuous_const
  have hV0 : V 0 = U := by
    have hp0_aux : ∀ p q : Fin 3, p ≠ q → Matrix.givensMatrix p q (1 : ℝ) (0 : ℝ) = 1 := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
      all_goals ext a b; fin_cases a <;> fin_cases b <;> simp
    have hp0 : G 0 = 1 := by
      simp only [G, Real.cos_zero, Real.sin_zero, hp0_aux i₀ j₀ hij]
    simp [V, U, hp0]
  have hev_ball : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖V θ - U‖ < ε := by
    have hc' : Tendsto (fun θ ↦ ‖V θ - U‖) (𝓝 (0 : ℝ)) (𝓝 ‖V 0 - U‖) :=
      ((hV_cont.sub continuous_const).norm).continuousAt.tendsto
    rw [hV0, sub_self, norm_zero] at hc'
    exact hc'.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_ball
  set θ := min (δ / 2) (Real.pi / 4)
  have hθ_pos : 0 < θ := lt_min (half_pos hδ) (by positivity)
  have hθ_pi2 : θ < Real.pi / 2 :=
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hθ_dist : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos
    (hθ_pi2.trans (by linarith [Real.pi_pos]))).ne'
  have hcos_ne : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_pi2⟩).ne'
  have hP_orth : G θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Elasticity.givensMatrix_mem_orthogonal hij θ
  have hPQ : G θ * Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hP_orth hQ
  have hV_eq : V θ = (G θ * Q)ᵀ * Matrix.diagonal v * (G θ * Q) := by
    dsimp only [V]
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hV_pd : (V θ).PosDef := by
    let P := G θ * Q
    have hP_R : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hPQ
    have hP_L : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hPQ
    let uP : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := ⟨P, Pᵀ, hP_R, hP_L⟩
    have hu : IsUnit P := ⟨uP, rfl⟩
    rw [hV_eq, show Pᵀ * Matrix.diagonal v * P = star P * Matrix.diagonal v * P by
      simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]]
    exact hu.posDef_star_left_conjugate_iff.mpr (Matrix.posDef_diagonal_iff.mpr hv)
  have hV_ne : V θ ≠ U := by
    intro heq
    have hconj_eq : (G θ)ᵀ * Matrix.diagonal v * G θ = Matrix.diagonal v := by
      have hmul := congrArg (fun M ↦ Q * M * Qᵀ) heq
      have hL : Q * V θ * Qᵀ = (G θ)ᵀ * Matrix.diagonal v * G θ := by
        dsimp only [V]
        calc Q * (Qᵀ * ((G θ)ᵀ * Matrix.diagonal v * G θ) * Q) * Qᵀ
            = (Q * Qᵀ) * ((G θ)ᵀ * Matrix.diagonal v * G θ) * (Q * Qᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = (G θ)ᵀ * Matrix.diagonal v * G θ := by
              rw [hQ_R, Matrix.one_mul, Matrix.mul_one]
      have hR : Q * U * Qᵀ = Matrix.diagonal v := by
        dsimp only [U]
        calc Q * (Qᵀ * Matrix.diagonal v * Q) * Qᵀ
            = (Q * Qᵀ) * Matrix.diagonal v * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal v := by rw [hQ_R, Matrix.one_mul, Matrix.mul_one]
      exact hL.symm.trans (hmul.trans hR)
    change (Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ))ᵀ * Matrix.diagonal v *
        Matrix.givensMatrix i₀ j₀ (Real.cos θ) (Real.sin θ) = Matrix.diagonal v at hconj_eq
    rw [Elasticity.givensMatrix_conj_diagonal_eq hij v θ] at hconj_eq
    have h0 := congrFun (congrFun hconj_eq i₀) j₀
    have h0' : (v i₀ - v j₀) * Real.cos θ * Real.sin θ = 0 := by
      simpa [hij, hij.symm] using h0
    rcases mul_eq_zero.mp h0' with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hneq (sub_eq_zero.mp h1)
      · exact hcos_ne h2
    · exact hsin_ne h3
  have hV_sol : cgBiotStress M (V θ) = cgBiotStress M U := by
    have hdiag_sol : ∀ i : Fin 3, cgPrincipalBiot M v i = α :=
      (cgBiotStress_conj_diagonal_eq_smul_one_iff M hQ hv α).mp hsol
    rw [hV_eq, (cgBiotStress_conj_diagonal_eq_smul_one_iff M hPQ hv α).mpr hdiag_sol, hsol]
  have hstrict := hbound (V θ) hV_pd hV_ne (hδ_ball hθ_dist)
  rw [hV_sol, sub_self, inner_zero_left] at hstrict
  have hnorm_nn : 0 ≤ c * ‖V θ - U‖ ^ 2 := by positivity
  linarith

end NonRadialEnergeticStability

/-! ### Section 2: Unequal Principal Stretches (Section 6.3) and Full Classification -/
section UnequalStretchesAndClassification

/-- Exact algebraic difference `T_i(v) - T_2(v)` (for `i = 0, 1`) and expression for `T_2(v)`
matching lines 2196–2198 of `arXiv:2408.03821v1`. -/
theorem cgPrincipalBiot_sub_eq (M : ℝ) {v : Fin 3 → ℝ} (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0)
    (hv2 : v 2 ≠ 0) :
    cgPrincipalBiot M v 0 - cgPrincipalBiot M v 2 =
        -((v 0 - v 2) *
            ((3 * M - 2) * v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 - 3 * M - 6 * v 0 * v 2 - 4)) /
          (6 * v 0 * v 2) ∧
      cgPrincipalBiot M v 1 - cgPrincipalBiot M v 2 =
        -((v 1 - v 2) *
            ((3 * M - 2) * v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 - 3 * M - 6 * v 1 * v 2 - 4)) /
          (6 * v 1 * v 2) ∧
      cgPrincipalBiot M v 2 =
        (1 / 6 : ℝ) * (3 * M - 2) * v 0 ^ 2 * v 1 ^ 2 * v 2 - (3 * M + 4) / (6 * v 2) + v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cgPrincipalBiot_apply_zero, cgPrincipalBiot_apply_two]
    field_simp [hv0, hv2]; ring
  · simp only [cgPrincipalBiot_apply_one, cgPrincipalBiot_apply_two]
    field_simp [hv1, hv2]; ring
  · simp only [cgPrincipalBiot_apply_two]
    field_simp [hv2]; ring

/-- If `v : Fin 3 → ℝ` has positive components and `∀ i, cgPrincipalBiot M v i = α`, then at
least two principal stretches must be equal (`v 0 = v 2 ∨ v 1 = v 2 ∨ v 0 = v 1`). -/
theorem cgPrincipalBiot_two_eq_two_of_eq {M : ℝ} {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (α : ℝ)
    (hsol : ∀ i : Fin 3, cgPrincipalBiot M v i = α) :
    v 0 = v 2 ∨ v 1 = v 2 ∨ v 0 = v 1 := by
  obtain ⟨h02, h12, _⟩ := cgPrincipalBiot_sub_eq M (hv 0).ne' (hv 1).ne' (hv 2).ne'
  have hs02 : cgPrincipalBiot M v 0 - cgPrincipalBiot M v 2 = 0 :=
    sub_eq_zero.mpr ((hsol 0).trans (hsol 2).symm)
  have hs12 : cgPrincipalBiot M v 1 - cgPrincipalBiot M v 2 = 0 :=
    sub_eq_zero.mpr ((hsol 1).trans (hsol 2).symm)
  rw [h02, div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) (hv 0).ne')
    (hv 2).ne'), neg_eq_zero, mul_eq_zero] at hs02
  rw [h12, div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) (hv 1).ne')
    (hv 2).ne'), neg_eq_zero, mul_eq_zero] at hs12
  rcases hs02 with h02' | hq1
  · exact Or.inl (sub_eq_zero.mp h02')
  · rcases hs12 with h12' | hq2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h12'))
    · have hlin : 6 * (v 0 - v 1) * v 2 = 0 := by linear_combination hq2 - hq1
      have h01' : v 0 - v 1 = 0 := by
        rcases mul_eq_zero.mp hlin with h6 | hv2z
        · exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
        · exact absurd hv2z (hv 2).ne'
      exact Or.inr (Or.inr (sub_eq_zero.mp h01'))

/-- **Section 6.3 impossibility of three pairwise distinct principal stretches**: for every `M`,
`α`, there is no triple `v` of pairwise distinct positive stretches solving
`∀ i, cgPrincipalBiot M v i = α`. -/
theorem not_pairwise_ne_cgPrincipalBiot_eq (M α : ℝ) :
    ¬ ∃ v : Fin 3 → ℝ, (∀ i, 0 < v i) ∧ Pairwise (fun i j ↦ v i ≠ v j) ∧
      ∀ i : Fin 3, cgPrincipalBiot M v i = α := by
  rintro ⟨v, hv, hdist, hsol⟩
  rcases cgPrincipalBiot_two_eq_two_of_eq hv α hsol with h02 | h12 | h01
  · exact hdist (by decide : (0 : Fin 3) ≠ 2) h02
  · exact hdist (by decide : (1 : Fin 3) ≠ 2) h12
  · exact hdist (by decide : (0 : Fin 3) ≠ 1) h01

/-- Matrix-level corollary of Section 6.3: no `U.PosDef` solving `cgBiotStress M U = α • 1` has
three pairwise distinct eigenvalues. -/
theorem no_three_distinct_cgBiotStress_sol (M α : ℝ) :
    ¬ ∃ U : Matrix (Fin 3) (Fin 3) ℝ, ∃ hU : U.PosDef,
      Pairwise (fun i j ↦ hU.isHermitian.eigenvalues i ≠ hU.isHermitian.eigenvalues j) ∧
      cgBiotStress M U = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rintro ⟨U, hU, hdist, hsol⟩
  exact not_pairwise_ne_cgPrincipalBiot_eq M α ⟨hU.isHermitian.eigenvalues,
    fun i ↦ hU.eigenvalues_pos i, hdist, (cgBiotStress_eq_smul_one_iff M hU α).mp hsol⟩

private lemma cgPrincipalBiot_perm_sol {M α : ℝ} {v : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3))
    (hsol : ∀ i : Fin 3, cgPrincipalBiot M v i = α) :
    ∀ i : Fin 3, cgPrincipalBiot M (v ∘ σ) i = α := fun i ↦ by
  rw [cgPrincipalBiot_permSymm]; exact hsol (σ i)

/-- **Complete `Sym++(3)` classification of homogeneous equilibria in Rivlin's cube problem**:
for `M > 2 / 3`, `α ∈ ℝ`, and any `U : Matrix (Fin 3) (Fin 3) ℝ` with `U.PosDef`,
`cgBiotStress M U = α • 1` if and only if there exist `Q ∈ O(3)` and a permutation
`σ : Equiv.Perm (Fin 3)` such that `U = Qᵀ * diagonal (v ∘ σ) * Q` where either:
1. `v = ![radialStretchSol M α, radialStretchSol M α, radialStretchSol M α]` (so `U = β⁺ • 1`,
   which exists uniquely for all `α ∈ ℝ`), or
2. `nonRadialMinLoad M ≤ α` and `v` is one of the two non-radial equilibrium triples
   `![nonRadialBranchLower M α, nonRadialBranchLower M α,
       nonRadialStretch2 M (nonRadialBranchLower M α)]`
   or
   `![nonRadialBranchUpper M α, nonRadialBranchUpper M α,
       nonRadialStretch2 M (nonRadialBranchUpper M α)]`. -/
theorem cgBiotStress_eq_smul_one_classification {M : ℝ} (hM : 2 / 3 < M) (α : ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    cgBiotStress M U = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      U = radialStretchSol M α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨
        (nonRadialMinLoad M ≤ α ∧
          ∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ σ : Equiv.Perm (Fin 3),
            let lL := nonRadialBranchLower M α
            let lU := nonRadialBranchUpper M α
            U = Qᵀ * Matrix.diagonal (![lL, lL, nonRadialStretch2 M lL] ∘ σ) * Q ∨
              U = Qᵀ * Matrix.diagonal (![lU, lU, nonRadialStretch2 M lU] ∘ σ) * Q) := by
  constructor
  · intro hsol
    set hUH := hU.isHermitian
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
    have hQ_R : Q * Qᵀ = 1 := by
      dsimp [Q]; rw [transpose_transpose]
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hUH.eigenvectorUnitary.prop
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff _ _).mpr hQ_R
    have hU_spec : U = Qᵀ * Matrix.diagonal hUH.eigenvalues * Q := by
      simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hUH.spectral_theorem
    let μ := hUH.eigenvalues
    have hμ : ∀ i : Fin 3, 0 < μ i := fun i ↦ hU.eigenvalues_pos i
    have hμ_sol : ∀ i : Fin 3, cgPrincipalBiot M μ i = α :=
      (cgBiotStress_eq_smul_one_iff M hU α).mp hsol
    have h_two_eq : ∀ (σ : Equiv.Perm (Fin 3)),
        μ (σ 0) = μ (σ 1) →
          U = radialStretchSol M α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨
            (nonRadialMinLoad M ≤ α ∧
              ∃ P ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ τ : Equiv.Perm (Fin 3),
                let lL := nonRadialBranchLower M α
                let lU := nonRadialBranchUpper M α
                U = Pᵀ * Matrix.diagonal (![lL, lL, nonRadialStretch2 M lL] ∘ τ) * P ∨
                  U = Pᵀ * Matrix.diagonal (![lU, lU, nonRadialStretch2 M lU] ∘ τ) * P) := by
      intro σ heq01
      set x := μ (σ 0); set y := μ (σ 2)
      have hx : 0 < x := hμ (σ 0); have hy : 0 < y := hμ (σ 2)
      have hvec_eq : μ ∘ σ = ![x, x, y] := by
        ext i; fin_cases i <;> simp [x, y, heq01]
      have hperm_sol : ∀ i : Fin 3, cgPrincipalBiot M ![x, x, y] i = α := by
        rw [← hvec_eq]; exact cgPrincipalBiot_perm_sol σ hμ_sol
      rcases (cgPrincipalBiot_two_equal_eq_iff hM hx hy α).mp hperm_sol with
        ⟨hy_eq, hfx⟩ | ⟨hy_eq, hnl⟩
      · have hx_eq : x = radialStretchSol M α :=
          ((radialStretchSol_eq_iff hM hx α).mpr hfx).symm
        have hdiag : Matrix.diagonal μ =
            radialStretchSol M α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j; by_cases hij : i = j
          · subst hij
            have hμi : μ i = x := by
              rcases σ.surjective i with ⟨k, rfl⟩
              fin_cases k <;> simp [x, y, heq01, hy_eq]
            simp [hμi, hx_eq]
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        have hQ_L : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
        left
        rw [hU_spec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]
      · have hmin : nonRadialMinLoad M ≤ α := hnl ▸ nonRadialMinLoad_le hM hx
        right; refine ⟨hmin, Q, hQ, σ.symm, ?_⟩
        have hcomp : μ = ![x, x, nonRadialStretch2 M x] ∘ σ.symm := by
          ext i; rw [Function.comp_apply, ← hy_eq, ← hvec_eq, Function.comp_apply,
            σ.apply_symm_apply]
        rcases le_total x (nonRadialMinStretch M) with hle | hge
        · have hxL : x = nonRadialBranchLower M α :=
            ((nonRadialBranchLower_eq_iff hM hmin ⟨hx, hle⟩).mpr hnl).symm
          left; rw [hU_spec, ← hxL, ← hcomp]
        · have hxU : x = nonRadialBranchUpper M α :=
            ((nonRadialBranchUpper_eq_iff hM hmin hge).mpr hnl).symm
          right; rw [hU_spec, ← hxU, ← hcomp]
    rcases cgPrincipalBiot_two_eq_two_of_eq hμ α hμ_sol with h02 | h12 | h01
    · exact h_two_eq (Equiv.swap (1 : Fin 3) 2) (by simpa [Equiv.swap_apply_def] using h02)
    · exact h_two_eq (Equiv.swap (0 : Fin 3) 2) (by simpa [Equiv.swap_apply_def] using h12.symm)
    · exact h_two_eq (Equiv.refl (Fin 3)) h01
  · rintro (rfl | ⟨hmin, Q, hQ, σ, (hL | hUeq)⟩)
    · exact cgBiotStress_radialStretchSol hM α
    · have h1 := (nonRadialBranchLower_mem_Ioc hM hmin).1
      have hv_pos : ∀ i : Fin 3,
          0 < (![nonRadialBranchLower M α, nonRadialBranchLower M α,
            nonRadialStretch2 M (nonRadialBranchLower M α)] ∘ σ) i := fun i ↦ by
        simp only [Function.comp_apply]
        generalize σ i = k
        fin_cases k <;> first | exact h1 | exact nonRadialStretch2_pos hM h1
      rw [hL, cgBiotStress_conj_diagonal_eq_smul_one_iff M hQ hv_pos α]
      refine cgPrincipalBiot_perm_sol σ fun i ↦ ?_
      rw [cgPrincipalBiot_nonRadialCurve_eq hM h1, nonRadialLoad_nonRadialBranchLower hM hmin]
    · have h1 : 0 < nonRadialBranchUpper M α :=
        (nonRadialMinStretch_pos M).trans_le (nonRadialBranchUpper_mem_Ici hM hmin)
      have hv_pos : ∀ i : Fin 3,
          0 < (![nonRadialBranchUpper M α, nonRadialBranchUpper M α,
            nonRadialStretch2 M (nonRadialBranchUpper M α)] ∘ σ) i := fun i ↦ by
        simp only [Function.comp_apply]
        generalize σ i = k
        fin_cases k <;> first | exact h1 | exact nonRadialStretch2_pos hM h1
      rw [hUeq, cgBiotStress_conj_diagonal_eq_smul_one_iff M hQ hv_pos α]
      refine cgPrincipalBiot_perm_sol σ fun i ↦ ?_
      rw [cgPrincipalBiot_nonRadialCurve_eq hM h1, nonRadialLoad_nonRadialBranchUpper hM hmin]

end UnequalStretchesAndClassification

end Papers.arxiv_2408_03821
