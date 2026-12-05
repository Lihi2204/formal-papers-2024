module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Virasoro.HalfDerivations
public import Papers.arxiv_2408_14160.DeformativeFamilies
public import Papers.arxiv_2408_14160.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous $\frac{1}{2}$-Derivations of Type-1 Algebras $\widetilde{L_{\lambda,\mu}}^1$

Formalizes `sv1Regime`, the `λ = 1` basis families `sv1Phi` (degree `2 * j`) and `sv1Psi`
(degree `2 * j + 1`), Erratum 3 refutations of `\ref{even1}`, and the repaired homogeneous
classifications (`main.tex:849, 892–1033`).

## Formalization Notes
* **Erratum 3 (`main.tex:903-911`, `\ref{even1}`)**: Part (1) omits `Id` in degree `0`
  (`μ ∈ 1/2 + ℤ`, `sv1_even1_part1_refutation`); Part (2) puts `Id` in `Δ_{2j}` for all `j`
  instead of `j = 0` (`sv1_even1_part2_refutation_ne_one`, `sv1_even1_part2_refutation_one`).
-/

public section

namespace Papers.arxiv_2408_14160

section SharedHelpers

private lemma exists_pair_add_succ_eq (k : ℤ) : ∃ m n : ℤ, m + n + 1 = k ∧ m ≠ n :=
  ⟨if k = 1 then 1 else 0, if k = 1 then -1 else k - 1, by split_ifs <;> omega,
    by split_ifs <;> omega⟩

private lemma mapDomain_add_apply {K : Type*} [AddCommMonoid K] (f : ℤ →₀ K) (k m : ℤ) :
    f.mapDomain (· + k) m = f (m - k) := by
  simpa using Finsupp.mapDomain_apply' Set.univ (f := (· + k)) f (by simp)
    (fun _ _ _ _ ↦ add_right_cancel) (Set.mem_univ (m - k))

private lemma two_mul_inv_two (K : Type*) [Field K] [CharZero K] : (2 : K) * (2 : K)⁻¹ = 1 :=
  mul_inv_cancel₀ two_ne_zero

section FieldHelpers

variable {K : Type*} [Field K] [CharZero K]

private noncomputable abbrev sv1L (lam mu : K) := dfL (cocycleSV1 K lam mu)
private noncomputable abbrev sv1M (lam mu : K) := dfM (cocycleSV1 K lam mu)
private noncomputable abbrev sv1Y (lam mu : K) := dfY (cocycleSV1 K lam mu)

private lemma two_smul_half {L : Type*} [LieRing L] [LieAlgebra K L] {φ : L →ₗ[K] L}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) (x y : L) :
    (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma dfCentral_eq_smul_sv1CL (lam mu z : K) :
    dfCentral (cocycleSV1 K lam mu) z = z • sv1CL K lam mu := by
  rw [sv1CL_def, ← dfCentral_smul, smul_eq_mul, mul_one]

private lemma sv1_L_mem (lam mu : K) (n : ℤ) : sv1L lam mu n ∈ sv1Grading K lam mu (2 * n) :=
  dfL_mem_extGrading _ _ _ _ n
private lemma sv1_M_mem (lam mu : K) (n : ℤ) : sv1M lam mu n ∈ sv1Grading K lam mu (2 * n) :=
  dfM_mem_extGrading _ _ _ _ n
private lemma sv1_Y_mem (lam mu : K) (n : ℤ) :
    sv1Y lam mu n ∈ sv1Grading K lam mu (2 * n + 1) := dfY_mem_extGrading _ _ _ _ n
private lemma sv1_CL_mem (lam mu : K) : sv1CL K lam mu ∈ sv1Grading K lam mu 0 := by
  simp [sv1CL_def]
private lemma sv1_deg_mem {lam mu : K} {g d k : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹) d ψ)
    {x : DeformativeSV1 K lam mu} (hx : x ∈ sv1Grading K lam mu g) (hk : k = d + g) :
    ψ x ∈ sv1Grading K lam mu k := hk ▸ hψ.map_mem hx

private lemma sv1_lie_LL (lam mu : K) (m n : ℤ) : ⁅sv1L lam mu m, sv1L lam mu n⁆ =
    ((n : K) - m) • sv1L lam mu (m + n) + (cocycleSV1 K lam mu).LL m n • sv1CL K lam mu := by
  rw [df_lie_L_L, dfCentral_eq_smul_sv1CL]; push_cast; rfl
private lemma sv1_lie_LM (lam mu : K) (m n : ℤ) :
    ⁅sv1L lam mu m, sv1M lam mu n⁆ = ((n : K) - lam * m + 2 * mu) • sv1M lam mu (m + n) := by
  simp
private lemma sv1_lie_ML (lam mu : K) (m n : ℤ) : ⁅sv1M lam mu m, sv1L lam mu n⁆ =
    -(((m : K) - lam * n + 2 * mu) • sv1M lam mu (n + m)) := by simp
private lemma sv1_lie_LY (lam mu : K) (m n : ℤ) : ⁅sv1L lam mu m, sv1Y lam mu n⁆ =
    ((n : K) + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * m + mu) • sv1Y lam mu (m + n) := by simp
private lemma sv1_lie_YL (lam mu : K) (m n : ℤ) : ⁅sv1Y lam mu m, sv1L lam mu n⁆ =
    -(((m : K) + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * n + mu) • sv1Y lam mu (n + m)) := by simp
private lemma sv1_lie_MY (lam mu : K) (m n : ℤ) : ⁅sv1M lam mu m, sv1Y lam mu n⁆ = 0 := by simp
private lemma sv1_lie_YY (lam mu : K) (m n : ℤ) :
    ⁅sv1Y lam mu m, sv1Y lam mu n⁆ = ((n : K) - m) • sv1M lam mu (m + n + 1) := by simp

private noncomputable def affineRoot (a b : K) : Finset ℤ := by
  classical exact if h : ∃ n : ℤ, a * (n : K) + b = 0 then {Classical.choose h} else ∅

private lemma affine_ne_zero_of_not_mem {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {n : ℤ}
    (hn : n ∉ affineRoot a b) : a * (n : K) + b ≠ 0 := by
  classical rcases eq_or_ne a 0 with rfl | ha
  · simpa using hab.resolve_left (not_not.mpr rfl)
  · intro heq; have h : ∃ m : ℤ, a * (m : K) + b = 0 := ⟨n, heq⟩
    simp only [affineRoot, h, ↓reduceDIte, Finset.mem_singleton] at hn
    exact hn <| Int.cast_injective <| mul_left_cancel₀ ha <|
      add_right_cancel (heq.trans (Classical.choose_spec h).symm)

private lemma exists_avoid_affine (S : Finset ℤ) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ n : ℤ, n ∉ S ∧ a * (n : K) + b ≠ 0 := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S ∪ affineRoot a b)
  simp only [Finset.mem_union, not_or] at hn; exact ⟨n, hn.1, affine_ne_zero_of_not_mem hab hn.2⟩

private lemma sv1_grade_even_eq {lam mu : K} {k : ℤ} {x : DeformativeSV1 K lam mu}
    (hx : x ∈ sv1Grading K lam mu (2 * k)) :
    x = x.modeL k • sv1L lam mu k + x.modeM k • sv1M lam mu k + x.central • sv1CL K lam mu := by
  obtain ⟨hLM, hY, _⟩ := (mem_extGrading_iff _ _ _ _).mp hx
  refine DeformativeExt.ext ?_ ?_ (by ext m; simp [hY m (by omega)]) (by simp [sv1CL_def]) <;>
    exact Finsupp.ext fun m ↦
      if h : m = k then by subst h; simp else by simp [h, hLM m (by omega)]

private lemma sv1_grade_odd_eq {lam mu : K} {k : ℤ} {x : DeformativeSV1 K lam mu}
    (hx : x ∈ sv1Grading K lam mu (2 * k + 1)) : x = x.modeY k • sv1Y lam mu k := by
  obtain ⟨hLM, hY, hZ⟩ := (mem_extGrading_iff _ _ _ _).mp hx
  rw [scalarGrading_of_ne K (by omega), Submodule.mem_bot] at hZ
  refine DeformativeExt.ext (by ext m; simp [(hLM m (by omega)).1])
    (by ext m; simp [(hLM m (by omega)).2]) (Finsupp.ext fun m ↦
      if h : m = k then by subst h; simp else by simp [h, hY m (by omega)]) (by simp [hZ])

private lemma sv1_grade_even_central_eq_zero {lam mu : K} {k : ℤ} (hk : k ≠ 0)
    {x : DeformativeSV1 K lam mu} (hx : x ∈ sv1Grading K lam mu (2 * k)) : x.central = 0 := by
  have hZ := ((mem_extGrading_iff _ _ _ _).mp hx).2.2
  rwa [scalarGrading_of_ne K (by omega), Submodule.mem_bot] at hZ

private lemma bilin_eq_zero_of_skew {Z M : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup M]
    [Module K M] {lam mu : K} {κ : DeformativeCocycle K lam mu Z}
    (B : DeformativeExt κ →ₗ[K] DeformativeExt κ →ₗ[K] M) (hskew : ∀ x y, B y x = -B x y)
    (hC : ∀ x z, B x (dfCentral κ z) = 0) (hLL : ∀ m n, B (dfL κ m) (dfL κ n) = 0)
    (hLM : ∀ m n, B (dfL κ m) (dfM κ n) = 0) (hLY : ∀ m n, B (dfL κ m) (dfY κ n) = 0)
    (hMM : ∀ m n, B (dfM κ m) (dfM κ n) = 0) (hMY : ∀ m n, B (dfM κ m) (dfY κ n) = 0)
    (hYY : ∀ m n, B (dfY κ m) (dfY κ n) = 0) : B = 0 := by
  refine linearMap_ext ?_ ?_ ?_ ?_ <;> intro m <;> refine linearMap_ext ?_ ?_ ?_ ?_ <;>
    intro n <;> simp only [LinearMap.zero_apply]
  all_goals first
    | exact hLL m n | exact hLM m n | exact hLY m n | exact hMM m n
    | exact hMY m n | exact hYY m n | exact hC _ n | rw [hskew, hC, neg_zero]
    | rw [hskew, hLM, neg_zero] | rw [hskew, hLY, neg_zero] | rw [hskew, hMY, neg_zero]

private lemma isDeltaDerivation_inv_two_of_gen {Z : Type*} [AddCommGroup Z] [Module K Z]
    {lam mu : K} {κ : DeformativeCocycle K lam mu Z} {φ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hC : ∀ z : Z, φ (dfCentral κ z) = 0)
    (hLL : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfL κ n⁆ =
      ⁅φ (dfL κ m), dfL κ n⁆ + ⁅dfL κ m, φ (dfL κ n)⁆)
    (hLM : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfM κ n⁆ =
      ⁅φ (dfL κ m), dfM κ n⁆ + ⁅dfL κ m, φ (dfM κ n)⁆)
    (hLY : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfY κ n⁆ =
      ⁅φ (dfL κ m), dfY κ n⁆ + ⁅dfL κ m, φ (dfY κ n)⁆)
    (hMM : ∀ m n, (2 : K) • φ ⁅dfM κ m, dfM κ n⁆ =
      ⁅φ (dfM κ m), dfM κ n⁆ + ⁅dfM κ m, φ (dfM κ n)⁆)
    (hMY : ∀ m n, (2 : K) • φ ⁅dfM κ m, dfY κ n⁆ =
      ⁅φ (dfM κ m), dfY κ n⁆ + ⁅dfM κ m, φ (dfY κ n)⁆)
    (hYY : ∀ m n, (2 : K) • φ ⁅dfY κ m, dfY κ n⁆ =
      ⁅φ (dfY κ m), dfY κ n⁆ + ⁅dfY κ m, φ (dfY κ n)⁆) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ := by
  rw [isDeltaDerivation_inv_two_iff two_ne_zero]
  have hB := bilin_eq_zero_of_skew (LinearMap.mk₂ K
      (fun x y ↦ (2 : K) • φ ⁅x, y⁆ - (⁅φ x, y⁆ + ⁅x, φ y⁆))
      (fun _ _ _ ↦ by simp only [add_lie, map_add, smul_add]; abel)
      (fun _ _ _ ↦ by simp only [smul_lie, map_smul, smul_add, smul_sub, smul_comm (2 : K)])
      (fun _ _ _ ↦ by simp only [lie_add, map_add, smul_add]; abel)
      (fun _ _ _ ↦ by simp only [lie_smul, map_smul, smul_add, smul_sub, smul_comm (2 : K)]))
    (fun x y ↦ by simp only [LinearMap.mk₂_apply]; rw [← lie_skew x y, ← lie_skew x (φ y),
      ← lie_skew (φ x) y]; simp only [map_neg, smul_neg]; abel) (fun _ _ ↦ by simp [hC])
    (fun m n ↦ sub_eq_zero.mpr (hLL m n)) (fun m n ↦ sub_eq_zero.mpr (hLM m n))
    (fun m n ↦ sub_eq_zero.mpr (hLY m n)) (fun m n ↦ sub_eq_zero.mpr (hMM m n))
    (fun m n ↦ sub_eq_zero.mpr (hMY m n)) (fun m n ↦ sub_eq_zero.mpr (hYY m n))
  exact fun x y ↦ sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)

private lemma alpha_shift_eq_zero {lam s : K} (hlam : lam ≠ 1) (α : ℤ → K)
    (hLL : ∀ m n : ℤ, (m + n ≠ 0 ∨ (m = 1 ∧ n = -1) ∨ m = 0) → 2 * ((n : K) - m) * α (m + n) =
      ((n : K) + s - lam * m) * α n - ((m : K) + s - lam * n) * α m) : ∀ n : ℤ, α n = 0 := by
  have hrel0 (n : ℤ) : ((n : K) - s) * α n = (lam * n - s) * α 0 := by
    have h := hLL 0 n (Or.inr (Or.inr rfl))
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h; linear_combination h
  have h0_eq (n : ℤ) (hn : 2 ≤ n) : (-lam * (1 + n : K) + (lam + 2) * s) * α 0 = 0 := by
    have hmn := hLL 1 n (Or.inl (by omega))
    have h01 := hrel0 1; have h0n := hrel0 n; have h01n := hrel0 (1 + n); push_cast at h01 h01n hmn
    have hp : -(1 - lam) * n * (n - 1) * ((-lam * (1 + n : K) + (lam + 2) * s) * α 0) = 0 := by
      linear_combination ((1 : K) - s) * ((n : K) - s) * (1 + n - s) * hmn +
        ((n : K) + s - lam) * ((1 : K) - s) * (1 + n - s) * h0n -
        (1 + s - lam * n) * ((n : K) - s) * (1 + n - s) * h01 -
        2 * ((n : K) - 1) * ((1 : K) - s) * ((n : K) - s) * h01n
    exact (mul_eq_zero.mp hp).resolve_left <| mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (sub_ne_zero.mpr hlam.symm)) (by exact_mod_cast (by omega : n ≠ 0)))
      (by exact_mod_cast (by omega : n - 1 ≠ 0))
  have ha0 : α 0 = 0 := by
    rcases eq_or_ne lam 0 with rfl | h0
    · by_cases hs : s = 0
      · have h1 := hLL 1 (-1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rw [add_neg_cancel, show α 1 = 0 by simpa [hs] using hrel0 1,
          show α (-1) = 0 by simpa [hs] using hrel0 (-1), hs] at h1
        exact (mul_eq_zero.mp (by push_cast at h1; linear_combination h1 :
          (-4 : K) * α 0 = 0)).resolve_left (by norm_num)
      · have h2 := h0_eq 2 (by omega); push_cast at h2
        exact (mul_eq_zero.mp (by linear_combination h2 : (2 * s) * α 0 = 0)).resolve_left
          (mul_ne_zero two_ne_zero hs)
    · have h2 := h0_eq 2 (by omega); have h3 := h0_eq 3 (by omega); push_cast at h2 h3
      exact (mul_eq_zero.mp (by linear_combination h2 - h3 : lam * α 0 = 0)).resolve_left h0
  have hne (n : ℤ) (hns : (n : K) - s ≠ 0) : α n = 0 :=
    (mul_eq_zero.mp (by simpa [ha0] using hrel0 n)).resolve_left hns
  intro n; by_cases hns : (n : K) - s = 0
  · have hns_eq : (n : K) = s := sub_eq_zero.mp hns
    by_cases hls : lam = 0 ∧ s = 0
    · have hn0 : n = 0 := Int.cast_injective (hns_eq.trans (hls.2.trans Int.cast_zero.symm))
      exact hn0 ▸ ha0
    · have hab : -lam ≠ 0 ∨ 2 * s ≠ 0 := by
        by_cases ha : lam = 0
        · exact Or.inr (mul_ne_zero two_ne_zero fun hs ↦ hls ⟨ha, hs⟩)
        · exact Or.inl (neg_ne_zero.mpr ha)
      obtain ⟨m, hm, hc⟩ := exists_avoid_affine ({0, -n, n} : Finset ℤ) hab (a := -lam) (b := 2 * s)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hE := hLL m n (Or.inl (by omega))
      rw [hne m (by rw [← hns_eq]; exact_mod_cast (by omega : m - n ≠ 0)),
        hne (m + n) (by rw [← hns_eq]; push_cast; exact_mod_cast (by omega : m + n - n ≠ 0)),
        mul_zero, mul_zero, sub_zero] at hE
      exact (mul_eq_zero.mp hE.symm).resolve_left fun heq ↦ hc (by linear_combination heq - hns_eq)
  · exact hne n hns

private lemma alpha_shift_eq_const (s : K) (α : ℤ → K)
    (hLL : ∀ m n : ℤ, (m + n ≠ 0 ∨ (m = 1 ∧ n = -1) ∨ m = 0) → 2 * ((n : K) - m) * α (m + n) =
      ((n : K) + s - 1 * m) * α n - ((m : K) + s - 1 * n) * α m) : ∀ n : ℤ, α n = α 0 := by
  have hne (n : ℤ) (hns : (n : K) - s ≠ 0) : α n = α 0 := by
    have h := hLL 0 n (Or.inr (Or.inr rfl))
    simp only [Int.cast_zero, one_mul, mul_zero, sub_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h :
      ((n : K) - s) * (α n - α 0) = 0)).resolve_left hns)
  intro n; by_cases hns : (n : K) - s = 0
  · have hns_eq : (n : K) = s := sub_eq_zero.mp hns
    let m : ℤ := 2 * max n (-n) + 1; have hE := hLL m n (Or.inl (by omega))
    rw [hne m (by rw [← hns_eq]; exact_mod_cast (by omega : m - n ≠ 0)),
      hne (m + n) (by rw [← hns_eq]; push_cast; exact_mod_cast (by omega : m + n - n ≠ 0)),
      ← hns_eq] at hE
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hE :
      (2 * (n : K) - m) * (α n - α 0) = 0)).resolve_left
      (by exact_mod_cast (by omega : 2 * n - m ≠ 0)))
  · exact hne n hns

end FieldHelpers

end SharedHelpers

/-! ### 1. Parameter Regimes for Type-1 Extensions (`main.tex:849`) -/

section Regimes

/-- Parameter regime defining `\widetilde{L_{λ,μ}}^1` (`main.tex:849`). -/
def sv1Regime (K : Type*) [Field K] (lam mu : K) : Prop :=
  (¬ ∃ n : ℤ, (2 : K) * mu = n) ∨
    ((∃ t : ℤ, mu = (t : K) - (2 : K)⁻¹) ∧ lam ≠ -3 ∧ lam ≠ -1 ∧ lam ≠ 1) ∨
    ((∃ t : ℤ, mu = (t : K)) ∧ lam ≠ -1)

/-- Definitional unfolding of `sv1Regime`. -/
theorem sv1Regime_def (K : Type*) [Field K] (lam mu : K) :
    sv1Regime K lam mu = ((¬ ∃ n : ℤ, (2 : K) * mu = n) ∨
      ((∃ t : ℤ, mu = (t : K) - (2 : K)⁻¹) ∧ lam ≠ -3 ∧ lam ≠ -1 ∧ lam ≠ 1) ∨
      ((∃ t : ℤ, mu = (t : K)) ∧ lam ≠ -1)) := by rfl

/-- Under `sv1Regime K lam mu`, `(λ = -3, μ ∈ 1/2 + ℤ)` cannot occur. -/
theorem sv1_not_minus_three_half_int_of_regime {K : Type*} [Field K] [CharZero K]
    {lam mu : K} (h : sv1Regime K lam mu) : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹ := by
  intro hlam t hmu; rcases h with hno | ⟨_, hne3, _⟩ | ⟨⟨t₁, ht₁⟩, _⟩
  · exact hno ⟨2 * t - 1, by rw [hmu, mul_sub, two_mul_inv_two K]; push_cast; ring⟩
  · exact hne3 hlam
  · have h2 : ((2 * (t - t₁) : ℤ) : K) = (1 : ℤ) := by
      push_cast; linear_combination 2 * (hmu.symm.trans ht₁) + two_mul_inv_two K
    have hz : 2 * (t - t₁) = 1 := Int.cast_injective h2; omega

end Regimes

/-! ### 2. Homogeneous Basis Maps `sv1Phi` and `sv1Psi` (`λ = 1`) -/

section HomogeneousMaps

variable (K : Type*) [Field K] [CharZero K] (mu : K) (j : ℤ)

/-- Even-degree `2⁻¹`-derivation `L_n ↦ M_{n+j}` of degree `2 * j` on `DeformativeSV1 K 1 mu`. -/
noncomputable def sv1Phi : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu where
  toFun x := ⟨0, x.modeL.mapDomain (· + j), 0, 0⟩
  map_add' _ _ := by ext <;> simp [Finsupp.mapDomain_add]
  map_smul' _ _ := by ext <;> simp [Finsupp.mapDomain_smul]

/-- Evaluation formula for `sv1Phi`. -/
@[simp] theorem sv1Phi_apply (x : DeformativeSV1 K 1 mu) :
    sv1Phi K mu j x = ⟨0, x.modeL.mapDomain (· + j), 0, 0⟩ := by rfl
/-- Action of `sv1Phi` on `dfL`. -/
theorem sv1Phi_dfL (n : ℤ) : sv1Phi K mu j (dfL (cocycleSV1 K 1 mu) n) =
    dfM (cocycleSV1 K 1 mu) (n + j) := by ext <;> simp
/-- Action of `sv1Phi` on `dfM`. -/
theorem sv1Phi_dfM (n : ℤ) : sv1Phi K mu j (dfM (cocycleSV1 K 1 mu) n) = 0 := by ext <;> simp
/-- Action of `sv1Phi` on `dfY`. -/
theorem sv1Phi_dfY (n : ℤ) : sv1Phi K mu j (dfY (cocycleSV1 K 1 mu) n) = 0 := by ext <;> simp
/-- Action of `sv1Phi` on `dfCentral`. -/
theorem sv1Phi_dfCentral (z : K) :
    sv1Phi K mu j (dfCentral (cocycleSV1 K 1 mu) z) = 0 := by ext <;> simp

/-- Odd-degree `2⁻¹`-derivation `L_n ↦ Y_{n+j+1/2}`, `Y_{n+1/2} ↦ M_{n+j+1}` (`2 * j + 1`). -/
noncomputable def sv1Psi : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu where
  toFun x := ⟨0, x.modeY.mapDomain (· + (j + 1)), x.modeL.mapDomain (· + j), 0⟩
  map_add' _ _ := by ext <;> simp [Finsupp.mapDomain_add]
  map_smul' _ _ := by ext <;> simp [Finsupp.mapDomain_smul]

/-- Evaluation formula for `sv1Psi`. -/
@[simp] theorem sv1Psi_apply (x : DeformativeSV1 K 1 mu) :
    sv1Psi K mu j x = ⟨0, x.modeY.mapDomain (· + (j + 1)), x.modeL.mapDomain (· + j), 0⟩ := by rfl
/-- Action of `sv1Psi` on `dfL`. -/
theorem sv1Psi_dfL (n : ℤ) : sv1Psi K mu j (dfL (cocycleSV1 K 1 mu) n) =
    dfY (cocycleSV1 K 1 mu) (n + j) := by ext <;> simp
/-- Action of `sv1Psi` on `dfY`. -/
theorem sv1Psi_dfY (n : ℤ) : sv1Psi K mu j (dfY (cocycleSV1 K 1 mu) n) =
    dfM (cocycleSV1 K 1 mu) (n + j + 1) := by ext <;> simp [add_assoc]
/-- Action of `sv1Psi` on `dfM`. -/
theorem sv1Psi_dfM (n : ℤ) : sv1Psi K mu j (dfM (cocycleSV1 K 1 mu) n) = 0 := by ext <;> simp
/-- Action of `sv1Psi` on `dfCentral`. -/
theorem sv1Psi_dfCentral (z : K) :
    sv1Psi K mu j (dfCentral (cocycleSV1 K 1 mu) z) = 0 := by ext <;> simp

variable {K}

/-- `sv1Phi K mu j` is nonzero. -/
theorem sv1Phi_ne_zero (mu : K) (j : ℤ) : sv1Phi K mu j ≠ 0 := fun h ↦ by
  simpa [sv1Phi_dfL] using congrArg (·.modeM j) (LinearMap.congr_fun h (sv1L 1 mu 0))

/-- `sv1Psi K mu j` is nonzero. -/
theorem sv1Psi_ne_zero (mu : K) (j : ℤ) : sv1Psi K mu j ≠ 0 := fun h ↦ by
  simpa [sv1Psi_dfL] using congrArg (·.modeY j) (LinearMap.congr_fun h (sv1L 1 mu 0))

/-- Every `sv1Phi K mu j` is a `(2 : K)⁻¹`-derivation of `DeformativeSV1 K 1 mu`. -/
theorem isDeltaDerivation_sv1Phi (mu : K) (j : ℤ) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv1Phi K mu j) := by
  refine isDeltaDerivation_inv_two_of_gen (sv1Phi_dfCentral K mu j) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro m n <;> simp only [df_lie_L_L, df_lie_L_M, df_lie_L_Y, df_lie_M_M, df_lie_M_Y,
      df_lie_Y_Y, df_lie_M_L, cocycleSV1_LM, cocycleSV1_LY, cocycleSV1_MY, cocycleSV1_YY,
      dfCentral_zero, add_zero, map_add, map_smul, map_zero, sv1Phi_dfL, sv1Phi_dfM, sv1Phi_dfY,
      sv1Phi_dfCentral, zero_lie, lie_zero, smul_zero]
  rw [show n + (m + j) = m + n + j by omega, show m + (n + j) = m + n + j by omega,
    smul_smul, ← neg_smul, ← add_smul]
  congr 1; push_cast; ring

/-- `sv1Phi K mu j` is homogeneous of degree `2 * j` for `sv1Grading K 1 mu`. -/
theorem isHomogeneousDeltaDerivation_sv1Phi (mu : K) (j : ℤ) :
    LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K 1 mu) ((2 : K)⁻¹) (2 * j)
      (sv1Phi K mu j) := ⟨isDeltaDerivation_sv1Phi mu j, fun h x hx ↦ by
  rw [mem_extGrading_iff] at hx ⊢
  exact ⟨fun m hm ↦ ⟨by simp, by simp [mapDomain_add_apply, (hx.1 (m - j) (by omega)).1]⟩,
    fun _ _ ↦ by simp, by simp⟩⟩

/-- Every `sv1Psi K mu j` is a `(2 : K)⁻¹`-derivation of `DeformativeSV1 K 1 mu`. -/
theorem isDeltaDerivation_sv1Psi (mu : K) (j : ℤ) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv1Psi K mu j) := by
  refine isDeltaDerivation_inv_two_of_gen (sv1Psi_dfCentral K mu j) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro m n <;> simp only [df_lie_L_L, df_lie_L_M, df_lie_L_Y, df_lie_M_M, df_lie_M_Y,
      df_lie_Y_Y, df_lie_Y_L, df_lie_Y_M, cocycleSV1_LM, cocycleSV1_LY, cocycleSV1_MY,
      cocycleSV1_YY, dfCentral_zero, add_zero, map_add, map_smul, map_zero, sv1Psi_dfL,
      sv1Psi_dfM, sv1Psi_dfY, sv1Psi_dfCentral, zero_lie, lie_zero, smul_zero, neg_zero]
  · rw [show n + (m + j) = m + n + j by omega, show m + (n + j) = m + n + j by omega,
      smul_smul, ← neg_smul, ← add_smul]; congr 1; push_cast; ring
  · rw [show m + j + n + 1 = m + n + j + 1 by omega, show m + (n + j + 1) = m + n + j + 1 by omega,
      smul_smul, ← add_smul]
    congr 1; push_cast; linear_combination (1 - 2 * (m : K)) * two_mul_inv_two K

/-- `sv1Psi K mu j` is homogeneous of degree `2 * j + 1` for `sv1Grading K 1 mu`. -/
theorem isHomogeneousDeltaDerivation_sv1Psi (mu : K) (j : ℤ) :
    LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K 1 mu) ((2 : K)⁻¹) (2 * j + 1)
      (sv1Psi K mu j) := ⟨isDeltaDerivation_sv1Psi mu j, fun h x hx ↦ by
  rw [mem_extGrading_iff] at hx ⊢
  exact ⟨fun m hm ↦ ⟨by simp, by simp [mapDomain_add_apply, hx.2.1 (m - (j + 1)) (by omega)]⟩,
    fun m hm ↦ by simp [mapDomain_add_apply, (hx.1 (m - j) (by omega)).1], by simp⟩⟩

end HomogeneousMaps

/-! ### 3. Erratum 3 Refutations of Source Lemma `even1` (`main.tex:903-911`) -/

section Erratum3Refutations

private lemma id_not_homog_two_mul_one (lam : ℚ) :
    ¬ LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading ℚ lam 0) ((2 : ℚ)⁻¹) (2 * 1)
      (LinearMap.id : DeformativeSV1 ℚ lam 0 →ₗ[ℚ] DeformativeSV1 ℚ lam 0) := fun h ↦ by
  have hL0 := ((mem_extGrading_iff _ _ _ _).mp (h.map_mem (sv1_L_mem lam (0 : ℚ) 0))).1 0 (by omega)
  simp at hL0

/-- **Erratum 3 (`main.tex:905-906`, `\ref{even1}` part 1)**: for `λ = 0`, `μ = -1/2`, the
degree-`0` homogeneous `2⁻¹`-derivation space contains `LinearMap.id ≠ 0`. -/
theorem sv1_even1_part1_refutation :
    ∃ ψ : DeformativeSV1 ℚ 0 ((0 : ℤ) - (2 : ℚ)⁻¹) →ₗ[ℚ]
        DeformativeSV1 ℚ 0 ((0 : ℤ) - (2 : ℚ)⁻¹),
      LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading ℚ 0 ((0 : ℤ) - (2 : ℚ)⁻¹))
        ((2 : ℚ)⁻¹) (2 * 0) ψ ∧ ψ ≠ 0 := by
  refine ⟨LinearMap.id, ⟨?_, fun _ _ hx ↦ by simpa using hx⟩, fun h0 ↦ ?_⟩
  · simpa using LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one
      (L := DeformativeSV1 ℚ 0 ((0 : ℤ) - (2 : ℚ)⁻¹)) (by norm_num) (1 : ℚ)
  · have hm := congrArg (·.modeL 0) (LinearMap.congr_fun h0 (sv1L 0 ((0 : ℤ) - (2 : ℚ)⁻¹) 0))
    simp at hm

/-- **Erratum 3 (`main.tex:908`, `\ref{even1}` part 2, `λ ≠ 1`)**: `LinearMap.id ∉ Δ_{2j}` for
`j = 1 ≠ 0` (`λ = 0`, `μ = 0`). -/
theorem sv1_even1_part2_refutation_ne_one :
    ¬ LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading ℚ 0 0) ((2 : ℚ)⁻¹) (2 * 1)
      (LinearMap.id : DeformativeSV1 ℚ 0 0 →ₗ[ℚ] DeformativeSV1 ℚ 0 0) :=
  id_not_homog_two_mul_one 0

/-- **Erratum 3 (`main.tex:909`, `\ref{even1}` part 2, `λ = 1`)**: `LinearMap.id ∉ Δ_{2j}` for
`j = 1 ≠ 0` (`λ = 1`, `μ = 0`). -/
theorem sv1_even1_part2_refutation_one :
    ¬ LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading ℚ 1 0) ((2 : ℚ)⁻¹) (2 * 1)
      (LinearMap.id : DeformativeSV1 ℚ 1 0 →ₗ[ℚ] DeformativeSV1 ℚ 1 0) :=
  id_not_homog_two_mul_one 1

end Erratum3Refutations

/-! ### 4. Repaired Even-Degree Homogeneous Classification (`main.tex:903-979`) -/

section EvenDegree

private lemma sv1_central_proj_eq {K : Type*} [Field K] [CharZero K] (lam mu : K)
    {φ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, (∀ n : ℤ, (φ (sv1L lam mu n)).modeL = c • Finsupp.single n 1 ∧
        (φ (sv1L lam mu n)).central = 0) ∧
      (φ (sv1CL K lam mu)).modeL = 0 ∧ (φ (sv1CL K lam mu)).central = c := by
  let projL : DeformativeSV1 K lam mu →ₗ[K] LieAlgebra.Virasoro K :=
    ⟨⟨fun x ↦ ⟨x.modeL, x.central⟩, fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl⟩,
      fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl⟩
  have hpL (m : ℤ) : projL (sv1L lam mu m) = LieAlgebra.Virasoro.d K m :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpC (z : K) : projL (dfCentral (cocycleSV1 K lam mu) z) =
      z • LieAlgebra.Virasoro.c K := LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpM (m : ℤ) : projL (sv1M lam mu m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpY (m : ℤ) : projL (sv1Y lam mu m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hproj (x y : DeformativeSV1 K lam mu) : projL ⁅x, y⁆ = ⁅projL x, projL y⁆ := by
    have hB : LinearMap.mk₂ K (fun x y ↦ projL ⁅x, y⁆ - ⁅projL x, projL y⁆)
        (fun _ _ _ ↦ by simp [add_lie]; abel) (fun _ _ _ ↦ by simp [smul_lie, smul_sub])
        (fun _ _ _ ↦ by simp [lie_add]; abel) (fun _ _ _ ↦ by simp [lie_smul, smul_sub]) = 0 := by
      refine bilin_eq_zero_of_skew _
        (fun x y ↦ by
          simp only [LinearMap.mk₂_apply]
          rw [← lie_skew x y, ← lie_skew (projL x) (projL y), map_neg]; abel)
        (fun _ _ ↦ by simp [hpC, LieAlgebra.Virasoro.lie_c_right])
        (fun m n ↦ by
          simp only [LinearMap.mk₂_apply, df_lie_L_L, cocycleSV1_LL, map_add, map_smul,
            hpL, hpC, LieAlgebra.Virasoro.lie_d, sub_eq_zero]
          split_ifs <;> simp only [zero_smul, add_zero, Int.cast_smul_eq_zsmul])
        (fun _ _ ↦ by simp [hpL, hpM]) (fun _ _ ↦ by simp [hpL, hpY])
        (fun _ _ ↦ by simp [hpM]) (fun _ _ ↦ by simp [hpM, hpY]) (fun _ _ ↦ by simp [hpM, hpY])
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)
  let liftL : LieAlgebra.Virasoro K →ₗ⁅K⁆ DeformativeSV1 K lam mu :=
    (sv1VirSubalgebra K lam mu).incl.comp (sv1VirSubalgebraEquiv K lam mu).symm.toLieHom
  have hpl : projL ∘ₗ liftL.toLinearMap = LinearMap.id := LieAlgebra.Virasoro.linearMap_ext_d_c
    (fun n ↦ by simp [liftL, LieHom.coe_toLinearMap, hpL])
    (by simp [liftL, LieHom.coe_toLinearMap, sv1CL_def, hpC])
  have hpl_apply (w : LieAlgebra.Virasoro K) : projL (liftL w) = w := LinearMap.congr_fun hpl w
  obtain ⟨c, hΦc⟩ := LieAlgebra.Virasoro.exists_eq_smul_id_of_isDeltaDerivation_inv_two
    (φ := projL ∘ₗ φ ∘ₗ liftL.toLinearMap) fun u v ↦ by
      simp [hφ (liftL u) (liftL v), hproj, hpl_apply]
  have hc := LinearMap.congr_fun hΦc (.c K)
  refine ⟨c, fun n ↦ ?_, by simpa [projL, liftL] using congrArg LieAlgebra.Virasoro.mode hc,
    by simpa [projL, liftL] using congrArg LieAlgebra.Virasoro.central hc⟩
  have hn := LinearMap.congr_fun hΦc (.d K n)
  exact ⟨by simpa [projL, liftL] using congrArg LieAlgebra.Virasoro.mode hn,
    by simpa [projL, liftL] using congrArg LieAlgebra.Virasoro.central hn⟩

private lemma sv1_homog_even_core {K : Type*} [Field K] [CharZero K] {lam mu : K} {j : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹) (2 * j) ψ) :
    ∃ c₀ a : K, (j ≠ 0 → c₀ = 0) ∧ (lam ≠ 1 → a = 0) ∧
      (∀ n : ℤ, ψ (sv1L lam mu n) = c₀ • sv1L lam mu n + a • sv1M lam mu (n + j)) ∧
      (∀ n : ℤ, ψ (sv1M lam mu n) = c₀ • sv1M lam mu n) ∧
      (∀ n : ℤ, ψ (sv1Y lam mu n) = c₀ • sv1Y lam mu n) ∧
      ψ (sv1CL K lam mu) = c₀ • sv1CL K lam mu := by
  classical
  have h2ψ := two_smul_half hψ.1
  have hL_mem (n : ℤ) := sv1_deg_mem hψ (sv1_L_mem lam mu n) (show 2 * (n + j) = 2 * j + 2 * n by
    omega)
  obtain ⟨c₀, hcL, hCL_modeL, hCL_cent⟩ := sv1_central_proj_eq lam mu hψ.1
  have hc₀_ne : j ≠ 0 → c₀ = 0 := fun hj ↦ by
    have h0 := ((mem_extGrading_iff _ _ _ _).mp (hL_mem 0)).1 0 (by omega)
    simpa [h0.1] using (congrArg (fun f : ℤ →₀ K ↦ f 0) (hcL 0).1).symm
  have hc₀_j : c₀ * (j : K) = 0 := by by_cases hj : j = 0 <;> simp [hj, hc₀_ne]
  let σ : ℤ → K := fun n ↦ (ψ (sv1Y lam mu n)).modeY (n + j)
  have hY_eq (n : ℤ) : ψ (sv1Y lam mu n) = σ n • sv1Y lam mu (n + j) :=
    sv1_grade_odd_eq (k := n + j) (sv1_deg_mem hψ (sv1_Y_mem lam mu n) (by omega))
  let δ : ℤ → K := fun n ↦ (ψ (sv1M lam mu n)).modeM (n + j)
  have hM_eq (n : ℤ) : ψ (sv1M lam mu n) = δ n • sv1M lam mu (n + j) := by
    obtain ⟨p, q, hpq, _⟩ := exists_pair_add_succ_eq n
    have hbr := h2ψ (sv1Y lam mu p) (sv1Y lam mu q)
    rw [sv1_lie_YY, hpq, map_smul, hY_eq p, hY_eq q] at hbr
    simp only [smul_lie, lie_smul, sv1_lie_YY] at hbr
    have hne : (2 : K) * ((q : K) - p) ≠ 0 := by exact_mod_cast (by omega : 2 * (q - p) ≠ 0)
    have hL := (smul_eq_zero.mp (by
      simpa [-smul_eq_zero, ← mul_smul] using congrArg (·.modeL) hbr)).resolve_left hne
    have hC : (ψ (sv1M lam mu n)).central = 0 :=
      (by simpa [← mul_smul] using congrArg (·.central) hbr :
        (q : K) - p = 0 ∨ (ψ (sv1M lam mu n)).central = 0).resolve_left
        (by exact_mod_cast (by omega : q - p ≠ 0))
    simpa [δ, hL, hC] using
      sv1_grade_even_eq (k := n + j) (sv1_deg_mem hψ (sv1_M_mem lam mu n) (by omega))
  let α : ℤ → K := fun n ↦ (ψ (sv1L lam mu n)).modeM (n + j)
  have hL_tmp (n : ℤ) : ψ (sv1L lam mu n) = c₀ • sv1L lam mu n + α n • sv1M lam mu (n + j) := by
    have h0 := congrArg (fun f : ℤ →₀ K ↦ f (n + j)) (hcL n).1
    by_cases hj : j = 0
    · subst hj
      have hm : ψ (sv1L lam mu n) ∈ sv1Grading K lam mu (2 * n) := by simpa using hL_mem n
      simpa [α, (hcL n).2, show (ψ (sv1L lam mu n)).modeL n = c₀ by simpa using h0] using
        sv1_grade_even_eq (k := n) hm
    · simpa [α, (hcL n).2, hc₀_ne hj, show (ψ (sv1L lam mu n)).modeL (n + j) = 0 by
        simpa [hc₀_ne hj] using h0] using sv1_grade_even_eq (k := n + j) (hL_mem n)
  have hLL_eq (m n : ℤ) (hmn : m + n ≠ 0 ∨ (m = 1 ∧ n = -1) ∨ m = 0) :
      2 * ((n : K) - m) * α (m + n) = ((n : K) + (j + 2 * mu) - lam * m) * α n -
        ((m : K) + (j + 2 * mu) - lam * n) * α m := by
    have hκ0 : (cocycleSV1 K lam mu).LL m n = 0 := by
      rw [cocycleSV1_LL]; rcases hmn with h | ⟨rfl, rfl⟩ | rfl
      · exact ite_eq_right_iff.mpr (absurd · h)
      · simp [LieAlgebra.Virasoro.centralCoeff_one]
      · split_ifs with h <;> simp_all [LieAlgebra.Virasoro.centralCoeff_zero]
    have hbr := h2ψ (sv1L lam mu m) (sv1L lam mu n)
    rw [sv1_lie_LL, hκ0, zero_smul, add_zero, map_smul, hL_tmp (m + n), hL_tmp m, hL_tmp n] at hbr
    have hm := congrArg (·.modeM (m + n + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, sv1_lie_LL, sv1_lie_ML, sv1_lie_LM, hκ0,
      zero_smul, add_zero, add_modeM, smul_modeM, neg_modeM, dfL_modeM, dfM_modeM,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, show n + (m + j) = m + n + j by omega,
      show m + (n + j) = m + n + j by omega] at hm
    push_cast at hm ⊢; linear_combination hm
  have hLM_eq (m n : ℤ) : 2 * ((n : K) - lam * m + 2 * mu) * δ (m + n) =
      c₀ * ((n : K) - lam * m + 2 * mu) + ((n : K) + j - lam * m + 2 * mu) * δ n := by
    have hbr := h2ψ (sv1L lam mu m) (sv1M lam mu n)
    rw [sv1_lie_LM, map_smul, hM_eq (m + n), hL_tmp m, hM_eq n] at hbr
    have hm := congrArg (·.modeM (m + n + j)) hbr
    have hc₀s : c₀ * (Finsupp.single (m + n) (1 : K)) (m + n + j) = c₀ := by
      by_cases hj : j = 0 <;> simp [hj, hc₀_ne]
    simp only [add_lie, smul_lie, lie_smul, sv1_lie_LM, df_lie_M_M, add_modeM, smul_modeM,
      zero_modeM, dfM_modeM, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero,
      show m + (n + j) = m + n + j by omega] at hm
    push_cast at hm ⊢; linear_combination hm + ((n : K) - lam * m + 2 * mu) * hc₀s
  have hYY_eq (m n : ℤ) : 2 * ((n : K) - m) * δ (m + n + 1) =
      ((n : K) - m - j) * σ m + ((n : K) - m + j) * σ n := by
    have hbr := h2ψ (sv1Y lam mu m) (sv1Y lam mu n)
    rw [sv1_lie_YY, map_smul, hM_eq (m + n + 1), hY_eq m, hY_eq n] at hbr
    have hm := congrArg (·.modeM (m + n + j + 1)) hbr
    simp only [smul_lie, lie_smul, sv1_lie_YY, add_modeM, smul_modeM, dfM_modeM, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      show m + n + 1 + j = m + n + j + 1 by omega, show m + j + n + 1 = m + n + j + 1 by omega,
      show m + (n + j) + 1 = m + n + j + 1 by omega] at hm
    push_cast at hm ⊢; linear_combination hm
  have hδ_ne (n : ℤ) (hn : (n : K) - j + 2 * mu ≠ 0) : δ n = c₀ := by
    have h := hLM_eq 0 n; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h + hc₀_j :
      ((n : K) - j + 2 * mu) * (δ n - c₀) = 0)).resolve_left hn)
  have hδ_σ : (∀ n : ℤ, δ n = c₀) ∧ (∀ m : ℤ, σ m = c₀) := by
    by_cases hj : j = 0
    · subst hj
      have hsum (u v : ℤ) (huv : u ≠ v) (huv1 : (1 : K) * (v : K) + (u + 1 + 2 * mu) ≠ 0) :
          σ u + σ v = 2 * c₀ := by
        have h := hYY_eq u v; rw [hδ_ne (u + v + 1) (fun hc ↦ huv1 (by
          push_cast at hc; linear_combination hc))] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by push_cast at h ⊢; linear_combination -h :
          ((v : K) - u) * (σ u + σ v - 2 * c₀) = 0)).resolve_left
          (by exact_mod_cast sub_ne_zero.mpr huv.symm))
      have hσ (m : ℤ) : σ m = c₀ := by
        obtain ⟨p, hpm, hp1⟩ := exists_avoid_affine {m} (Or.inl one_ne_zero) (b := m + 1 + 2 * mu)
        obtain ⟨q, hq, hq1⟩ := exists_avoid_affine ({m, p} ∪ affineRoot (1 : K) (p + 1 + 2 * mu))
          (Or.inl one_ne_zero) (b := m + 1 + 2 * mu)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hpm hq
        have hq2 := affine_ne_zero_of_not_mem (K := K) (Or.inl one_ne_zero) hq.2
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by
          linear_combination (hsum m p (Ne.symm hpm) hp1) + (hsum m q (Ne.symm hq.1.1) hq1) -
            (hsum p q (Ne.symm hq.1.2) hq2) : (2 : K) * (σ m - c₀) = 0)).resolve_left two_ne_zero)
      refine ⟨fun n ↦ ?_, hσ⟩
      obtain ⟨p, q, hpq, _⟩ := exists_pair_add_succ_eq n; have h := hYY_eq p q
      rw [hpq, hσ p, hσ q] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by push_cast at h ⊢; linear_combination h :
        2 * ((q : K) - p) * (δ n - c₀) = 0)).resolve_left
        (by exact_mod_cast (by omega : 2 * (q - p) ≠ 0)))
    · have hδ (n : ℤ) : δ n = c₀ := by
        by_cases hn_eq : (n : K) - j + 2 * mu = 0
        · obtain ⟨m, hm, hc⟩ := exists_avoid_affine ({0} : Finset ℤ)
            (Or.inr (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hj))) (a := -lam) (b := 2 * j)
          have h1 := hLM_eq m n
          rw [hδ_ne (m + n) (fun h ↦ by
            simp only [Finset.mem_singleton] at hm
            exact hm (Int.cast_injective (by push_cast at h; linear_combination h - hn_eq))),
            hc₀_ne hj, zero_mul, zero_add] at h1
          rw [hc₀_ne hj]; exact (mul_eq_zero.mp (by linear_combination -h1 :
            ((n : K) + j - lam * m + 2 * mu) * δ n = 0)).resolve_left
            fun hce ↦ hc (by linear_combination hce - hn_eq)
        · exact hδ_ne n hn_eq
      refine ⟨hδ, fun m ↦ ?_⟩
      have h := hYY_eq m (m - j); rw [hδ (m + (m - j) + 1), hc₀_ne hj, mul_zero] at h
      rw [hc₀_ne hj]; exact (mul_eq_zero.mp (by push_cast at h ⊢; linear_combination -h :
        (-2 * (j : K)) * σ m = 0)).resolve_left
        (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hj))
  let a : K := if lam = 1 then α 0 else 0
  have ha_eq (n : ℤ) : α n = a := by
    by_cases hlam : lam = 1
    · simpa [a, hlam] using
        alpha_shift_eq_const (j + 2 * mu) α (fun m n hmn ↦ by simpa [hlam] using hLL_eq m n hmn) n
    · simpa [a, hlam] using alpha_shift_eq_zero hlam α hLL_eq n
  have hCL_eq : ψ (sv1CL K lam mu) = c₀ • sv1CL K lam mu := by
    have hsh := sv1_grade_even_eq (k := j) (by simpa using hψ.map_mem (sv1_CL_mem lam mu))
    have hbr := h2ψ (sv1L lam mu 2) (sv1L lam mu (-2))
    have hcc : (cocycleSV1 K lam mu).LL 2 (-2) = (2 : K)⁻¹ := by
      simp [LieAlgebra.Virasoro.centralCoeff_two]
    rw [sv1_lie_LL, show (2 : ℤ) + -2 = 0 by omega, hcc, map_add, map_smul, map_smul] at hbr
    simp only [smul_add, smul_smul, two_mul_inv_two K, one_smul, hL_tmp 0, ha_eq 0, hL_tmp 2,
      ha_eq 2, hL_tmp (-2), ha_eq (-2)] at hbr
    have hmM := congrArg (·.modeM j) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, sv1_lie_LL, sv1_lie_ML, sv1_lie_LM,
      show (2 : ℤ) + -2 = 0 by omega, add_modeM, smul_modeM, neg_modeM, dfL_modeM, dfM_modeM,
      sv1CL_modeM, add_zero, smul_zero, zero_add, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, show (-2 : ℤ) + (2 + j) = j by omega,
      show (2 : ℤ) + (-2 + j) = j by omega, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hmM
    have ha1 : a * (lam - 1) = 0 := by by_cases hlam : lam = 1 <;> simp [a, hlam]
    simpa [hCL_modeL, hCL_cent, show (ψ (sv1CL K lam mu)).modeM j = 0 by
      push_cast at hmM; linear_combination hmM - 4 * ha1] using hsh
  refine ⟨c₀, a, hc₀_ne, fun hlam ↦ by simp [a, hlam], fun n ↦ by rw [hL_tmp n, ha_eq n],
    fun n ↦ ?_, fun n ↦ ?_, hCL_eq⟩
  · by_cases hj : j = 0
    · subst hj; simp [hM_eq n, hδ_σ.1 n]
    · simp [hM_eq n, hδ_σ.1 n, hc₀_ne hj]
  · by_cases hj : j = 0
    · subst hj; simp [hY_eq n, hδ_σ.2 n]
    · simp [hY_eq n, hδ_σ.2 n, hc₀_ne hj]

/-- **Repaired Lemma `even1` (`λ ≠ 1`) (`main.tex:903-979`)**: for all `lam ≠ 1` and `mu : K`,
homogeneous `2⁻¹`-derivations of degree `2 * j` vanish if `j ≠ 0` and equal `c • Id` if `j = 0`. -/
theorem sv1_homog_even_of_ne_one {K : Type*} [Field K] [CharZero K] {lam mu : K}
    (hlam : lam ≠ 1) {j : ℤ} {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → ψ = 0) ∧ (j = 0 → ∃ c : K, ψ = c • LinearMap.id) := by
  obtain ⟨c₀, a, hc₀, ha, hL, hM, hY, hC⟩ := sv1_homog_even_core hψ
  have hψ_eq : ψ = c₀ • LinearMap.id := linearMap_ext
    (fun n ↦ by rw [hL n, ha hlam, zero_smul, add_zero]; rfl) (fun n ↦ by rw [hM n]; rfl)
    (fun n ↦ by rw [hY n]; rfl)
    (fun z ↦ by rw [dfCentral_eq_smul_sv1CL, map_smul, hC, smul_comm]; rfl)
  exact ⟨fun hj ↦ by simp [hψ_eq, hc₀ hj], fun _ ↦ ⟨c₀, hψ_eq⟩⟩

/-- **Repaired Lemma `even1` (`λ = 1`) (`main.tex:903-979`)**: homogeneous `2⁻¹`-derivations of
degree `2 * j` on `DeformativeSV1 K 1 mu` equal `a • sv1Phi K mu j` (`j ≠ 0`) or
`c • LinearMap.id + a • sv1Phi K mu 0` (`j = 0`). -/
theorem sv1_homog_even_one {K : Type*} [Field K] [CharZero K] {mu : K} {j : ℤ}
    {ψ : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K 1 mu) ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → ∃ a : K, ψ = a • sv1Phi K mu j) ∧
      (j = 0 → ∃ c a : K, ψ = c • LinearMap.id + a • sv1Phi K mu 0) := by
  obtain ⟨c₀, a, hc₀, _, hL, hM, hY, hC⟩ := sv1_homog_even_core hψ
  have hψ_eq : ψ = c₀ • LinearMap.id + a • sv1Phi K mu j := by
    refine linearMap_ext
      (fun n ↦ by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sv1Phi_dfL]
        exact hL n)
      (fun n ↦ by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sv1Phi_dfM, smul_zero, add_zero]
        exact hM n)
      (fun n ↦ by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sv1Phi_dfY, smul_zero, add_zero]
        exact hY n)
      (fun z ↦ by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sv1Phi_dfCentral, smul_zero, add_zero]
        nth_rw 1 [dfCentral_eq_smul_sv1CL]
        rw [map_smul, hC, smul_comm, ← dfCentral_eq_smul_sv1CL])
  exact ⟨fun hj ↦ ⟨a, by simp [hψ_eq, hc₀ hj]⟩, fun hj ↦ ⟨c₀, a, hj ▸ hψ_eq⟩⟩

end EvenDegree

/-! ### 5. Odd-Degree Homogeneous Classification (`main.tex:981-1032`, Lemma `lem10`) -/

section OddDegree

private lemma sv1_odd_modeShapes {K : Type*} [Field K] [CharZero K] {lam mu : K} {j : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹)
      (2 * j + 1) ψ) :
    (∀ n : ℤ, ψ (sv1L lam mu n) = (ψ (sv1L lam mu n)).modeY (n + j) • sv1Y lam mu (n + j)) ∧
    (∀ n : ℤ, ψ (sv1M lam mu n) = (ψ (sv1M lam mu n)).modeY (n + j) • sv1Y lam mu (n + j)) ∧
    (∀ n : ℤ, ψ (sv1Y lam mu n) =
      (ψ (sv1Y lam mu n)).modeL (n + j + 1) • sv1L lam mu (n + j + 1) +
      (ψ (sv1Y lam mu n)).modeM (n + j + 1) • sv1M lam mu (n + j + 1) +
      (ψ (sv1Y lam mu n)).central • sv1CL K lam mu) ∧ ψ (sv1CL K lam mu) = 0 := by
  have hc := mem_center_modeL_modeY_eq_zero
    (mem_center_of_mem_inv_two two_ne_zero hψ.1 (dfCentral_mem_center (1 : K)))
  rw [← sv1CL_def] at hc
  refine ⟨fun n ↦ sv1_grade_odd_eq (k := n + j) (sv1_deg_mem hψ (sv1_L_mem lam mu n) (by omega)),
    fun n ↦ sv1_grade_odd_eq (k := n + j) (sv1_deg_mem hψ (sv1_M_mem lam mu n) (by omega)),
    fun n ↦ sv1_grade_even_eq (k := n + j + 1) (sv1_deg_mem hψ (sv1_Y_mem lam mu n) (by omega)),
    ?_⟩
  have hmem : ψ (sv1CL K lam mu) ∈ sv1Grading K lam mu (2 * j + 1) := by
    simpa using hψ.map_mem (sv1_CL_mem lam mu)
  simpa [hc.2] using sv1_grade_odd_eq (k := j) hmem

private lemma sv1_odd_beta_gamma_alpha_rel {K : Type*} [Field K] [CharZero K] {lam mu : K} {j : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹)
      (2 * j + 1) ψ)
    (hMY : ∀ n : ℤ, n ≠ -j - 1 → ∀ m : ℤ,
      ψ ⁅sv1M lam mu m, sv1Y lam mu n⁆ = ⁅ψ (sv1M lam mu m), sv1Y lam mu n⁆)
    (hYY : ∀ n : ℤ, n ≠ -j - 1 → ∀ m : ℤ,
      ψ ⁅sv1Y lam mu m, sv1Y lam mu n⁆ = ⁅ψ (sv1Y lam mu m), sv1Y lam mu n⁆) :
    (∀ m : ℤ, (ψ (sv1M lam mu m)).modeY (m + j) = 0) ∧
    (∀ m : ℤ, (ψ (sv1Y lam mu m)).modeL (m + j + 1) = 0) ∧
    (∀ m n : ℤ, 2 * ((n : K) - m) * (ψ (sv1L lam mu (m + n))).modeY (m + n + j) =
      ((n : K) + (j + (2 : K)⁻¹ + mu) - ((lam + 1) * (2 : K)⁻¹) * m) *
        (ψ (sv1L lam mu n)).modeY (n + j) -
      ((m : K) + (j + (2 : K)⁻¹ + mu) - ((lam + 1) * (2 : K)⁻¹) * n) *
        (ψ (sv1L lam mu m)).modeY (m + j)) := by
  obtain ⟨hL_sh, hM_sh, hY_sh, hC_sh⟩ := sv1_odd_modeShapes hψ
  have hβ (m : ℤ) : (ψ (sv1M lam mu m)).modeY (m + j) = 0 := by
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ({-j - 1, m + j} : Finset ℤ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h1 := hMY n hn.1 m
    rw [sv1_lie_MY, map_zero, hM_sh m, smul_lie, sv1_lie_YY, smul_smul] at h1
    have hm := congrArg (·.modeM (m + j + n + 1)) h1
    simp only [zero_modeM, Finsupp.zero_apply, smul_modeM, dfM_modeM, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right (by exact_mod_cast (by omega : n - (m + j) ≠ 0))
  have hγ (m : ℤ) : (ψ (sv1Y lam mu m)).modeL (m + j + 1) = 0 := by
    let b0 : K := (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * ((m + j + 1 : ℤ) : K) + mu
    obtain ⟨n, hn, hc⟩ := exists_avoid_affine ({-j - 1} : Finset ℤ) (Or.inl one_ne_zero) (b := b0)
    have h1 := hYY n (by simpa using hn) m
    rw [sv1_lie_YY, map_smul, hM_sh (m + n + 1), hβ (m + n + 1), zero_smul, smul_zero, hY_sh m]
      at h1
    have hy := congrArg (·.modeY (m + j + 1 + n)) h1
    simp only [add_lie, smul_lie, sv1_lie_LY, sv1_lie_MY, lie_sv1CL_left, smul_zero, add_zero,
      zero_modeY, Finsupp.zero_apply, smul_modeY, dfY_modeY, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hy
    exact (mul_eq_zero.mp hy.symm).resolve_right
      fun hce ↦ hc (by dsimp [b0]; linear_combination hce)
  refine ⟨hβ, hγ, fun m n ↦ ?_⟩
  have hbr := two_smul_half hψ.1 (sv1L lam mu m) (sv1L lam mu n)
  rw [sv1_lie_LL, map_add, map_smul, map_smul, hC_sh, smul_zero, add_zero, hL_sh (m + n), hL_sh m,
    hL_sh n] at hbr
  have hy := congrArg (·.modeY (m + n + j)) hbr
  simp only [smul_lie, lie_smul, sv1_lie_YL, sv1_lie_LY, smul_modeY, add_modeY, neg_modeY,
    dfY_modeY, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, show n + (m + j) = m + n + j by omega,
    show m + (n + j) = m + n + j by omega] at hy
  push_cast at hy ⊢; linear_combination hy

/-- **Lemma `lem10` (`λ ≠ 1`) (`main.tex:981-1032`)**: for `lam ≠ 1` with
`(lam = -3 → μ ∉ 1/2 + ℤ)`, every homogeneous `2⁻¹`-derivation of degree `2 * j + 1` vanishes. -/
theorem sv1_homog_odd_of_ne_one {K : Type*} [Field K] [CharZero K] {lam mu : K}
    (hlam : lam ≠ 1) (hreg : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹) {j : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹)
      (2 * j + 1) ψ) : ψ = 0 := by
  have hcomm_ne (n : ℤ) (hn : n ≠ -j - 1) (x : DeformativeSV1 K lam mu) :
      ψ ⁅x, sv1Y lam mu n⁆ = ⁅ψ x, sv1Y lam mu n⁆ := by
    have hΘ := isHomogeneousDeltaDerivation_commutator_ad
      (sv1Grading K lam mu) (sv1_Y_mem lam mu n) hψ
    have h0 := LinearMap.congr_fun ((sv1_homog_even_of_ne_one hlam
      ((show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega) ▸ hΘ)).1 (by omega)) x
    rw [commutator_ad_apply, LinearMap.zero_apply] at h0; exact sub_eq_zero.mp h0
  obtain ⟨hL_sh, hM_sh, hY_sh, hC_sh⟩ := sv1_odd_modeShapes hψ
  obtain ⟨hβ, hγ, hα_rel⟩ := sv1_odd_beta_gamma_alpha_rel hψ
    (fun n hn m ↦ hcomm_ne n hn (sv1M lam mu m)) (fun n hn m ↦ hcomm_ne n hn (sv1Y lam mu m))
  have hlam' : (lam + 1) * (2 : K)⁻¹ ≠ 1 := fun h ↦
    hlam (by linear_combination 2 * h - (lam + 1) * two_mul_inv_two K)
  have hα := alpha_shift_eq_zero hlam' (fun n ↦ (ψ (sv1L lam mu n)).modeY (n + j))
    fun m n _ ↦ hα_rel m n
  have hL0 (n : ℤ) : ψ (sv1L lam mu n) = 0 := by rw [hL_sh n, hα n, zero_smul]
  have hM0 (n : ℤ) : ψ (sv1M lam mu n) = 0 := by rw [hM_sh n, hβ n, zero_smul]
  have hpick (k : ℤ) : ∃ m : ℤ, m ≠ k + j + 1 ∧ m ≠ 0 ∧
      ((k - m : ℤ) : K) + (2 : K)⁻¹ - (lam + 1) * (2 : K)⁻¹ * m + mu ≠ 0 := by
    obtain ⟨m, hm, hc⟩ := exists_avoid_affine ({0, k + j + 1} : Finset ℤ)
      (a := -((lam + 3) * (2 : K)⁻¹)) (b := (k : K) + (2 : K)⁻¹ + mu) (by
        by_cases h3 : lam = -3
        · exact Or.inr fun heq ↦ hreg h3 (-k) (by push_cast; linear_combination heq)
        · exact Or.inl <| neg_ne_zero.mpr <|
            mul_ne_zero (fun h ↦ h3 (eq_neg_of_add_eq_zero_left h)) (inv_ne_zero two_ne_zero))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact ⟨m, hm.2, hm.1, fun hce ↦
      hc (by push_cast at hce ⊢; linear_combination hce + (m : K) * two_mul_inv_two K)⟩
  have hδ (k : ℤ) : (ψ (sv1Y lam mu k)).modeM (k + j + 1) = 0 := by
    obtain ⟨m, _, _, hcoeff⟩ := hpick k
    have h1 := hcomm_ne (k - m) (by omega) (sv1L lam mu m)
    rw [hL0 m, zero_lie, sv1_lie_LY, map_smul, show m + (k - m) = k by omega, hY_sh k, hγ k,
      zero_smul, zero_add] at h1
    have hM := congrArg (·.modeM (k + j + 1)) h1
    simp only [add_modeM, smul_modeM, dfM_modeM, sv1CL_modeM, zero_modeM, Finsupp.add_apply,
      Finsupp.zero_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      mul_zero, add_zero] at hM
    exact (mul_eq_zero.mp hM).resolve_left hcoeff
  have hY_ne (k : ℤ) (hk : k ≠ -j - 1) : ψ (sv1Y lam mu k) = 0 := by
    have hZ := sv1_grade_even_central_eq_zero (by omega : k + j + 1 ≠ 0)
      (sv1_deg_mem hψ (sv1_Y_mem lam mu k) (by omega))
    simpa [hγ k, hδ k, hZ] using hY_sh k
  have hY0 (k : ℤ) : ψ (sv1Y lam mu k) = 0 := by
    by_cases hk : k = -j - 1
    · subst hk; obtain ⟨m, _, _, hcoeff⟩ := hpick (-j - 1)
      have hbr := two_smul_half hψ.1 (sv1L lam mu m) (sv1Y lam mu (-j - 1 - m))
      rw [hL0 m, zero_lie, zero_add, hY_ne (-j - 1 - m) (by omega), lie_zero, sv1_lie_LY,
        show m + (-j - 1 - m) = -j - 1 by omega, map_smul, smul_smul] at hbr
      exact (smul_eq_zero.mp hbr).resolve_left (mul_ne_zero two_ne_zero hcoeff)
    · exact hY_ne k hk
  exact linearMap_ext hL0 hM0 hY0 fun z ↦ by simp [dfCentral_eq_smul_sv1CL, hC_sh]

/-- Corollary of `sv1_homog_odd_of_ne_one` under `sv1Regime K lam mu` and `lam ≠ 1`. -/
theorem sv1_homog_odd_of_regime {K : Type*} [Field K] [CharZero K] {lam mu : K}
    (hreg : sv1Regime K lam mu) (hlam : lam ≠ 1) {j : ℤ}
    {ψ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K lam mu) ((2 : K)⁻¹)
      (2 * j + 1) ψ) : ψ = 0 :=
  sv1_homog_odd_of_ne_one hlam (sv1_not_minus_three_half_int_of_regime hreg) hψ

/-- **Lemma `lem10` (`λ = 1`) (`main.tex:986-1032`)**: for all `mu : K`, every homogeneous
`2⁻¹`-derivation of odd degree `2 * j + 1` on `DeformativeSV1 K 1 mu` equals `b • sv1Psi K mu j`. -/
theorem sv1_homog_odd_one {K : Type*} [Field K] [CharZero K] {mu : K} {j : ℤ}
    {ψ : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K 1 mu) ((2 : K)⁻¹)
      (2 * j + 1) ψ) : ∃ b : K, ψ = b • sv1Psi K mu j := by
  have hcomm (n : ℤ) (hn : n ≠ -j - 1) (x : DeformativeSV1 K 1 mu)
      (hx : sv1Phi K mu (j + n + 1) x = 0) : ψ ⁅x, sv1Y 1 mu n⁆ = ⁅ψ x, sv1Y 1 mu n⁆ := by
    have hΘ := isHomogeneousDeltaDerivation_commutator_ad (sv1Grading K 1 mu) (sv1_Y_mem 1 mu n) hψ
    obtain ⟨a, ha⟩ := (sv1_homog_even_one <|
      (show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega) ▸ hΘ).1 (by omega)
    have h0 := LinearMap.congr_fun ha x
    rw [commutator_ad_apply, LinearMap.smul_apply, hx, smul_zero] at h0; exact sub_eq_zero.mp h0
  obtain ⟨hL_sh, hM_sh, hY_sh, hC_sh⟩ := sv1_odd_modeShapes hψ
  obtain ⟨hβ, hγ, hα_rel⟩ := sv1_odd_beta_gamma_alpha_rel hψ
    (fun n hn m ↦ hcomm n hn _ (sv1Phi_dfM K mu _ m))
    (fun n hn m ↦ hcomm n hn _ (sv1Phi_dfY K mu _ m))
  let b : K := (ψ (sv1L 1 mu 0)).modeY j
  have h11 : (1 + (1 : K)) * (2 : K)⁻¹ = 1 := by linear_combination two_mul_inv_two K
  have hα (n : ℤ) : (ψ (sv1L 1 mu n)).modeY (n + j) = b := by
    simpa [b] using alpha_shift_eq_const (j + (2 : K)⁻¹ + mu)
      (fun n ↦ (ψ (sv1L 1 mu n)).modeY (n + j)) (fun m n _ ↦ by simpa [h11] using hα_rel m n) n
  let δ : ℤ → K := fun n ↦ (ψ (sv1Y 1 mu n)).modeM (n + j + 1)
  have hcY (k : ℤ) : (ψ (sv1Y 1 mu k)).central = 0 := by
    by_cases hk : k = -j - 1
    · subst hk; obtain ⟨m, _, hc⟩ := exists_avoid_affine (∅ : Finset ℤ)
        (Or.inl (by norm_num : (-2 : K) ≠ 0)) (b := ((-j - 1 : ℤ) : K) + (2 : K)⁻¹ + mu)
      have hbr := two_smul_half hψ.1 (sv1L 1 mu m) (sv1Y 1 mu (-j - 1 - m))
      rw [sv1_lie_LY, show m + (-j - 1 - m) = -j - 1 by omega, map_smul, hL_sh m,
        hY_sh (-j - 1 - m), hγ (-j - 1 - m), zero_smul, zero_add] at hbr
      have hC := congrArg (·.central) hbr
      simp only [smul_lie, lie_add, lie_smul, sv1_lie_YY, sv1_lie_LM, lie_sv1CL_right, smul_zero,
        add_zero, smul_central, add_central, dfM_central] at hC
      have hcoeff : ((-j - 1 - m : ℤ) : K) + (2 : K)⁻¹ - (1 + 1) * (2 : K)⁻¹ * m + mu ≠ 0 :=
        fun hce ↦ hc (by push_cast at hce ⊢; linear_combination hce + (m : K) * two_mul_inv_two K)
      exact ((mul_eq_zero.mp hC).resolve_left two_ne_zero |> mul_eq_zero.mp).resolve_left hcoeff
    · exact sv1_grade_even_central_eq_zero (by omega : k + j + 1 ≠ 0)
        (sv1_deg_mem hψ (sv1_Y_mem 1 mu k) (by omega))
  have hLY_eq (m n : ℤ) : ((2 : K) * (n : K) + 1 - 2 * m + 2 * mu) * δ (m + n) =
      b * ((n : K) - m - j) + ((n : K) + j + 1 - m + 2 * mu) * δ n := by
    have hbr := two_smul_half hψ.1 (sv1L 1 mu m) (sv1Y 1 mu n)
    rw [sv1_lie_LY, map_smul, hY_sh (m + n), hL_sh m, hα m, hY_sh n] at hbr
    simp only [hγ, hcY, zero_smul, zero_add, add_zero] at hbr
    have hm := congrArg (·.modeM (m + n + j + 1)) hbr
    simp only [smul_lie, lie_smul, sv1_lie_YY, sv1_lie_LM, add_modeM, smul_modeM, dfM_modeM,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      show m + j + n + 1 = m + n + j + 1 by omega, show m + (n + j + 1) = m + n + j + 1 by omega]
      at hm
    push_cast at hm ⊢
    linear_combination hm - 2 * δ (m + n) * two_mul_inv_two K + δ n * two_mul_inv_two K
  have hδ_ne (n : ℤ) (hn : n ≠ j) : δ n = b := by
    have h := hLY_eq 0 n; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h :
      ((n : K) - j) * (δ n - b) = 0)).resolve_left (by exact_mod_cast (by omega : n - j ≠ 0)))
  have hδ (n : ℤ) : δ n = b := by
    by_cases hn : n = j
    · subst hn; obtain ⟨m, hm, hne⟩ := exists_avoid_affine ({0} : Finset ℤ)
        (Or.inl (by norm_num : (-1 : K) ≠ 0)) (b := 2 * (n : K) + 1 + 2 * mu)
      have h := hLY_eq m n; rw [hδ_ne (m + n) (by
        simp only [Finset.mem_singleton] at hm; omega)] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
        (2 * (n : K) + 1 - m + 2 * mu) * (δ n - b) = 0)).resolve_left
        fun hc ↦ hne (by linear_combination hc))
    · exact hδ_ne n hn
  refine ⟨b, linearMap_ext (fun n ↦ by rw [hL_sh n, hα n, LinearMap.smul_apply, sv1Psi_dfL])
    (fun n ↦ by rw [hM_sh n, hβ n, zero_smul, LinearMap.smul_apply, sv1Psi_dfM, smul_zero])
    (fun n ↦ by rw [hY_sh n, hγ n, zero_smul, zero_add, hcY n, zero_smul, add_zero,
      show (ψ (sv1Y 1 mu n)).modeM (n + j + 1) = b from hδ n, LinearMap.smul_apply, sv1Psi_dfY])
    fun z ↦ by rw [LinearMap.smul_apply, sv1Psi_dfCentral, smul_zero, dfCentral_eq_smul_sv1CL,
      map_smul, hC_sh, smul_zero]⟩

end OddDegree

end Papers.arxiv_2408_14160
