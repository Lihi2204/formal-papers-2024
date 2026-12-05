module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphicSpaces
public import Papers.arxiv_2406_08088.ZAlmostAutomorphic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Asymptotically $\mathbb{Z}$-Almost Automorphic Functions on $\mathbb{R}^+$

This module formalizes Section 3.2 of Chávez and Quiñones Huatangari (2025, `arXiv:2406.08088`),
developing vector-valued piecewise continuous functions $PC_{\mathbb{Z}}(\mathbb{R}^+; E)$,
vanishing piecewise continuous functions $\mathbb{Z}C_0(\mathbb{R}^+; E)$, and asymptotically
$\mathbb{Z}$-almost automorphic functions $\mathbb{Z}AAA(\mathbb{R}^+; E)$ under standard Lean
axioms:

1. **Zero-limit rigidity (`NewTwoZAA`)**:
   `eq_zero_of_isZAlmostAutomorphic_of_tendsto_zero`, showing unconditionally that any
   $\mathbb{Z}$-almost automorphic function tending to $0$ as $t \to +\infty$ vanishes identically
   on $\mathbb{R}$.
2. **Half-line predicates $PC_{\mathbb{Z}}(\mathbb{R}^+; E)$, $\mathbb{Z}C_0(\mathbb{R}^+; E)$, and
   $\mathbb{Z}AAA(\mathbb{R}^+; E)$**:
   `IsPiecewiseContinuousZNonneg`, `IsVanishingPCZ`, `IsAsymptoticallyZAlmostAutomorphic`, and
   `IsBoundedAsymptoticallyZAlmostAutomorphic` (with Banach space and Banach algebra structures in
   `AsymptoticZAASpace`).
3. **Structural properties of $\mathbb{Z}AAA(\mathbb{R}^+; E)$ (`PropiZAA`)**:
   Uniqueness of the direct-sum decomposition
   (`unique_decomp_of_isAsymptoticallyZAlmostAutomorphic`), range inclusion
   `Set.range g ⊆ closure (f '' Set.Ici 0)`, preservation under floor discretization of
   $AAA(\mathbb{R}^+; E)$, uniform continuity transfer from $f$ to $g$, characterization of
   $KAAA(\mathbb{R}^+; E)$ via uniform continuity on $\mathbb{R}^+$, and the norm bound
   `‖g‖_∞ + ‖h‖_∞ ≤ 3 ‖f‖_∞`.
4. **Algebraic closure and multivariable polynomials (`thm0001`)**:
   Closure under addition, scalar multiplication, and multiplication, and invariance under
   `MvPolynomial.aeval`.
-/

public section

open Filter Set Topology AlmostAutomorphic

namespace Papers.arxiv_2406_08088

/-! ### Zero-Limit Rigidity for $\mathbb{Z}$-Almost Automorphic Functions -/

section ZeroLimitRigidity

/-- Any `ℤ`-almost automorphic function `g : ℝ → E` that converges to `0` as `t → +∞` vanishes
identically on `ℝ` (Theorem `NewTwoZAA`, proved unconditionally without boundedness). -/
theorem eq_zero_of_isZAlmostAutomorphic_of_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IsZAlmostAutomorphic g) (htend : Tendsto g atTop (𝓝 0)) : g = 0 := by
  ext t
  obtain ⟨φ, hφ, gtilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hg).2 (fun n : ℕ ↦ (n : ℤ))
  have hgt_zero : ∀ u : ℝ, gtilde u = 0 := fun u ↦ tendsto_nhds_unique (hlim u).1 <| by
    have hshift : Tendsto (fun n : ℕ ↦ u + ((φ n : ℤ) : ℝ)) atTop atTop := by
      simpa only [Int.cast_natCast, Function.comp_def] using
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact htend.comp hshift
  have hback : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 (g t)) := by
    simpa [hgt_zero] using (hlim t).2
  exact tendsto_nhds_unique hback tendsto_const_nhds

/-- Dot-notation alias for `eq_zero_of_isZAlmostAutomorphic_of_tendsto_zero`. -/
theorem IsZAlmostAutomorphic.eq_zero_of_tendsto_atTop {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IsZAlmostAutomorphic g) (htend : Tendsto g atTop (𝓝 0)) : g = 0 :=
  eq_zero_of_isZAlmostAutomorphic_of_tendsto_zero hg htend

end ZeroLimitRigidity

/-! ### Half-Line Piecewise Continuous and Vanishing Spaces -/

section HalfLineSpaces

/-- A function `f : ℝ → E` belongs to `PC_ℤ(ℝ⁺; E)` if it is continuous on every half-open unit
interval `[n, n + 1)` (`n : ℕ`) and admits a finite left-hand limit at every positive integer
`n ≥ 1`. -/
def IsPiecewiseContinuousZNonneg {E : Type*} [TopologicalSpace E] (f : ℝ → E) : Prop :=
  (∀ n : ℕ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)

/-- Definitional unfolding of `IsPiecewiseContinuousZNonneg`. -/
theorem isPiecewiseContinuousZNonneg_def {E : Type*} [TopologicalSpace E] (f : ℝ → E) :
    IsPiecewiseContinuousZNonneg f =
      ((∀ n : ℕ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l)) := by rfl

/-- Characterization of `IsPiecewiseContinuousZNonneg`. -/
@[simp, grind =]
theorem isPiecewiseContinuousZNonneg_iff {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    IsPiecewiseContinuousZNonneg f ↔
      (∀ n : ℕ, ContinuousOn f (Ico (n : ℝ) ((n : ℝ) + 1))) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ l : E, Tendsto f (𝓝[<] (n : ℝ)) (𝓝 l) := by rfl

/-- Every function in `PC_ℤ(ℝ; E)` belongs to `PC_ℤ(ℝ⁺; E)`. -/
theorem IsPiecewiseContinuousZ.isPiecewiseContinuousZNonneg {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZ f) : IsPiecewiseContinuousZNonneg f :=
  isPiecewiseContinuousZNonneg_iff.mpr
    ⟨fun n ↦ by simpa using (isPiecewiseContinuousZ_iff.mp hf).1 (n : ℤ),
     fun n _ ↦ by simpa using (isPiecewiseContinuousZ_iff.mp hf).2 (n : ℤ)⟩

/-- Every function continuous on `[0, ∞)` belongs to `PC_ℤ(ℝ⁺; E)`. -/
theorem isPiecewiseContinuousZNonneg_of_continuousOn {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) : IsPiecewiseContinuousZNonneg f := by
  refine isPiecewiseContinuousZNonneg_iff.mpr
    ⟨fun n ↦ hf.mono fun _ hx ↦ (Nat.cast_nonneg n).trans hx.1, fun n hn ↦ ⟨f n, ?_⟩⟩
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hcat : ContinuousAt f (n : ℝ) :=
    hf.continuousAt (Filter.mem_of_superset (Ioi_mem_nhds hpos) Ioi_subset_Ici_self)
  exact hcat.tendsto.mono_left nhdsWithin_le_nhds

/-- Constant functions belong to `PC_ℤ(ℝ⁺; E)`. -/
theorem isPiecewiseContinuousZNonneg_const {E : Type*} [TopologicalSpace E] (c : E) :
    IsPiecewiseContinuousZNonneg (fun _ : ℝ ↦ c) :=
  isPiecewiseContinuousZNonneg_of_continuousOn continuousOn_const

/-- Extending `f ∈ PC_ℤ(ℝ⁺; E)` by `0` on `(-∞, 0)` yields a function in `PC_ℤ(ℝ; E)`. -/
private noncomputable def extendZeroNonneg {E : Type*} [Zero E] (f : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then f t else 0

private lemma isPiecewiseContinuousZ_extendZeroNonneg {E : Type*} [TopologicalSpace E] [Zero E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) :
    IsPiecewiseContinuousZ (extendZeroNonneg f) := by
  rw [isPiecewiseContinuousZ_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain hm | hm := le_or_gt (0 : ℤ) m
    · have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
      rw [← hm_eq, Int.cast_natCast]
      exact ((isPiecewiseContinuousZNonneg_iff.mp hf).1 m.toNat).congr fun t ht ↦ by
        simp [extendZeroNonneg, (Nat.cast_nonneg m.toNat).trans ht.1]
    · refine continuousOn_const (c := (0 : E)).congr fun t ht ↦ ?_
      have ht0 : ¬(0 ≤ t) := by
        have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hm
        linarith [ht.2]
      simp [extendZeroNonneg, ht0]
  · obtain hm | hm := le_or_gt (1 : ℤ) m
    · have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hn1 : 1 ≤ m.toNat := by omega
      obtain ⟨l, hl⟩ := (isPiecewiseContinuousZNonneg_iff.mp hf).2 m.toNat hn1
      rw [← hm_eq, Int.cast_natCast]
      refine ⟨l, hl.congr' ?_⟩
      have hpos : (0 : ℝ) < (m.toNat : ℝ) := Nat.cast_pos.mpr (by omega)
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      simp [extendZeroNonneg, ht.1.le]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ico_mem_nhdsLT (by linarith : (m : ℝ) - 1 < (m : ℝ))] with t ht
      have ht0 : ¬(0 ≤ t) := by
        have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        linarith [ht.2]
      simp [extendZeroNonneg, ht0]

/-- Congruence for `IsPiecewiseContinuousZNonneg` on `[0, ∞)`. -/
theorem IsPiecewiseContinuousZNonneg.congr {E : Type*} [TopologicalSpace E] {f g : ℝ → E}
    (hf : IsPiecewiseContinuousZNonneg f) (hfg : ∀ t : ℝ, 0 ≤ t → f t = g t) :
    IsPiecewiseContinuousZNonneg g := by
  rw [isPiecewiseContinuousZNonneg_iff] at hf ⊢
  refine ⟨fun n ↦ (hf.1 n).congr fun t ht ↦ (hfg t ((Nat.cast_nonneg n).trans ht.1)).symm,
    fun n hn ↦ let ⟨l, hl⟩ := hf.2 n hn; ⟨l, hl.congr' ?_⟩⟩
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
  exact hfg t ht.1.le

theorem IsPiecewiseContinuousZNonneg.add {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) (hg : IsPiecewiseContinuousZNonneg g) :
    IsPiecewiseContinuousZNonneg (f + g) :=
  isPiecewiseContinuousZNonneg_iff.mpr ⟨fun n ↦ (hf.1 n).add (hg.1 n),
    fun n hn ↦ let ⟨lf, hlf⟩ := hf.2 n hn; let ⟨lg, hlg⟩ := hg.2 n hn; ⟨lf + lg, hlf.add hlg⟩⟩

theorem IsPiecewiseContinuousZNonneg.neg {E : Type*} [TopologicalSpace E] [Neg E] [ContinuousNeg E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) : IsPiecewiseContinuousZNonneg (-f) :=
  isPiecewiseContinuousZNonneg_iff.mpr
    ⟨fun n ↦ (hf.1 n).neg, fun n hn ↦ let ⟨lf, hlf⟩ := hf.2 n hn; ⟨-lf, hlf.neg⟩⟩

theorem IsPiecewiseContinuousZNonneg.sub {E : Type*} [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) (hg : IsPiecewiseContinuousZNonneg g) :
    IsPiecewiseContinuousZNonneg (f - g) :=
  isPiecewiseContinuousZNonneg_iff.mpr ⟨fun n ↦ (hf.1 n).sub (hg.1 n),
    fun n hn ↦ let ⟨lf, hlf⟩ := hf.2 n hn; let ⟨lg, hlg⟩ := hg.2 n hn; ⟨lf - lg, hlf.sub hlg⟩⟩

theorem IsPiecewiseContinuousZNonneg.smul {𝕜 E : Type*} [TopologicalSpace E] [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (c : 𝕜) {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) :
    IsPiecewiseContinuousZNonneg (c • f) :=
  isPiecewiseContinuousZNonneg_iff.mpr ⟨fun n ↦ (hf.1 n).const_smul c,
    fun n hn ↦ let ⟨lf, hlf⟩ := hf.2 n hn; ⟨c • lf, hlf.const_smul c⟩⟩

theorem IsPiecewiseContinuousZNonneg.mul {E : Type*} [TopologicalSpace E] [Mul E] [ContinuousMul E]
    {f g : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) (hg : IsPiecewiseContinuousZNonneg g) :
    IsPiecewiseContinuousZNonneg (f * g) :=
  isPiecewiseContinuousZNonneg_iff.mpr ⟨fun n ↦ (hf.1 n).mul (hg.1 n),
    fun n hn ↦ let ⟨lf, hlf⟩ := hf.2 n hn; let ⟨lg, hlg⟩ := hg.2 n hn; ⟨lf * lg, hlf.mul hlg⟩⟩

/-- A function `h : ℝ → E` belongs to `ℤC₀(ℝ⁺; E)` if `h ∈ PC_ℤ(ℝ⁺; E)` and `h t → 0` as
`t → +∞`. -/
def IsVanishingPCZ {E : Type*} [NormedAddCommGroup E] (h : ℝ → E) : Prop :=
  IsPiecewiseContinuousZNonneg h ∧ Tendsto h atTop (𝓝 0)

/-- Definitional unfolding of `IsVanishingPCZ`. -/
theorem isVanishingPCZ_def {E : Type*} [NormedAddCommGroup E] (h : ℝ → E) :
    IsVanishingPCZ h = (IsPiecewiseContinuousZNonneg h ∧ Tendsto h atTop (𝓝 0)) := by rfl

/-- Characterization of `IsVanishingPCZ`. -/
@[simp, grind =]
theorem isVanishingPCZ_iff {E : Type*} [NormedAddCommGroup E] {h : ℝ → E} :
    IsVanishingPCZ h ↔ IsPiecewiseContinuousZNonneg h ∧ Tendsto h atTop (𝓝 0) := by rfl

theorem IsVanishingPCZ.isPiecewiseContinuousZNonneg {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → E} (hh : IsVanishingPCZ h) : IsPiecewiseContinuousZNonneg h :=
  (isVanishingPCZ_iff.mp hh).1

theorem IsVanishingPCZ.tendsto_atTop {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsVanishingPCZ h) : Tendsto h atTop (𝓝 0) :=
  (isVanishingPCZ_iff.mp hh).2

/-- The zero function belongs to `ℤC₀(ℝ⁺; E)`. -/
theorem isVanishingPCZ_zero {E : Type*} [NormedAddCommGroup E] :
    IsVanishingPCZ (fun _ : ℝ ↦ (0 : E)) :=
  ⟨isPiecewiseContinuousZNonneg_const 0, tendsto_const_nhds⟩

/-- Every continuous vanishing function `h ∈ C₀(ℝ⁺; E)` belongs to `ℤC₀(ℝ⁺; E)`. -/
theorem isVanishingPCZ_of_isVanishingAtTop {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsVanishingAtTop h) : IsVanishingPCZ h := by
  rw [isVanishingAtTop_iff] at hh
  exact ⟨isPiecewiseContinuousZNonneg_of_continuousOn hh.1, hh.2⟩

theorem IsVanishingPCZ.add {E : Type*} [NormedAddCommGroup E] {h₁ h₂ : ℝ → E}
    (hh₁ : IsVanishingPCZ h₁) (hh₂ : IsVanishingPCZ h₂) : IsVanishingPCZ (h₁ + h₂) :=
  ⟨hh₁.1.add hh₂.1, by
    change Tendsto (fun t ↦ h₁ t + h₂ t) atTop (𝓝 0); simpa using hh₁.2.add hh₂.2⟩

theorem IsVanishingPCZ.neg {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsVanishingPCZ h) : IsVanishingPCZ (-h) :=
  ⟨hh.1.neg, by change Tendsto (fun t ↦ -h t) atTop (𝓝 0); simpa using hh.2.neg⟩

theorem IsVanishingPCZ.sub {E : Type*} [NormedAddCommGroup E] {h₁ h₂ : ℝ → E}
    (hh₁ : IsVanishingPCZ h₁) (hh₂ : IsVanishingPCZ h₂) : IsVanishingPCZ (h₁ - h₂) :=
  ⟨hh₁.1.sub hh₂.1, by
    change Tendsto (fun t ↦ h₁ t - h₂ t) atTop (𝓝 0); simpa using hh₁.2.sub hh₂.2⟩

private lemma IsPiecewiseContinuousZNonneg.const_smul {α E : Type*} [TopologicalSpace E]
    [SMul α E] [ContinuousConstSMul α E] (c : α) {h : ℝ → E}
    (hh : IsPiecewiseContinuousZNonneg h) : IsPiecewiseContinuousZNonneg (c • h) :=
  isPiecewiseContinuousZNonneg_iff.mpr
    ⟨fun m ↦ ((isPiecewiseContinuousZNonneg_iff.mp hh).1 m).const_smul c,
     fun m hm ↦ let ⟨l, hl⟩ := (isPiecewiseContinuousZNonneg_iff.mp hh).2 m hm
       ⟨c • l, hl.const_smul c⟩⟩

theorem IsVanishingPCZ.smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) {h : ℝ → E} (hh : IsVanishingPCZ h) : IsVanishingPCZ (c • h) :=
  ⟨hh.1.smul c, by change Tendsto (fun t ↦ c • h t) atTop (𝓝 0); simpa using hh.2.const_smul c⟩

theorem IsVanishingPCZ.nsmul {E : Type*} [NormedAddCommGroup E] (n : ℕ) {h : ℝ → E}
    (hh : IsVanishingPCZ h) : IsVanishingPCZ (n • h) :=
  ⟨hh.1.const_smul n, by
    change Tendsto (fun t ↦ n • h t) atTop (𝓝 0); simpa using hh.2.const_smul n⟩

theorem IsVanishingPCZ.zsmul {E : Type*} [NormedAddCommGroup E] (n : ℤ) {h : ℝ → E}
    (hh : IsVanishingPCZ h) : IsVanishingPCZ (n • h) :=
  ⟨hh.1.const_smul n, by
    change Tendsto (fun t ↦ n • h t) atTop (𝓝 0); simpa using hh.2.const_smul n⟩

private lemma exists_norm_le_Ico_nat {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsPiecewiseContinuousZNonneg h) :
    ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → t < (N : ℝ) → ‖h t‖ ≤ M
  | 0 => ⟨0, le_rfl, fun _ ht0 htN ↦ by simp at htN; linarith⟩
  | N + 1 => by
    obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_le_Ico_nat hh N
    have hcont :=
      continuousOn_piecewiseExtension (isPiecewiseContinuousZ_extendZeroNonneg hh) (N : ℤ)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_Icc.image_of_continuousOn hcont).isBounded
    refine ⟨max M₁ (max M₂ 0), le_trans hM₁0 (le_max_left _ _), fun t ht0 htN ↦ ?_⟩
    by_cases ht_lt : t < (N : ℝ)
    · exact (hM₁ t ht0 ht_lt).trans (le_max_left _ _)
    · have ht_ge : (N : ℝ) ≤ t := not_lt.mp ht_lt
      have ht_lt1 : t < ((N : ℤ) : ℝ) + 1 := by push_cast at htN ⊢; exact htN
      have heq : h t = piecewiseExtension (extendZeroNonneg h) (N : ℤ) t := by
        rw [piecewiseExtension_apply_of_ne ht_lt1.ne]
        simp [extendZeroNonneg, ht0]
      rw [heq]
      have hmem : piecewiseExtension (extendZeroNonneg h) (N : ℤ) t ∈
          piecewiseExtension (extendZeroNonneg h) (N : ℤ) ''
            Icc ((N : ℤ) : ℝ) (((N : ℤ) : ℝ) + 1) :=
        ⟨t, ⟨by exact_mod_cast ht_ge, ht_lt1.le⟩, rfl⟩
      exact ((hM₂ _ hmem).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- Every function `h ∈ ℤC₀(ℝ⁺; E)` is norm-bounded on `[0, ∞)`. -/
theorem IsVanishingPCZ.exists_norm_le_nonneg {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsVanishingPCZ h) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖h t‖ ≤ M := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hh.2 1 one_pos)
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_Ico_nat hh.1 N
  refine ⟨max M 1, le_trans hM0 (le_max_left _ _), fun t ht0 ↦ ?_⟩
  by_cases htN : t < (N : ℝ)
  · exact (hM t ht0 htN).trans (le_max_left _ _)
  · have h1 : dist (h t) 0 < 1 := hT t (hN.trans (not_lt.mp htN))
    rw [dist_zero_right] at h1
    exact h1.le.trans (le_max_right _ _)

/-- Every function `h ∈ ℤC₀(ℝ⁺; E)` has bounded image on `[0, ∞)`. -/
theorem IsVanishingPCZ.isBounded_image_nonneg {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hh : IsVanishingPCZ h) : Bornology.IsBounded (h '' Set.Ici 0) :=
  let ⟨M, _, hM⟩ := hh.exists_norm_le_nonneg
  isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hM t ht⟩

/-- Left multiplication by a function bounded on `[0, ∞)` preserves `ℤC₀(ℝ⁺; R)`. -/
theorem IsVanishingPCZ.bdd_mul {R : Type*} [NonUnitalNormedRing R] {g h : ℝ → R}
    (hg : IsPiecewiseContinuousZNonneg g) (hg_bdd : Bornology.IsBounded (g '' Set.Ici 0))
    (hh : IsVanishingPCZ h) : IsVanishingPCZ (g * h) := by
  refine ⟨hg.mul hh.1, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hg_bdd
  let M' := max M 0
  have hnorm : ∀ᶠ t : ℝ in atTop, ‖g t * h t‖ ≤ M' * ‖h t‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hM _ ⟨t, ht, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
  have hlim : Tendsto (fun t : ℝ ↦ M' * ‖h t‖) atTop (𝓝 (M' * 0)) :=
    tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hh.2)
  rw [mul_zero] at hlim
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm hlim

/-- Right multiplication by a function bounded on `[0, ∞)` preserves `ℤC₀(ℝ⁺; R)`. -/
theorem IsVanishingPCZ.mul_bdd {R : Type*} [NonUnitalNormedRing R] {h g : ℝ → R}
    (hh : IsVanishingPCZ h) (hg : IsPiecewiseContinuousZNonneg g)
    (hg_bdd : Bornology.IsBounded (g '' Set.Ici 0)) : IsVanishingPCZ (h * g) := by
  refine ⟨hh.1.mul hg, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hg_bdd
  let M' := max M 0
  have hnorm : ∀ᶠ t : ℝ in atTop, ‖h t * g t‖ ≤ ‖h t‖ * M' := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((hM _ ⟨t, ht, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))
  have hlim : Tendsto (fun t : ℝ ↦ ‖h t‖ * M') atTop (𝓝 (0 * M')) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hh.2).mul_const M'
  rw [zero_mul] at hlim
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm hlim

/-- Product of two `ℤC₀(ℝ⁺; R)` functions belongs to `ℤC₀(ℝ⁺; R)`. -/
theorem IsVanishingPCZ.mul {R : Type*} [NonUnitalNormedRing R] {h₁ h₂ : ℝ → R}
    (hh₁ : IsVanishingPCZ h₁) (hh₂ : IsVanishingPCZ h₂) : IsVanishingPCZ (h₁ * h₂) :=
  hh₁.mul_bdd hh₂.1 hh₂.isBounded_image_nonneg

end HalfLineSpaces

/-! ### Asymptotically $\mathbb{Z}$-Almost Automorphic Predicates and Structural Theory -/

section AsymptoticallyZAAPredicates

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : ℝ → E` is **asymptotically `ℤ`-almost automorphic** (`ℤAAA(ℝ⁺; E)`) if on
`[0, ∞)` it decomposes as `f t = g t + h t` with `g ∈ ℤAA(ℝ; E)` and `h ∈ ℤC₀(ℝ⁺; E)`. -/
def IsAsymptoticallyZAlmostAutomorphic (f : ℝ → E) : Prop :=
  ∃ g h : ℝ → E, IsZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧ ∀ t ≥ 0, f t = g t + h t

/-- Definitional unfolding of `IsAsymptoticallyZAlmostAutomorphic`. -/
theorem isAsymptoticallyZAlmostAutomorphic_def (f : ℝ → E) :
    IsAsymptoticallyZAlmostAutomorphic f =
      (∃ g h : ℝ → E, IsZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧ ∀ t ≥ 0, f t = g t + h t) := by
  rfl

/-- Characterization of `IsAsymptoticallyZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isAsymptoticallyZAlmostAutomorphic_iff {f : ℝ → E} :
    IsAsymptoticallyZAlmostAutomorphic f ↔
      ∃ g h : ℝ → E, IsZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧ ∀ t ≥ 0, f t = g t + h t := by
  rfl

/-- A function `f : ℝ → E` is **bounded asymptotically `ℤ`-almost automorphic** if on `[0, ∞)` it
decomposes as `f t = g t + h t` with `g ∈ ℤAA(ℝ; E) ∩ B(ℝ; E)` and `h ∈ ℤC₀(ℝ⁺; E)`. -/
def IsBoundedAsymptoticallyZAlmostAutomorphic (f : ℝ → E) : Prop :=
  ∃ g h : ℝ → E, IsBoundedZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧ ∀ t ≥ 0, f t = g t + h t

/-- Definitional unfolding of `IsBoundedAsymptoticallyZAlmostAutomorphic`. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_def (f : ℝ → E) :
    IsBoundedAsymptoticallyZAlmostAutomorphic f =
      (∃ g h : ℝ → E, IsBoundedZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧
        ∀ t ≥ 0, f t = g t + h t) := by rfl

/-- Characterization of `IsBoundedAsymptoticallyZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isBoundedAsymptoticallyZAlmostAutomorphic_iff {f : ℝ → E} :
    IsBoundedAsymptoticallyZAlmostAutomorphic f ↔
      ∃ g h : ℝ → E, IsBoundedZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧
        ∀ t ≥ 0, f t = g t + h t := by rfl

theorem IsBoundedAsymptoticallyZAlmostAutomorphic.isAsymptoticallyZAlmostAutomorphic {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) : IsAsymptoticallyZAlmostAutomorphic f :=
  let ⟨g, h, hg, hh, hfg⟩ := hf; ⟨g, h, hg.isZAlmostAutomorphic, hh, hfg⟩

theorem IsZAlmostAutomorphic.isAsymptoticallyZAlmostAutomorphic {g : ℝ → E}
    (hg : IsZAlmostAutomorphic g) : IsAsymptoticallyZAlmostAutomorphic g :=
  ⟨g, 0, hg, isVanishingPCZ_zero, fun _ _ ↦ by simp⟩

theorem IsBoundedZAlmostAutomorphic.isBoundedAsymptoticallyZAlmostAutomorphic {g : ℝ → E}
    (hg : IsBoundedZAlmostAutomorphic g) : IsBoundedAsymptoticallyZAlmostAutomorphic g :=
  ⟨g, 0, hg, isVanishingPCZ_zero, fun _ _ ↦ by simp⟩

theorem IsVanishingPCZ.isBoundedAsymptoticallyZAlmostAutomorphic {h : ℝ → E}
    (hh : IsVanishingPCZ h) : IsBoundedAsymptoticallyZAlmostAutomorphic h :=
  ⟨0, h, isBoundedZAlmostAutomorphic_const 0, hh, fun _ _ ↦ by simp⟩

theorem isBoundedAsymptoticallyZAlmostAutomorphic_const (c : E) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  (isBoundedZAlmostAutomorphic_const c).isBoundedAsymptoticallyZAlmostAutomorphic

theorem isAsymptoticallyZAlmostAutomorphic_const (c : E) :
    IsAsymptoticallyZAlmostAutomorphic (fun _ : ℝ ↦ c) :=
  (isBoundedAsymptoticallyZAlmostAutomorphic_const c).isAsymptoticallyZAlmostAutomorphic

theorem IsAsymptoticallyAlmostAutomorphic.isBoundedAsymptoticallyZAlmostAutomorphic {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) : IsBoundedAsymptoticallyZAlmostAutomorphic f := by
  rw [isAsymptoticallyAlmostAutomorphic_iff] at hf
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  exact ⟨g, h, isBoundedZAlmostAutomorphic_of_isAlmostAutomorphic hg,
    isVanishingPCZ_of_isVanishingAtTop hh, hfg⟩

theorem IsBoundedAsymptoticallyZAlmostAutomorphic.exists_norm_le_nonneg {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := by
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  obtain ⟨Mh, hMh0, hMh⟩ := hh.exists_norm_le_nonneg
  refine ⟨max Mg 0 + Mh, add_nonneg (le_max_right Mg 0) hMh0, fun t ht ↦ ?_⟩
  rw [hfg t ht]
  exact (norm_add_le _ _).trans (add_le_add ((hMg _ ⟨t, rfl⟩).trans (le_max_left Mg 0)) (hMh t ht))

theorem IsBoundedAsymptoticallyZAlmostAutomorphic.isBounded_image_nonneg {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) : Bornology.IsBounded (f '' Set.Ici 0) :=
  let ⟨M, _, hM⟩ := hf.exists_norm_le_nonneg
  isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hM t ht⟩

/-- **Theorem `PropiZAA(1)`**: uniqueness of the direct-sum decomposition
`ℤAAA(ℝ⁺; E) = ℤAA(ℝ; E) ⊕ ℤC₀(ℝ⁺; E)` — the `ℤAA(ℝ; E)` components agree on all of `ℝ` and
the `ℤC₀(ℝ⁺; E)` components agree on `[0, ∞)`. -/
theorem unique_decomp_of_isAsymptoticallyZAlmostAutomorphic {g₁ g₂ h₁ h₂ : ℝ → E}
    (hg₁ : IsZAlmostAutomorphic g₁) (hg₂ : IsZAlmostAutomorphic g₂)
    (hh₁ : IsVanishingPCZ h₁) (hh₂ : IsVanishingPCZ h₂)
    (heq : ∀ t : ℝ, 0 ≤ t → g₁ t + h₁ t = g₂ t + h₂ t) :
    g₁ = g₂ ∧ ∀ t : ℝ, 0 ≤ t → h₁ t = h₂ t := by
  have hdiff : Tendsto (g₁ - g₂) atTop (𝓝 0) :=
    (by simpa using hh₂.2.sub hh₁.2 : Tendsto (fun t ↦ h₂ t - h₁ t) atTop (𝓝 0)).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (h₂ t), heq t ht, add_comm (g₂ t)])
  have hg : g₁ = g₂ :=
    sub_eq_zero.mp (eq_zero_of_isZAlmostAutomorphic_of_tendsto_zero (hg₁.sub hg₂) hdiff)
  exact ⟨hg, fun t ht ↦ add_left_cancel (hg ▸ heq t ht)⟩

/-- Unique existence of the `ℤAA(ℝ; E)` component in the decomposition of `f ∈ ℤAAA(ℝ⁺; E)`. -/
theorem existsUnique_decomp_of_isAsymptoticallyZAlmostAutomorphic {f : ℝ → E}
    (hf : IsAsymptoticallyZAlmostAutomorphic f) : ∃! g : ℝ → E,
      IsZAlmostAutomorphic g ∧ ∃ h : ℝ → E, IsVanishingPCZ h ∧ ∀ t ≥ 0, f t = g t + h t :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨g, ⟨hg, h, hh, hfg⟩, fun _ ⟨hg', _, hh', hfg'⟩ ↦
    (unique_decomp_of_isAsymptoticallyZAlmostAutomorphic hg' hg hh' hh
      fun t ht ↦ by rw [← hfg' t ht, hfg t ht]).1⟩

/-- **Theorem `PropiZAA(2)`**: the range of the `ℤ`-almost automorphic component `g` over `ℝ` is
contained in the closure of `f([0, ∞))`. -/
theorem range_subset_closure_nonneg_of_isAsymptoticallyZAlmostAutomorphic {f g h : ℝ → E}
    (hg : IsZAlmostAutomorphic g) (hh : IsVanishingPCZ h) (hfg : ∀ t ≥ 0, f t = g t + h t) :
    Set.range g ⊆ closure (f '' Set.Ici 0) := by
  rintro _ ⟨t₀, rfl⟩
  obtain ⟨φ, hφ, gtilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hg).2 (fun n : ℕ ↦ (n : ℤ))
  refine isClosed_closure.mem_of_tendsto (hlim t₀).2 (Filter.Eventually.of_forall fun k ↦ ?_)
  have hshift : Tendsto (fun m : ℕ ↦ (t₀ - ((φ k : ℤ) : ℝ)) + ((φ m : ℤ) : ℝ)) atTop atTop := by
    simpa only [Int.cast_natCast, Function.comp_def] using
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hsum : Tendsto
      (fun m : ℕ ↦ g ((t₀ - ((φ k : ℤ) : ℝ)) + ((φ m : ℤ) : ℝ)) +
        h ((t₀ - ((φ k : ℤ) : ℝ)) + ((φ m : ℤ) : ℝ)))
      atTop (𝓝 (gtilde (t₀ - ((φ k : ℤ) : ℝ)))) := by
    simpa using (hlim (t₀ - ((φ k : ℤ) : ℝ))).1.add (hh.2.comp hshift)
  refine mem_closure_of_tendsto
    (hsum.congr' (by filter_upwards [hshift.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
                     exact (hfg _ hm).symm)) ?_
  filter_upwards [hshift.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
  exact ⟨_, hm, rfl⟩

/-- A function in `ℤAAA(ℝ⁺; E)` is bounded on `[0, ∞)` if and only if its `ℤAA(ℝ; E)` component is
bounded on `ℝ`. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_iff_and_isBounded {f : ℝ → E} :
    IsBoundedAsymptoticallyZAlmostAutomorphic f ↔
      IsAsymptoticallyZAlmostAutomorphic f ∧ Bornology.IsBounded (f '' Set.Ici 0) := by
  refine ⟨fun hf ↦ ⟨hf.isAsymptoticallyZAlmostAutomorphic, hf.isBounded_image_nonneg⟩,
    fun ⟨⟨g, h, hg, hh, hfg⟩, hbdd⟩ ↦ ⟨g, h, isBoundedZAlmostAutomorphic_iff.mpr ⟨hg, ?_⟩, hh, hfg⟩⟩
  exact hbdd.closure.subset
    (range_subset_closure_nonneg_of_isAsymptoticallyZAlmostAutomorphic hg hh hfg)

/-- **Theorem `PropiZAA(3)`**: if `f : ℝ → E` is asymptotically almost automorphic, then
`t ↦ f (⌊t⌋ : ℝ)` is bounded asymptotically `ℤ`-almost automorphic. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_comp_floor_of_aaa {f : ℝ → E}
    (hf : IsAsymptoticallyAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (fun t : ℝ ↦ f (⌊t⌋ : ℝ)) := by
  rw [isAsymptoticallyAlmostAutomorphic_iff] at hf
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  rw [isVanishingAtTop_iff] at hh
  refine ⟨fun t : ℝ ↦ g (⌊t⌋ : ℝ), fun t : ℝ ↦ h (⌊t⌋ : ℝ),
    isBoundedZAlmostAutomorphic_comp_floor_of_isAlmostAutomorphic hg, ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · refine isPiecewiseContinuousZNonneg_iff.mpr
      ⟨fun n ↦ (continuousOn_const (c := h (n : ℝ))).congr fun t ht ↦ ?_,
       fun n hn ↦ ⟨h ((n : ℝ) - 1), tendsto_const_nhds.congr' ?_⟩⟩
    · have hfl : ⌊t⌋ = (n : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1, by push_cast; exact ht.2⟩
      rw [hfl, Int.cast_natCast]
    · filter_upwards [Ico_mem_nhdsLT (by linarith : (n : ℝ) - 1 < (n : ℝ))] with t ht
      have hfl : ⌊t⌋ = (n : ℤ) - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact ht.1, by push_cast; linarith [ht.2]⟩
      rw [hfl, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  · have hfl_top : Tendsto (fun t : ℝ ↦ (⌊t⌋ : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ (Int.sub_one_lt_floor t).le)
        (tendsto_id.atTop_add tendsto_const_nhds)
    exact hh.2.comp hfl_top
  · have hfl0 : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht
    exact hfg (⌊t⌋ : ℝ) hfl0

/-- **Theorem `PropiZAA(4)`**: if `f = g + h` on `[0, ∞)` with `g ∈ ℤAA(ℝ; E)` and
`h ∈ ℤC₀(ℝ⁺; E)`, and `f` is uniformly continuous on `[0, ∞)`, then `g` is uniformly continuous
on `ℝ`. -/
theorem uniformContinuous_fst_of_isAsymptoticallyZAlmostAutomorphic {f g h : ℝ → E}
    (hg : IsZAlmostAutomorphic g) (hh : IsVanishingPCZ h) (hfg : ∀ t ≥ 0, f t = g t + h t)
    (huc : UniformContinuousOn f (Set.Ici 0)) :
    UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 6) (by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hh.2 (ε / 6) (by positivity))
  refine ⟨δ, hδ, fun t₁ t₂ ht ↦ ?_⟩
  obtain ⟨φ, hφ, gtilde, hlim⟩ := (isZAlmostAutomorphic_iff.mp hg).2 (fun n : ℕ ↦ (n : ℤ))
  have hφ_top : Tendsto (fun n : ℕ ↦ ((φ n : ℤ) : ℝ)) atTop atTop := by
    simpa only [Int.cast_natCast, Function.comp_def] using
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hgtilde_dist : ∀ u₁ u₂ : ℝ, dist u₁ u₂ < δ → dist (gtilde u₁) (gtilde u₂) ≤ ε / 2 := by
    intro u₁ u₂ hu
    have hev1 : ∀ᶠ n : ℕ in atTop, max 0 T ≤ u₁ + ((φ n : ℤ) : ℝ) :=
      (tendsto_const_nhds.add_atTop hφ_top).eventually (eventually_ge_atTop (max 0 T))
    have hev2 : ∀ᶠ n : ℕ in atTop, max 0 T ≤ u₂ + ((φ n : ℤ) : ℝ) :=
      (tendsto_const_nhds.add_atTop hφ_top).eventually (eventually_ge_atTop (max 0 T))
    refine le_of_tendsto ((hlim u₁).1.dist (hlim u₂).1) ?_
    filter_upwards [hev1, hev2] with n hn1 hn2
    let x₁ := u₁ + ((φ n : ℤ) : ℝ)
    let x₂ := u₂ + ((φ n : ℤ) : ℝ)
    have hx₁0 : 0 ≤ x₁ := (le_max_left 0 T).trans hn1
    have hx₂0 : 0 ≤ x₂ := (le_max_left 0 T).trans hn2
    have hdist_x : dist x₁ x₂ < δ := by
      simpa [x₁, x₂, Real.dist_eq] using hu
    have hf_lt : dist (f x₁) (f x₂) < ε / 6 := hδf x₁ hx₁0 x₂ hx₂0 hdist_x
    have hh₁_lt : ‖h x₁‖ < ε / 6 := by
      simpa [dist_zero_right] using hT x₁ ((le_max_right 0 T).trans hn1)
    have hh₂_lt : ‖h x₂‖ < ε / 6 := by
      simpa [dist_zero_right] using hT x₂ ((le_max_right 0 T).trans hn2)
    have hsub : g x₁ - g x₂ = (f x₁ - f x₂) - h x₁ + h x₂ := by
      rw [hfg x₁ hx₁0, hfg x₂ hx₂0]; abel
    rw [dist_eq_norm, hsub]
    calc ‖(f x₁ - f x₂) - h x₁ + h x₂‖
        ≤ ‖(f x₁ - f x₂) - h x₁‖ + ‖h x₂‖ := norm_add_le _ _
      _ ≤ (‖f x₁ - f x₂‖ + ‖h x₁‖) + ‖h x₂‖ := by gcongr; exact norm_sub_le _ _
      _ = dist (f x₁) (f x₂) + ‖h x₁‖ + ‖h x₂‖ := by rw [dist_eq_norm]
      _ ≤ ε / 6 + ε / 6 + ε / 6 := by linarith
      _ = ε / 2 := by ring
  have hg_le : dist (g t₁) (g t₂) ≤ ε / 2 :=
    le_of_tendsto ((hlim t₁).2.dist (hlim t₂).2) (Filter.Eventually.of_forall fun n ↦
      hgtilde_dist (t₁ - ((φ n : ℤ) : ℝ)) (t₂ - ((φ n : ℤ) : ℝ)) (by
        simpa [Real.dist_eq] using ht))
  exact hg_le.trans_lt (half_lt_self hε)

/-- **Theorem `PropiZAA(5)`**: if `f ∈ ℤAAA(ℝ⁺; E)` is uniformly continuous on `[0, ∞)`, then `f` is
asymptotically compact almost automorphic (`KAAA(ℝ⁺; E)`). -/
theorem isAsymptoticallyCompactAlmostAutomorphic_of_isAsymptoticallyZAlmostAutomorphic
    {f : ℝ → E} (hf : IsAsymptoticallyZAlmostAutomorphic f)
    (huc : UniformContinuousOn f (Set.Ici 0)) :
    IsAsymptoticallyCompactAlmostAutomorphic f := by
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  have huc_g : UniformContinuous g :=
    uniformContinuous_fst_of_isAsymptoticallyZAlmostAutomorphic hg hh hfg huc
  have hg_kaa : IsCompactAlmostAutomorphic g :=
    isCompactAlmostAutomorphic_iff_isZAlmostAutomorphic_and_uniformContinuous.mpr ⟨hg, huc_g⟩
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    (huc.continuousOn.sub huc_g.continuous.continuousOn).congr fun t ht ↦ by
      rw [Pi.sub_apply, hfg t ht, add_sub_cancel_left]
  exact isAsymptoticallyCompactAlmostAutomorphic_iff.mpr
    ⟨g, h, hg_kaa, isVanishingAtTop_iff.mpr ⟨hh_cont, hh.2⟩, hfg⟩

/-- **Theorem `PropiZAA(6)` (norm estimate)**: for `f = g + h` on `[0, ∞)` with
`g ∈ ℤAA(ℝ; E) ∩ B(ℝ; E)` and `h ∈ ℤC₀(ℝ⁺; E)`, we have
`‖g‖_∞ + ‖h‖_∞ ≤ 3 ‖f‖_∞`. -/
theorem iSup_norm_decomposition_bounds_zaaa {f g h : ℝ → E}
    (hg : IsBoundedZAlmostAutomorphic g) (hh : IsVanishingPCZ h)
    (hfg : ∀ t ≥ 0, f t = g t + h t) :
    (⨆ t : ℝ, ‖g t‖) ≤ (⨆ t : Set.Ici (0 : ℝ), ‖f t.1‖) ∧
      (⨆ t : Set.Ici (0 : ℝ), ‖h t.1‖) ≤ 2 * (⨆ t : Set.Ici (0 : ℝ), ‖f t.1‖) ∧
      (⨆ t : ℝ, ‖g t‖) + (⨆ t : Set.Ici (0 : ℝ), ‖h t.1‖) ≤
        3 * (⨆ t : Set.Ici (0 : ℝ), ‖f t.1‖) := by
  have hf : IsBoundedAsymptoticallyZAlmostAutomorphic f := ⟨g, h, hg, hh, hfg⟩
  have hf_bdd : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ ‖f t.1‖) := by
    obtain ⟨M, _, hM⟩ := hf.exists_norm_le_nonneg
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t.1 t.2⟩
  let M := ⨆ t : Set.Ici (0 : ℝ), ‖f t.1‖
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (le_ciSup hf_bdd ⟨0, le_rfl⟩)
  have him : f '' Set.Ici 0 ⊆ Metric.closedBall (0 : E) M := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_ciSup hf_bdd ⟨t, ht⟩
  have hsub := range_subset_closure_nonneg_of_isAsymptoticallyZAlmostAutomorphic
    hg.isZAlmostAutomorphic hh hfg
  have h1 : (⨆ t : ℝ, ‖g t‖) ≤ M := ciSup_le fun t ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      closure_minimal him Metric.isClosed_closedBall (hsub ⟨t, rfl⟩)
  have hg_bdd : BddAbove (Set.range fun s : ℝ ↦ ‖g s‖) := by
    obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
    exact ⟨Mg, by rintro _ ⟨s, rfl⟩; exact hMg _ ⟨s, rfl⟩⟩
  have h2 : (⨆ t : Set.Ici (0 : ℝ), ‖h t.1‖) ≤ 2 * M := ciSup_le fun t ↦ by
    have heq : h t.1 = f t.1 - g t.1 := by rw [hfg t.1 t.2, add_sub_cancel_left]
    rw [heq]
    calc ‖f t.1 - g t.1‖ ≤ ‖f t.1‖ + ‖g t.1‖ := norm_sub_le _ _
      _ ≤ M + (⨆ s : ℝ, ‖g s‖) := add_le_add (le_ciSup hf_bdd t) (le_ciSup hg_bdd t.1)
      _ ≤ 2 * M := by linarith
  exact ⟨h1, h2, by linarith⟩

/-- Explicit inequality `‖g‖_∞ + ‖h‖_∞ ≤ 3 ‖f‖_∞` for `f = g + h` on `[0, ∞)` (Theorem
`PropiZAA(6)`). -/
theorem iSup_norm_add_le_three_mul {f g h : ℝ → E}
    (hg : IsBoundedZAlmostAutomorphic g) (hh : IsVanishingPCZ h)
    (hfg : ∀ t ≥ 0, f t = g t + h t) :
    (⨆ t : ℝ, ‖g t‖) + (⨆ t : Set.Ici (0 : ℝ), ‖h t.1‖) ≤ 3 * (⨆ t : Set.Ici (0 : ℝ), ‖f t.1‖) :=
  (iSup_norm_decomposition_bounds_zaaa hg hh hfg).2.2

end AsymptoticallyZAAPredicates

/-! ### Algebraic Closure and Multivariable Polynomials (`thm0001`) -/

section AlgebraicAndPolynomialClosure

/-- Sum of bounded asymptotically `ℤ`-almost automorphic functions. -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.add {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : ℝ → E} (hf₁ : IsBoundedAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsBoundedAsymptoticallyZAlmostAutomorphic f₂) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (f₁ + f₂) :=
  let ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁
  let ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, fun t ht ↦ by
    change f₁ t + f₂ t = g₁ t + g₂ t + (h₁ t + h₂ t); rw [e1 t ht, e2 t ht]; abel⟩

/-- Negation of a bounded asymptotically `ℤ`-almost automorphic function. -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.neg {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (-f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨-g, -h, hg.neg, hh.neg, fun t ht ↦ by simp [hfg t ht, neg_add_rev, add_comm]⟩

/-- Difference of bounded asymptotically `ℤ`-almost automorphic functions. -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.sub {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : ℝ → E} (hf₁ : IsBoundedAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsBoundedAsymptoticallyZAlmostAutomorphic f₂) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Scalar multiple of a bounded asymptotically `ℤ`-almost automorphic function. -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.smul {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (c • f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨c • g, c • h, hg.smul c, hh.smul c, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

/-- Product of bounded asymptotically `ℤ`-almost automorphic functions (Theorem `thm0001`). -/
theorem IsBoundedAsymptoticallyZAlmostAutomorphic.mul {R : Type*} [NonUnitalNormedRing R]
    {f₁ f₂ : ℝ → R} (hf₁ : IsBoundedAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsBoundedAsymptoticallyZAlmostAutomorphic f₂) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (f₁ * f₂) := by
  obtain ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁
  obtain ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  have h12 : IsVanishingPCZ (g₁ * h₂) := hh₂.bdd_mul
    hg₁.isZAlmostAutomorphic.isPiecewiseContinuousZ.isPiecewiseContinuousZNonneg
    (hg₁.isBounded_range.subset (image_subset_range _ _))
  have h21 : IsVanishingPCZ (h₁ * g₂) := hh₁.mul_bdd
    hg₂.isZAlmostAutomorphic.isPiecewiseContinuousZ.isPiecewiseContinuousZNonneg
    (hg₂.isBounded_range.subset (image_subset_range _ _))
  refine ⟨g₁ * g₂, g₁ * h₂ + h₁ * g₂ + h₁ * h₂, hg₁.mul hg₂,
    (h12.add h21).add (hh₁.mul hh₂), fun t ht ↦ ?_⟩
  change f₁ t * f₂ t = g₁ t * g₂ t + (g₁ t * h₂ t + h₁ t * g₂ t + h₁ t * h₂ t)
  rw [e1 t ht, e2 t ht, add_mul, mul_add, mul_add]
  abel

/-- Sum of asymptotically `ℤ`-almost automorphic functions. -/
theorem IsAsymptoticallyZAlmostAutomorphic.add {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : ℝ → E} (hf₁ : IsAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsAsymptoticallyZAlmostAutomorphic f₂) :
    IsAsymptoticallyZAlmostAutomorphic (f₁ + f₂) :=
  let ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁
  let ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, fun t ht ↦ by
    change f₁ t + f₂ t = g₁ t + g₂ t + (h₁ t + h₂ t); rw [e1 t ht, e2 t ht]; abel⟩

/-- Negation of an asymptotically `ℤ`-almost automorphic function. -/
theorem IsAsymptoticallyZAlmostAutomorphic.neg {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsAsymptoticallyZAlmostAutomorphic f) :
    IsAsymptoticallyZAlmostAutomorphic (-f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨-g, -h, hg.neg, hh.neg, fun t ht ↦ by simp [hfg t ht, neg_add_rev, add_comm]⟩

/-- Difference of asymptotically `ℤ`-almost automorphic functions. -/
theorem IsAsymptoticallyZAlmostAutomorphic.sub {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : ℝ → E} (hf₁ : IsAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsAsymptoticallyZAlmostAutomorphic f₂) :
    IsAsymptoticallyZAlmostAutomorphic (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Scalar multiple of an asymptotically `ℤ`-almost automorphic function. -/
theorem IsAsymptoticallyZAlmostAutomorphic.smul {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) {f : ℝ → E}
    (hf : IsAsymptoticallyZAlmostAutomorphic f) :
    IsAsymptoticallyZAlmostAutomorphic (c • f) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  ⟨c • g, c • h, hg.smul c, hh.smul c, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

/-- Pointwise product of two bounded asymptotically `ℤ`-almost automorphic functions stated on
`IsAsymptoticallyZAlmostAutomorphic` (Theorem `thm0001`). -/
theorem IsAsymptoticallyZAlmostAutomorphic.mul {R : Type*} [NonUnitalNormedRing R]
    {f₁ f₂ : ℝ → R} (hf₁ : IsAsymptoticallyZAlmostAutomorphic f₁)
    (hb₁ : Bornology.IsBounded (f₁ '' Set.Ici 0))
    (hf₂ : IsAsymptoticallyZAlmostAutomorphic f₂)
    (hb₂ : Bornology.IsBounded (f₂ '' Set.Ici 0)) :
    IsAsymptoticallyZAlmostAutomorphic (f₁ * f₂) :=
  ((isBoundedAsymptoticallyZAlmostAutomorphic_iff_and_isBounded.mpr ⟨hf₁, hb₁⟩).mul
    (isBoundedAsymptoticallyZAlmostAutomorphic_iff_and_isBounded.mpr
      ⟨hf₂, hb₂⟩)).isAsymptoticallyZAlmostAutomorphic

/-- Evaluating a multivariable polynomial `P : MvPolynomial σ 𝕜` on bounded asymptotically
`ℤ`-almost automorphic functions preserves bounded asymptotic `ℤ`-almost automorphy (Theorem
`thm0001`). -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_mvPolynomial_aeval {𝕜 E σ : Type*}
    [NormedField 𝕜] [NormedCommRing E] [NormedAlgebra 𝕜 E] (P : MvPolynomial σ 𝕜) {f : σ → ℝ → E}
    (hf : ∀ i, IsBoundedAsymptoticallyZAlmostAutomorphic (f i)) :
    IsBoundedAsymptoticallyZAlmostAutomorphic
      (fun t : ℝ ↦ MvPolynomial.aeval (fun i ↦ f i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C] using
      isBoundedAsymptoticallyZAlmostAutomorphic_const (algebraMap 𝕜 E a)
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hf i)

/-- Evaluating a multivariable polynomial `P : MvPolynomial σ 𝕜` on bounded functions in
`ℤAAA(ℝ⁺; E)` preserves `ℤAAA(ℝ⁺; E)` (Theorem `thm0001`). -/
theorem isAsymptoticallyZAlmostAutomorphic_mvPolynomial_aeval {𝕜 E σ : Type*}
    [NormedField 𝕜] [NormedCommRing E] [NormedAlgebra 𝕜 E] (P : MvPolynomial σ 𝕜) {f : σ → ℝ → E}
    (hf : ∀ i, IsAsymptoticallyZAlmostAutomorphic (f i))
    (hb : ∀ i, Bornology.IsBounded (f i '' Set.Ici 0)) :
    IsAsymptoticallyZAlmostAutomorphic (fun t : ℝ ↦ MvPolynomial.aeval (fun i ↦ f i t) P) :=
  (isBoundedAsymptoticallyZAlmostAutomorphic_mvPolynomial_aeval P fun i ↦
    isBoundedAsymptoticallyZAlmostAutomorphic_iff_and_isBounded.mpr
      ⟨hf i, hb i⟩).isAsymptoticallyZAlmostAutomorphic

end AlgebraicAndPolynomialClosure

end Papers.arxiv_2406_08088
