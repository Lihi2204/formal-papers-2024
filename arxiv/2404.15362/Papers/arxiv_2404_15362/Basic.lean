module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "Decomposition of
   Approximately Monotone and Convex Sequences", arXiv:2404.15362 (v1),
   https://arxiv.org/abs/2404.15362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Convex and Approximately Monotone/Convex Sequences: Definitions and Basic Properties

Core definitions and elementary results from Section 1 of Angshuman Robin Goswami,
*Decomposition of Approximately Monotone and Convex Sequences* (`arXiv:2404.15362v1`).

## Main declarations

- `Papers.arxiv_2404_15362.IsConvexSeq`: sequential convexity `2 * u n ≤ u (n - 1) + u (n + 1)`
  for `n ≥ 1`.
- `Papers.arxiv_2404_15362.IsConcaveSeq`: sequential concavity
  `u (n - 1) + u (n + 1) ≤ 2 * u n` for `n ≥ 1`.
- `Papers.arxiv_2404_15362.IsEpsMonotoneSeq`, `Papers.arxiv_2404_15362.IsEpsMonotoneOn`:
  `ε`-monotonicity for sequences and real functions.
- `Papers.arxiv_2404_15362.IsEpsConvexSeq`, `Papers.arxiv_2404_15362.IsEpsConvexOn`:
  `ε`-convexity for sequences and real functions.
- `Papers.arxiv_2404_15362.IsEpsHolderSeq`, `Papers.arxiv_2404_15362.IsLipschitzSeq`,
  `Papers.arxiv_2404_15362.seqLipModulus`: `ε`-Hölder and Lipschitz sequence predicates.
- `Papers.arxiv_2404_15362.pwlInterp`: continuous piecewise-linear interpolation of a
  sequence on `[0, ∞)`.
- `Papers.arxiv_2404_15362.prop1_convexSeq_of_le_sqrt`: Proposition 1 (`P1`).
- `Papers.arxiv_2404_15362.prop2_inv_convexSeq_of_pos_concaveSeq`,
  `Papers.arxiv_2404_15362.prop2_inv_convexSeq_of_concaveSeq`,
  `Papers.arxiv_2404_15362.prop2_pos_concaveSeq_monotone`: Proposition 2 (`P2`, repaired).
- `Papers.arxiv_2404_15362.prop4_decomp_sub_monotone`: Proposition 4 (`P4`).
- `Papers.arxiv_2404_15362.lemma22_mediant_le`: Lemma 22 (`L22`), weighted mediant inequality.

## Source correspondence

- `E1` (`main.tex:157`): `IsConvexSeq`, `isConvexSeq_iff_monotone_diff`.
- `P1` (`main.tex:159`): `prop1_convexSeq_of_le_sqrt`.
- `P2` (`main.tex:168`): `prop2_inv_convexSeq_of_pos_concaveSeq`,
  `prop2_inv_convexSeq_of_concaveSeq`, `prop2_pos_concaveSeq_monotone`.
- `P4` (`main.tex:183`): `prop4_decomp_sub_monotone`.
- `E4` (`main.tex:218`): `IsEpsMonotoneSeq`, `IsEpsMonotoneOn`.
- `L22` (`main.tex:298`): `lemma22_mediant_le`.
- `E44` (`main.tex:387`): `IsEpsConvexSeq`, `IsEpsHolderSeq`, `IsLipschitzSeq`, `seqLipModulus`.
- `E55` (`main.tex:419`): `IsEpsConvexOn`.
-/

public section

namespace Papers.arxiv_2404_15362

open Set Filter MeasureTheory

/-! ### Sequence and function convexity/monotonicity definitions -/

/-- A real sequence `u : ℕ → ℝ` is *convex* if `2 * u n ≤ u (n - 1) + u (n + 1)` for all
`n ≥ 1`. -/
@[expose] def IsConvexSeq (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * u n ≤ u (n - 1) + u (n + 1)

/-- Sequential convexity is equivalent to monotonicity of first forward differences. -/
lemma isConvexSeq_iff_monotone_diff {u : ℕ → ℝ} :
    IsConvexSeq u ↔ Monotone (fun n : ℕ ↦ u (n + 1) - u n) := by
  constructor
  · intro hu
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h := hu (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    linarith
  · intro hmon n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := hmon (Nat.le_succ k)
    simp only [Nat.add_comm 1 k, Nat.add_sub_cancel] at h ⊢
    linarith

/-- A real sequence `u : ℕ → ℝ` is *concave* if `u (n - 1) + u (n + 1) ≤ 2 * u n` for all
`n ≥ 1`. -/
@[expose] def IsConcaveSeq (u : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → u (n - 1) + u (n + 1) ≤ 2 * u n

/-- Sequential concavity of `u` is equivalent to sequential convexity of `-u`. -/
@[simp]
lemma isConcaveSeq_neg_iff {u : ℕ → ℝ} : IsConcaveSeq (-u) ↔ IsConvexSeq u := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have := h n hn; simp only [Pi.neg_apply] at this; linarith
  · have := h n hn; simp only [Pi.neg_apply]; linarith

/-- A real sequence `u : ℕ → ℝ` is *`ε`-monotone* if `u m ≤ u n + ε` for all `m < n`. -/
@[expose] def IsEpsMonotoneSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, m < n → u m ≤ u n + ε

/-- A real-valued function `f : ℝ → ℝ` is *`ε`-monotone* on `s : Set ℝ` if `f x ≤ f y + ε`
for all `x, y ∈ s` with `x < y`. -/
@[expose] def IsEpsMonotoneOn (ε : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → f x ≤ f y + ε

/-- A real sequence `u : ℕ → ℝ` is *`ε`-convex* if `u i - u (i - 1) ≤ u j - u (j - 1) + ε`
for all `1 ≤ i < j`. -/
@[expose] def IsEpsConvexSeq (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → u i - u (i - 1) ≤ u j - u (j - 1) + ε

/-- Every convex sequence is `ε`-convex whenever `0 ≤ ε`. -/
lemma IsConvexSeq.isEpsConvexSeq {u : ℕ → ℝ} (hu : IsConvexSeq u) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsConvexSeq ε u := by
  intro i j hi hij
  have hmon := isConvexSeq_iff_monotone_diff.mp hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hle : k ≤ j - 1 := by omega
  have hdiff : u (k + 1) - u k ≤ u (j - 1 + 1) - u (j - 1) := hmon hle
  have hj : j - 1 + 1 = j := by omega
  have hk1 : k + 1 = 1 + k := by omega
  have hk2 : 1 + k - 1 = k := by omega
  rw [hj, hk1] at hdiff
  rw [hk2]
  linarith

/-- A real sequence `v : ℕ → ℝ` is *`ε`-Hölder* if both `v` and `-v` are `ε`-monotone. -/
@[expose] def IsEpsHolderSeq (ε : ℝ) (v : ℕ → ℝ) : Prop :=
  IsEpsMonotoneSeq ε v ∧ IsEpsMonotoneSeq ε (-v)

/-- `IsEpsHolderSeq ε v` is equivalent to `|v n - v m| ≤ ε` for all `m, n : ℕ` when `0 ≤ ε`. -/
lemma isEpsHolderSeq_iff_abs {ε : ℝ} (hε : 0 ≤ ε) {v : ℕ → ℝ} :
    IsEpsHolderSeq ε v ↔ ∀ m n : ℕ, |v n - v m| ≤ ε := by
  constructor
  · rintro ⟨h1, h2⟩ m n
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [abs_le]
      have ha := h1 m n hlt
      have hb := h2 m n hlt
      simp only [Pi.neg_apply] at hb
      constructor <;> linarith
    · simp [hε]
    · rw [abs_le]
      have ha := h1 n m hgt
      have hb := h2 n m hgt
      simp only [Pi.neg_apply] at hb
      constructor <;> linarith
  · intro habs
    refine ⟨fun m n _ ↦ ?_, fun m n _ ↦ ?_⟩
    · have := abs_le.mp (habs n m); linarith
    · have := abs_le.mp (habs n m); simp only [Pi.neg_apply]; linarith

/-- A real sequence `w : ℕ → ℝ` is *Lipschitz* if there exists `l ≥ 0` such that
`|w n - w m| ≤ l * |(n : ℝ) - m|` for all `m, n : ℕ`. -/
@[expose] def IsLipschitzSeq (w : ℕ → ℝ) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ ∀ m n : ℕ, |w n - w m| ≤ l * |(n : ℝ) - (m : ℝ)|

/-- The Lipschitz modulus of a sequence `w : ℕ → ℝ`, defined as the infimum of all
non-negative Lipschitz constants. -/
@[expose] noncomputable def seqLipModulus (w : ℕ → ℝ) : ℝ :=
  sInf {l : ℝ | 0 ≤ l ∧ ∀ m n : ℕ, |w n - w m| ≤ l * |(n : ℝ) - (m : ℝ)|}

/-- Any constant `l ≥ 0` witnessing Lipschitzness of `w` bounds `seqLipModulus w` from above. -/
lemma seqLipModulus_le {w : ℕ → ℝ} {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ m n : ℕ, |w n - w m| ≤ l * |(n : ℝ) - (m : ℝ)|) :
    seqLipModulus w ≤ l :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hl0, hl⟩

/-- A real-valued function `f : ℝ → ℝ` is *`ε`-convex* on `s : Set ℝ` if for all `x < u < y` in `s`,
`(f u - f x) / (u - x) - ε / 2 ≤ (f y - f u) / (y - u) + ε / 2`. -/
@[expose] def IsEpsConvexOn (ε : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ u ∈ s, ∀ y ∈ s, x < u → u < y →
    (f u - f x) / (u - x) - ε / 2 ≤ (f y - f u) / (y - u) + ε / 2

/-! ### Piecewise-linear interpolation of a sequence -/

/-- Continuous piecewise-linear interpolation of a sequence `u : ℕ → ℝ` on `[0, ∞)`,
joining `(n, u n)` to `(n + 1, u (n + 1))` affinely on `[n, n + 1]`. -/
@[expose] noncomputable def pwlInterp (u : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊max x 0⌋₊
  ((n + 1 : ℝ) - x) * u n + (x - (n : ℝ)) * u (n + 1)

/-- On `[n, n + 1]`, `pwlInterp u x` equals `((n + 1 : ℝ) - x) * u n + (x - n) * u (n + 1)`. -/
lemma pwlInterp_eq_of_mem_Icc (u : ℕ → ℝ) {n : ℕ} {x : ℝ} (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    pwlInterp u x = ((n + 1 : ℝ) - x) * u n + (x - (n : ℝ)) * u (n + 1) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hfl : ⌊max ((n : ℝ) + 1) 0⌋₊ = n + 1 := by
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact_mod_cast Nat.floor_natCast (n + 1)
    simp only [pwlInterp, hfl, Nat.cast_add, Nat.cast_one]
    ring
  · have hfl : ⌊max x 0⌋₊ = n := by
      rw [max_eq_left hx0, Nat.floor_eq_iff hx0]
      exact ⟨hx.1, hlt⟩
    simp only [pwlInterp, hfl]

/-- `pwlInterp u` agrees with `u` at every natural number `n`. -/
@[simp]
lemma pwlInterp_natCast (u : ℕ → ℝ) (n : ℕ) : pwlInterp u n = u n := by
  rw [pwlInterp_eq_of_mem_Icc u ⟨le_rfl, by linarith⟩]
  ring

private lemma continuousOn_pwlInterp_unit (u : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (pwlInterp u) (Icc (n : ℝ) (n + 1)) := by
  have hlin : ContinuousOn (fun y : ℝ ↦ ((n + 1 : ℝ) - y) * u n + (y - (n : ℝ)) * u (n + 1))
      (Icc (n : ℝ) (n + 1)) := by fun_prop
  exact hlin.congr fun y hy ↦ pwlInterp_eq_of_mem_Icc u hy

private lemma continuousOn_pwlInterp_Icc_zero (u : ℕ → ℝ) (N : ℕ) :
    ContinuousOn (pwlInterp u) (Icc (0 : ℝ) N) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero]
    have h0 := continuousOn_pwlInterp_unit u 0
    simp only [Nat.cast_zero] at h0
    exact h0.mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  | succ N ih =>
    have hunion : Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
        Icc (0 : ℝ) (N : ℝ) ∪ Icc (N : ℝ) ((N : ℝ) + 1) := by
      ext x
      simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro ⟨h0, h1⟩
        rcases le_total x (N : ℝ) with hle | hge
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr ⟨hge, h1⟩
      · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], h1⟩
    rw [hunion]
    exact ih.union_of_isClosed (continuousOn_pwlInterp_unit u N) isClosed_Icc isClosed_Icc

/-- `pwlInterp u` is continuous on `[0, ∞)`. -/
lemma continuousOn_pwlInterp (u : ℕ → ℝ) : ContinuousOn (pwlInterp u) (Ici (0 : ℝ)) := by
  intro x hx0
  set N := ⌊x⌋₊ + 1
  have hlt : x < (N : ℝ) := by
    push_cast [N]
    exact Nat.lt_floor_add_one x
  have hcont : ContinuousWithinAt (pwlInterp u) (Icc (0 : ℝ) N) x :=
    continuousOn_pwlInterp_Icc_zero u N x ⟨hx0, hlt.le⟩
  refine hcont.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio N, isOpen_Iio, hlt, fun y ⟨hyN, hy0⟩ ↦ ⟨hy0, hyN.le⟩⟩

/-- `pwlInterp u` is differentiable at every non-negative non-integer point. -/
lemma differentiableAt_pwlInterp_of_not_nat (u : ℕ → ℝ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxN : ∀ n : ℕ, x ≠ (n : ℝ)) : DifferentiableAt ℝ (pwlInterp u) x := by
  set n := ⌊x⌋₊
  have hgt : (n : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) (Ne.symm (hxN n))
  have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiff : DifferentiableAt ℝ
      (fun y : ℝ ↦ ((n + 1 : ℝ) - y) * u n + (y - (n : ℝ)) * u (n + 1)) x := by
    fun_prop
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
  exact pwlInterp_eq_of_mem_Icc u ⟨hy.1.le, hy.2.le⟩

/-- `pwlInterp u` is almost everywhere differentiable on `[0, ∞)` with respect to Lebesgue
measure. -/
lemma ae_differentiableOn_pwlInterp (u : ℕ → ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), DifferentiableAt ℝ (pwlInterp u) x := by
  have hnull : volume (Set.range (fun n : ℕ ↦ (n : ℝ))) = 0 :=
    Set.Countable.measure_zero (Set.countable_range _) volume
  have hae : ∀ᵐ x ∂volume, x ∉ Set.range (fun n : ℕ ↦ (n : ℝ)) :=
    compl_mem_ae_iff.mpr hnull
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hae] with x hxN hx0
  exact differentiableAt_pwlInterp_of_not_nat u hx0 fun n hn ↦ hxN ⟨n, hn.symm⟩

/-! ### Section 1 basic propositions and mediant inequality -/

/-- **Proposition 1 (`P1`)**: Every non-negative sequence `u : ℕ → ℝ` satisfying
`u n ≤ √(u (n - 1) * u (n + 1))` for all `n ≥ 1` is convex. -/
theorem prop1_convexSeq_of_le_sqrt {u : ℕ → ℝ} (hnonneg : ∀ n : ℕ, 0 ≤ u n)
    (hgeom : ∀ n : ℕ, 1 ≤ n → u n ≤ Real.sqrt (u (n - 1) * u (n + 1))) :
    IsConvexSeq u := by
  intro n hn
  have h1 := hgeom n hn
  have ha := hnonneg (n - 1)
  have hb := hnonneg (n + 1)
  have hsq : 0 ≤ (Real.sqrt (u (n + 1)) - Real.sqrt (u (n - 1))) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt (u (n - 1) * u (n + 1)) =
      Real.sqrt (u (n - 1)) * Real.sqrt (u (n + 1)) := Real.sqrt_mul ha _
  rw [sub_sq, Real.sq_sqrt hb, Real.sq_sqrt ha] at hsq
  linarith

/-- **Proposition 2 (`P2`, converse direction)**: If `v : ℕ → ℝ` is positive, non-decreasing,
and concave, then the reciprocal sequence `u n = 1 / v n` is positive, non-increasing,
and convex. -/
theorem prop2_inv_convexSeq_of_pos_concaveSeq {v : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < v n)
    (hmon : Monotone v) (hconc : IsConcaveSeq v) :
    (∀ n : ℕ, 0 < (1 / v n)) ∧ Antitone (fun n ↦ 1 / v n) ∧ IsConvexSeq (fun n ↦ 1 / v n) := by
  refine ⟨fun n ↦ one_div_pos.mpr (hpos n), fun m n hmn ↦ ?_, fun n hn ↦ ?_⟩
  · exact one_div_le_one_div_of_le (hpos m) (hmon hmn)
  · have ha := hpos (n - 1)
    have hb := hpos n
    have hc := hpos (n + 1)
    have h1 := hconc n hn
    have hquad : 0 ≤ (v (n - 1) - v (n + 1)) ^ 2 := sq_nonneg _
    dsimp only
    field_simp
    nlinarith

/-- Every positive concave sequence `u : ℕ → ℝ` on all of `ℕ` is automatically non-decreasing
(`Monotone u`). Consequently, any infinite positive, non-increasing, concave sequence on `ℕ`
must be constant. -/
theorem prop2_pos_concaveSeq_monotone {u : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < u n)
    (hconc : IsConcaveSeq u) : Monotone u := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_contra! hlt
  set d : ℝ := u k - u (k + 1)
  have hd : 0 < d := sub_pos.mpr hlt
  have hstep : ∀ m : ℕ, u (k + m + 1) - u (k + m) ≤ -d := by
    intro m
    induction m with
    | zero => simp [d]
    | succ m ih =>
      have hc := hconc (k + m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hc
      have hkm : k + (m + 1) = k + m + 1 := by omega
      rw [hkm]
      linarith
  have hbound : ∀ m : ℕ, u (k + m) ≤ u k - (m : ℝ) * d := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := hstep m
      have hkm : k + (m + 1) = k + m + 1 := by omega
      push_cast
      rw [hkm]
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (u k / d)
  have hm' : u k < (m : ℝ) * d := (div_lt_iff₀ hd).mp hm
  have hle := hbound m
  linarith [hpos (k + m)]

/-- **Proposition 2 (`P2`, repaired finite-prefix forward direction)**: On any finite prefix
`{0, ..., N}`, if `u : ℕ → ℝ` is positive, non-increasing, and concave, then the reciprocal
sequence `v n = 1 / u n` is positive, non-decreasing, and convex on `{0, ..., N}`. -/
theorem prop2_inv_convexSeq_of_concaveSeq {N : ℕ} {u : ℕ → ℝ}
    (hpos : ∀ n : ℕ, n ≤ N → 0 < u n)
    (hant : ∀ m n : ℕ, m ≤ n → n ≤ N → u n ≤ u m)
    (hconc : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ N → u (n - 1) + u (n + 1) ≤ 2 * u n) :
    (∀ n : ℕ, n ≤ N → 0 < (1 / u n)) ∧
    (∀ m n : ℕ, m ≤ n → n ≤ N → 1 / u m ≤ 1 / u n) ∧
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ N →
      2 * (1 / u n) ≤ 1 / u (n - 1) + 1 / u (n + 1)) := by
  refine ⟨fun n hn ↦ one_div_pos.mpr (hpos n hn), fun m n hmn hn ↦ ?_, fun n hn1 hnN ↦ ?_⟩
  · exact one_div_le_one_div_of_le (hpos n hn) (hant m n hmn hn)
  · have ha := hpos (n - 1) (by omega)
    have hb := hpos n (by omega)
    have hc := hpos (n + 1) hnN
    have h1 := hconc n hn1 hnN
    have hquad : 0 ≤ (u (n - 1) - u (n + 1)) ^ 2 := sq_nonneg _
    field_simp
    nlinarith

/-- **Proposition 4 (`P4`)**: Every real sequence `u : ℕ → ℝ` can be written as `u n = v n - w n`
where `v` and `w` are non-decreasing (`Monotone`), `v` majorizes `u` (`u n ≤ v n`), and
`w` is non-negative (`0 ≤ w n`). -/
theorem prop4_decomp_sub_monotone (u : ℕ → ℝ) :
    ∃ v w : ℕ → ℝ, Monotone v ∧ Monotone w ∧
      (∀ n : ℕ, u n ≤ v n) ∧ (∀ n : ℕ, 0 ≤ w n) ∧ (∀ n : ℕ, u n = v n - w n) := by
  let v : ℕ → ℝ := fun n ↦ u 0 + ∑ i ∈ Finset.range n, |u (i + 1) - u i|
  let w : ℕ → ℝ := fun n ↦ v n - u n
  have hv_mon : Monotone v := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [v, Finset.sum_range_succ]
    linarith [abs_nonneg (u (n + 1) - u n)]
  have hw_mon : Monotone w := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [w, v, Finset.sum_range_succ]
    linarith [le_abs_self (u (n + 1) - u n)]
  have hw0 : w 0 = 0 := by simp [w, v]
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ hw0 ▸ hw_mon (Nat.zero_le n)
  exact ⟨v, w, hv_mon, hw_mon, fun n ↦ by have := hw_nonneg n; dsimp [w] at this; linarith,
    hw_nonneg, fun n ↦ by dsimp [w]; ring⟩

/-- **Lemma 22 (`L22`)**: Weighted mediant inequality for `n ≥ 1` real numerators `a i` and
positive real denominators `b i`. -/
theorem lemma22_mediant_le {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℝ)
    (hb : ∀ i ∈ Finset.range n, 0 < b i) :
    ∃ i ∈ Finset.range n, ∃ j ∈ Finset.range n,
      a i / b i ≤ (∑ k ∈ Finset.range n, a k) / (∑ k ∈ Finset.range n, b k) ∧
      (∑ k ∈ Finset.range n, a k) / (∑ k ∈ Finset.range n, b k) ≤ a j / b j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    refine ⟨0, Finset.mem_range.mpr (by omega), 0, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · simp
    · simp
  | succ m ih =>
    have hb_prev : ∀ i ∈ Finset.range (1 + m), 0 < b i :=
      fun i hi ↦ hb i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    obtain ⟨i₀, hi₀, j₀, hj₀, hmin₀, hmax₀⟩ := ih (by omega) hb_prev
    set A := ∑ k ∈ Finset.range (1 + m), a k
    set B := ∑ k ∈ Finset.range (1 + m), b k
    have hB : 0 < B := Finset.sum_pos hb_prev ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hb_last : 0 < b (1 + m) := hb (1 + m) (Finset.mem_range.mpr (by omega))
    have hsumA : ∑ k ∈ Finset.range (1 + (m + 1)), a k = A + a (1 + m) := by
      have : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [this, Finset.sum_range_succ]
    have hsumB : ∑ k ∈ Finset.range (1 + (m + 1)), b k = B + b (1 + m) := by
      have : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [this, Finset.sum_range_succ]
    rw [hsumA, hsumB]
    have hB_tot : 0 < B + b (1 + m) := by positivity
    have hmin_pair : ∃ i ∈ Finset.range (1 + (m + 1)),
        a i / b i ≤ (A + a (1 + m)) / (B + b (1 + m)) := by
      rcases le_total (A / B) (a (1 + m) / b (1 + m)) with hle | hge
      · refine ⟨i₀, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi₀; omega),
          le_trans hmin₀ ?_⟩
        rw [div_le_div_iff₀ hB hB_tot]
        rw [div_le_div_iff₀ hB hb_last] at hle
        nlinarith
      · refine ⟨1 + m, Finset.mem_range.mpr (by omega), ?_⟩
        rw [div_le_div_iff₀ hb_last hB_tot]
        rw [div_le_div_iff₀ hb_last hB] at hge
        nlinarith
    have hmax_pair : ∃ j ∈ Finset.range (1 + (m + 1)),
        (A + a (1 + m)) / (B + b (1 + m)) ≤ a j / b j := by
      rcases le_total (A / B) (a (1 + m) / b (1 + m)) with hle | hge
      · refine ⟨1 + m, Finset.mem_range.mpr (by omega), ?_⟩
        rw [div_le_div_iff₀ hB_tot hb_last]
        rw [div_le_div_iff₀ hB hb_last] at hle
        nlinarith
      · refine ⟨j₀, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj₀; omega),
          le_trans ?_ hmax₀⟩
        rw [div_le_div_iff₀ hB_tot hB]
        rw [div_le_div_iff₀ hb_last hB] at hge
        nlinarith
    obtain ⟨i, hi, hmin⟩ := hmin_pair
    obtain ⟨j, hj, hmax⟩ := hmax_pair
    exact ⟨i, hi, j, hj, hmin, hmax⟩

end Papers.arxiv_2404_15362
