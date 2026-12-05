module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17483.FourierLBD

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MCB Quantization, Variance Feature Selection, and SFA Lower Bounding Distance (`arXiv:2411.17483`)

Formalizes Sections 3.3 and 3.4 (`sec:transform_and_learning`, `sec:feature_selection`,
`sec:lower_bounding_distance`, `sec:pseudocode`, `main.tex:262-389`), Algorithms 1–2 (`alg:mcb`,
`alg:sfa_transform`), and the SFA Euclidean lower-bounding distance (`eq:dftsax2`, `eq:dist_i`,
`main.tex:304-320`) of Schäfer, Brand, Leser, Peng, and Palpanas (`arXiv:2411.17483`).

## Main definitions

- `QuantBin`: quantization interval with optional finite lower/upper breakpoints (`none` denotes
  `±∞` on the outer bins, ensuring unconditional coverage of out-of-sample points).
- `mind`: symbol-to-value distance function `mind_i` (Equation (`eq:dist_i`), `main.tex:314-319`).
- `BreakpointTable`, `BreakpointTable.binOfSymbol`, `BreakpointTable.quantize`: monotone
  breakpoint partition of `ℝ` into `α` symbolic bins (`main.tex:266-271`).
- `equiWidthBreakpoints`: equi-width MCB binning from a finite sample (`alg:mcb` Step 3,
  `main.tex:272, 356-360`).
- `featureVariance`, `selectTopVarianceFeatures`: empirical variance of Fourier features and
  variance-based top-`l` (`k-argmax`) feature selection (`sec:feature_selection`, `alg:mcb`
  Step 2, `main.tex:287-295, 351-354`).
- `SFAModel`, `mcbQuantization` (Algorithm 1), `sfaTransform` (Algorithm 2), `sfaLbdSq`, `sfaLbd`
  (`eq:dftsax2`, `main.tex:307-310`).

## Main results

- `mind_le_abs_sub`, `mind_anti_of_subBin`: interval lower bound and coarsening monotonicity.
- `not_lowerBound_of_clamped_finite_bin`: counterexample showing bounded outer bins fail on
  out-of-sample data if values are clamped.
- `BreakpointTable.containsHalfOpen_quantize`: unconditional bin membership for every `x : ℝ`.
- `equiWidthBreakpoints_width`, `equiWidthBreakpoints_refines_double`: uniform interior bin width
  and refinement under alphabet doubling `α → 2α`.
- `selectTopVarianceFeatures_ge`, `selectTopVarianceFeatures_sum_var_ge`: `k-argmax` optimality.
- `sfaLbdSq_le_selectedDftLbdSq`, `sfaLbdSq_le_edSq`, `sfaLbd_isAsymLowerBoundingDistance`,
  `sfaLbd_zNormalize_le_zEd`: SFA Euclidean lower-bounding theorems (`main.tex:309`).
- `sfaLbdSq_mono_of_refines`, `tlb_mono_of_refines`: refinement monotonicity of `d_{SFA}` and TLB.
-/

public section

namespace Papers.arxiv_2411_17483

/-! ### Quantization Intervals and `mind` (`eq:dist_i`, `main.tex:266-271, 312-320`) -/

/-- A quantization interval `[l, u)` (with `none` representing `-∞` for the leftmost bin or `+∞`
for the rightmost bin) satisfying `l ≤ u` whenever both endpoints are finite. -/
@[ext]
structure QuantBin where
  /-- Optional finite lower breakpoint (`none` means `-∞`). -/
  lower : Option ℝ
  /-- Optional finite upper breakpoint (`none` means `+∞`). -/
  upper : Option ℝ
  /-- Ordering invariant whenever both endpoints are finite. -/
  valid : ∀ l u : ℝ, lower = some l → upper = some u → l ≤ u

/-- Construct a finite quantization bin `[lo, hi]` with `lo ≤ hi`. -/
def QuantBin.ofFinite (lo hi : ℝ) (hle : lo ≤ hi) : QuantBin where
  lower := some lo
  upper := some hi
  valid := by
    intro l u hl hu
    cases hl
    cases hu
    exact hle

/-- Closed-interval containment `x ∈ [lower, upper]`. -/
def QuantBin.Contains (bin : QuantBin) (x : ℝ) : Prop :=
  (∀ l, bin.lower = some l → l ≤ x) ∧ (∀ u, bin.upper = some u → x ≤ u)

/-- Half-open containment `x ∈ [lower, upper)` matching `main.tex:267, 315`. -/
def QuantBin.ContainsHalfOpen (bin : QuantBin) (x : ℝ) : Prop :=
  (∀ l, bin.lower = some l → l ≤ x) ∧ (∀ u, bin.upper = some u → x < u)

/-- Half-open containment implies closed containment. -/
theorem QuantBin.ContainsHalfOpen.contains {bin : QuantBin} {x : ℝ} (h : bin.ContainsHalfOpen x) :
    bin.Contains x :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).le⟩

/-- Characterization of `QuantBin.Contains`. -/
theorem QuantBin.contains_iff (bin : QuantBin) (x : ℝ) :
    bin.Contains x ↔ (∀ l, bin.lower = some l → l ≤ x) ∧ (∀ u, bin.upper = some u → x ≤ u) := by
  rfl

/-- Characterization of `QuantBin.ContainsHalfOpen`. -/
theorem QuantBin.containsHalfOpen_iff (bin : QuantBin) (x : ℝ) :
    bin.ContainsHalfOpen x ↔
      (∀ l, bin.lower = some l → l ≤ x) ∧ (∀ u, bin.upper = some u → x < u) := by
  rfl

/-- Structural bin refinement `bin₁ ⊆ bin₂`: every finite lower/upper constraint of `bin₂` is
enforced at least as tightly by `bin₁` (used for alphabet refinement and MESSI/SOFA tree
hierarchies, `main.tex:204`). -/
def QuantBin.SubBin (bin₁ bin₂ : QuantBin) : Prop :=
  (∀ l₂, bin₂.lower = some l₂ → ∃ l₁, bin₁.lower = some l₁ ∧ l₂ ≤ l₁) ∧
    (∀ u₂, bin₂.upper = some u₂ → ∃ u₁, bin₁.upper = some u₁ ∧ u₁ ≤ u₂)

/-- Characterization of `QuantBin.SubBin`. -/
theorem QuantBin.subBin_iff (bin₁ bin₂ : QuantBin) :
    bin₁.SubBin bin₂ ↔
      (∀ l₂, bin₂.lower = some l₂ → ∃ l₁, bin₁.lower = some l₁ ∧ l₂ ≤ l₁) ∧
        (∀ u₂, bin₂.upper = some u₂ → ∃ u₁, bin₁.upper = some u₁ ∧ u₁ ≤ u₂) := by
  rfl

/-- `SubBin` is reflexive. -/
theorem QuantBin.SubBin.refl (bin : QuantBin) : bin.SubBin bin :=
  ⟨fun l hl ↦ ⟨l, hl, le_rfl⟩, fun u hu ↦ ⟨u, hu, le_rfl⟩⟩

/-- `SubBin` is transitive. -/
theorem QuantBin.SubBin.trans {b₁ b₂ b₃ : QuantBin} (h₁₂ : b₁.SubBin b₂) (h₂₃ : b₂.SubBin b₃) :
    b₁.SubBin b₃ := by
  refine ⟨fun l₃ hl₃ ↦ ?_, fun u₃ hu₃ ↦ ?_⟩
  · obtain ⟨l₂, hl₂, hle₂⟩ := h₂₃.1 l₃ hl₃
    obtain ⟨l₁, hl₁, hle₁⟩ := h₁₂.1 l₂ hl₂
    exact ⟨l₁, hl₁, hle₂.trans hle₁⟩
  · obtain ⟨u₂, hu₂, hle₂⟩ := h₂₃.2 u₃ hu₃
    obtain ⟨u₁, hu₁, hle₁⟩ := h₁₂.2 u₂ hu₂
    exact ⟨u₁, hu₁, hle₁.trans hle₂⟩

/-- If `bin₁.SubBin bin₂` and `x ∈ bin₁`, then `x ∈ bin₂`. -/
theorem QuantBin.SubBin.contains {bin₁ bin₂ : QuantBin} (hsub : bin₁.SubBin bin₂) {x : ℝ}
    (hx : bin₁.Contains x) :
    bin₂.Contains x := by
  refine ⟨fun l₂ hl₂ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩
  · obtain ⟨l₁, hl₁, hle⟩ := hsub.1 l₂ hl₂
    exact hle.trans (hx.1 l₁ hl₁)
  · obtain ⟨u₁, hu₁, hle⟩ := hsub.2 u₂ hu₂
    exact (hx.2 u₁ hu₁).trans hle

/-- Split a quantization bin `bin` at an interior point `m` into left and right sub-bins
(modeling binary bit-splitting of a node summary in MESSI/SOFA, `main.tex:204`). -/
def QuantBin.splitAt (bin : QuantBin) (m : ℝ)
    (hlo : ∀ l, bin.lower = some l → l ≤ m) (hhi : ∀ u, bin.upper = some u → m ≤ u) :
    QuantBin × QuantBin :=
  (⟨bin.lower, some m, fun l u hl hu ↦ by cases hu; exact hlo l hl⟩,
   ⟨some m, bin.upper, fun l u hl hu ↦ by cases hl; exact hhi u hu⟩)

/-- The left half of `QuantBin.splitAt` refines the parent bin. -/
theorem QuantBin.splitAt_fst_subBin (bin : QuantBin) (m : ℝ)
    (hlo : ∀ l, bin.lower = some l → l ≤ m) (hhi : ∀ u, bin.upper = some u → m ≤ u) :
    (bin.splitAt m hlo hhi).1.SubBin bin := by
  refine ⟨fun l hl ↦ ⟨l, hl, le_rfl⟩, fun u hu ↦ ⟨m, rfl, hhi u hu⟩⟩

/-- The right half of `QuantBin.splitAt` refines the parent bin. -/
theorem QuantBin.splitAt_snd_subBin (bin : QuantBin) (m : ℝ)
    (hlo : ∀ l, bin.lower = some l → l ≤ m) (hhi : ∀ u, bin.upper = some u → m ≤ u) :
    (bin.splitAt m hlo hhi).2.SubBin bin := by
  refine ⟨fun l hl ↦ ⟨m, rfl, hlo l hl⟩, fun u hu ↦ ⟨u, hu, le_rfl⟩⟩

/-- Every point `x ∈ bin` lies in the left half if `x ≤ m`, and in the right half if `m ≤ x`. -/
theorem QuantBin.splitAt_contains (bin : QuantBin) (m : ℝ)
    (hlo : ∀ l, bin.lower = some l → l ≤ m) (hhi : ∀ u, bin.upper = some u → m ≤ u)
    {x : ℝ} (hx : bin.Contains x) :
    (x ≤ m → (bin.splitAt m hlo hhi).1.Contains x) ∧
      (m ≤ x → (bin.splitAt m hlo hhi).2.Contains x) := by
  refine ⟨fun hxm ↦ ⟨hx.1, fun u hu ↦ by cases hu; exact hxm⟩,
    fun hmx ↦ ⟨fun l hl ↦ by cases hl; exact hmx, hx.2⟩⟩

/-- Equation (`eq:dist_i`, `main.tex:314-319`): minimum distance `mind_i(a'_i, b'_i)` between a
quantization interval `bin` and a real Fourier value `b`. -/
noncomputable def mind (bin : QuantBin) (b : ℝ) : ℝ := by
  classical
  exact match bin.lower, bin.upper with
    | some l, some u => if b < l then l - b else if u < b then b - u else 0
    | some l, none => if b < l then l - b else 0
    | none, some u => if u < b then b - u else 0
    | none, none => 0

/-- Explicit piecewise formula of `mind` on a finite interval `[lo, hi]`, matching `eq:dist_i`
(`main.tex:314-319`) and continuously assigning `0` at the upper boundary `b = hi`. -/
theorem mind_ofFinite (lo hi : ℝ) (hle : lo ≤ hi) (b : ℝ) :
    mind (QuantBin.ofFinite lo hi hle) b =
      if b < lo then lo - b else if hi < b then b - hi else 0 := by
  classical
  rfl

/-- `mind bin b` is always nonnegative. -/
theorem mind_nonneg (bin : QuantBin) (b : ℝ) : 0 ≤ mind bin b := by
  classical
  unfold mind
  rcases bin with ⟨_ | l, _ | u, hv⟩ <;> dsimp
  · exact le_rfl
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-- `mind bin b = 0` whenever `b ∈ bin` (closed or half-open, `eq:dist_i` line 1). -/
theorem mind_eq_zero_of_contains {bin : QuantBin} {b : ℝ} (hb : bin.Contains b) :
    mind bin b = 0 := by
  classical
  rcases bin with ⟨l, u, hv⟩
  cases l with
  | none =>
    cases u with
    | none => simp [mind]
    | some u =>
      have hu : b ≤ u := hb.2 u rfl
      simp only [mind]
      split_ifs <;> linarith
  | some l =>
    cases u with
    | none =>
      have hl : l ≤ b := hb.1 l rfl
      simp only [mind]
      split_ifs <;> linarith
    | some u =>
      have hl : l ≤ b := hb.1 l rfl
      have hu : b ≤ u := hb.2 u rfl
      simp only [mind]
      split_ifs <;> linarith

/-- `mind bin b = 0` when `b` lies in the half-open interval `[lower, upper)`. -/
theorem mind_eq_zero_of_containsHalfOpen {bin : QuantBin} {b : ℝ} (hb : bin.ContainsHalfOpen b) :
    mind bin b = 0 :=
  mind_eq_zero_of_contains hb.contains

/-- At the finite upper endpoint `b = u` (omitted in the piecewise cases of `main.tex:314-319`),
`mind bin u = 0`. -/
theorem mind_eq_zero_at_upper {bin : QuantBin} {u : ℝ} (hu : bin.upper = some u) :
    mind bin u = 0 := by
  refine mind_eq_zero_of_contains ⟨fun l hl ↦ bin.valid l u hl hu, fun u' hu' ↦ ?_⟩
  rw [hu] at hu'
  cases hu'
  exact le_rfl

/-- Lower-branch evaluation of `mind` (`eq:dist_i` line 2, `main.tex:316`). -/
theorem mind_eq_lower_sub {bin : QuantBin} {l b : ℝ} (hl : bin.lower = some l) (hbl : b < l) :
    mind bin b = l - b := by
  classical
  unfold mind
  rcases bin with ⟨_ | l', _ | u', hv⟩ <;> dsimp at hl ⊢
  · cases hl
  · cases hl
  · cases hl
    split_ifs
    rfl
  · cases hl
    split_ifs
    rfl

/-- Upper-branch evaluation of `mind` (`eq:dist_i` line 3, `main.tex:317`). -/
theorem mind_eq_sub_upper {bin : QuantBin} {u b : ℝ} (hu : bin.upper = some u) (hub : u < b) :
    mind bin b = b - u := by
  classical
  unfold mind
  rcases bin with ⟨_ | l', _ | u', hv⟩ <;> dsimp at hu ⊢
  · cases hu
  · cases hu
    split_ifs
    rfl
  · cases hu
  · cases hu
    have hlu : l' ≤ u := hv l' u rfl rfl
    split_ifs
    · linarith
    · rfl

/-- Key single-coordinate lower-bounding property: if `a ∈ bin`, then `mind bin b ≤ |a - b|`. -/
theorem mind_le_abs_sub {bin : QuantBin} {a : ℝ} (ha : bin.Contains a) (b : ℝ) :
    mind bin b ≤ |a - b| := by
  classical
  unfold mind
  rcases bin with ⟨_ | l, _ | u, hv⟩ <;> dsimp
  · exact abs_nonneg _
  · have hau : a ≤ u := ha.2 u rfl
    split_ifs with h
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact abs_nonneg _
  · have hla : l ≤ a := ha.1 l rfl
    split_ifs with h
    · rw [abs_of_pos (by linarith)]
      linarith
    · exact abs_nonneg _
  · have hla : l ≤ a := ha.1 l rfl
    have hau : a ≤ u := ha.2 u rfl
    split_ifs with h₁ h₂
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact abs_nonneg _

/-- Squared single-coordinate lower bound: if `a ∈ bin`, then `mind bin b ^ 2 ≤ (a - b) ^ 2`. -/
theorem mind_sq_le_sq_sub {bin : QuantBin} {a : ℝ} (ha : bin.Contains a) (b : ℝ) :
    mind bin b ^ 2 ≤ (a - b) ^ 2 := by
  have h1 := mind_le_abs_sub ha b
  have h0 := mind_nonneg bin b
  have hsq : mind bin b ^ 2 ≤ |a - b| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (a - b)]) h1
  rwa [sq_abs] at hsq

/-- Interval coarsening monotonicity (antitonicity): if `bin₁ ⊆ bin₂`, then
`mind bin₂ b ≤ mind bin₁ b` (`main.tex:204, 732`). -/
theorem mind_anti_of_subBin {bin₁ bin₂ : QuantBin} (hsub : bin₁.SubBin bin₂) (b : ℝ) :
    mind bin₂ b ≤ mind bin₁ b := by
  classical
  cases hl₂ : bin₂.lower with
  | some l₂ =>
    by_cases hbl₂ : b < l₂
    · rw [mind_eq_lower_sub hl₂ hbl₂]
      obtain ⟨l₁, hl₁, hle⟩ := hsub.1 l₂ hl₂
      rw [mind_eq_lower_sub hl₁ (lt_of_lt_of_le hbl₂ hle)]
      linarith
    · cases hu₂ : bin₂.upper with
      | some u₂ =>
        by_cases hub₂ : u₂ < b
        · rw [mind_eq_sub_upper hu₂ hub₂]
          obtain ⟨u₁, hu₁, hle⟩ := hsub.2 u₂ hu₂
          rw [mind_eq_sub_upper hu₁ (lt_of_le_of_lt hle hub₂)]
          linarith
        · have hmem : bin₂.Contains b := by
            refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
            · rw [hl₂] at hl; cases hl; linarith
            · rw [hu₂] at hu; cases hu; linarith
          rw [mind_eq_zero_of_contains hmem]
          exact mind_nonneg bin₁ b
      | none =>
        have hmem : bin₂.Contains b := by
          refine ⟨fun l hl ↦ ?_, fun u hu ↦ by rw [hu₂] at hu; cases hu⟩
          rw [hl₂] at hl; cases hl; linarith
        rw [mind_eq_zero_of_contains hmem]
        exact mind_nonneg bin₁ b
  | none =>
    cases hu₂ : bin₂.upper with
    | some u₂ =>
      by_cases hub₂ : u₂ < b
      · rw [mind_eq_sub_upper hu₂ hub₂]
        obtain ⟨u₁, hu₁, hle⟩ := hsub.2 u₂ hu₂
        rw [mind_eq_sub_upper hu₁ (lt_of_le_of_lt hle hub₂)]
        linarith
      · have hmem : bin₂.Contains b := by
          refine ⟨fun l hl ↦ (by rw [hl₂] at hl; cases hl), fun u hu ↦ ?_⟩
          rw [hu₂] at hu; cases hu; linarith
        rw [mind_eq_zero_of_contains hmem]
        exact mind_nonneg bin₁ b
    | none =>
      have hmem : bin₂.Contains b :=
        ⟨fun l hl ↦ (by rw [hl₂] at hl; cases hl), fun u hu ↦ (by rw [hu₂] at hu; cases hu)⟩
      rw [mind_eq_zero_of_contains hmem]
      exact mind_nonneg bin₁ b

/-- Counterexample showing why out-of-sample quantization (`alg:mcb` learns from a `1%` subsample,
`main.tex:347, 393`) requires unbounded outermost bins `(-∞, β_1)` and `[β_{α-1}, +∞)`: clamping
an out-of-sample value `a > hi` into a bounded bin `[lo, hi]` violates `mind bin b ≤ |a - b|`. -/
theorem not_lowerBound_of_clamped_finite_bin :
    ∃ (lo hi a b : ℝ) (hle : lo ≤ hi),
      |a - b| < mind (QuantBin.ofFinite lo hi hle) b := by
  refine ⟨0, 1, 2, 2, by norm_num, ?_⟩
  rw [mind_ofFinite]
  norm_num

/-! ### Breakpoint Tables and Symbolic Quantization (`main.tex:266-271`) -/

/-- A monotone breakpoint table defining an alphabet of `α ≥ 1` symbolic bins partitioning `ℝ`:
bin `0` is `(-∞, cut 0)`, interior bin `s` is `[cut (s-1), cut s)`, and bin `α-1` is
`[cut (α-2), +∞)`. -/
@[ext]
structure BreakpointTable (α : ℕ) where
  /-- Alphabet size is at least `1`. -/
  hα : 1 ≤ α
  /-- Sorted interior breakpoints `β(1) ≤ … ≤ β(α - 1)`. -/
  cut : Fin (α - 1) → ℝ
  /-- Monotonicity of breakpoints. -/
  mono : Monotone cut

/-- The quantization interval associated with symbol `s : Fin α`. -/
def BreakpointTable.binOfSymbol {α : ℕ} (T : BreakpointTable α) (s : Fin α) : QuantBin where
  lower := if h0 : 0 < s.val then some (T.cut ⟨s.val - 1, by have := s.isLt; omega⟩) else none
  upper := if hlt : s.val + 1 < α then some (T.cut ⟨s.val, by omega⟩) else none
  valid := by
    intro l u hl hu
    split_ifs at hl with h0
    split_ifs at hu with hlt
    cases hl
    cases hu
    exact T.mono (show (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin (α - 1)) ≤
      ⟨s.val, by omega⟩ by change s.val - 1 ≤ s.val; omega)

/-- Lower breakpoint of `binOfSymbol` for any positive symbol index `s > 0`. -/
theorem BreakpointTable.binOfSymbol_lower_of_pos {α : ℕ} (T : BreakpointTable α) {s : Fin α}
    (h0 : 0 < s.val) :
    (T.binOfSymbol s).lower = some (T.cut ⟨s.val - 1, by have := s.isLt; omega⟩) := by
  simp [BreakpointTable.binOfSymbol, h0]

/-- Upper breakpoint of `binOfSymbol` for any non-maximal symbol index `s + 1 < α`. -/
theorem BreakpointTable.binOfSymbol_upper_of_lt {α : ℕ} (T : BreakpointTable α) {s : Fin α}
    (hlt : s.val + 1 < α) :
    (T.binOfSymbol s).upper = some (T.cut ⟨s.val, by omega⟩) := by
  simp [BreakpointTable.binOfSymbol, hlt]

/-- Quantize any real number `x : ℝ` into its unique symbol `s : Fin α` by counting breakpoints
`≤ x`. -/
noncomputable def BreakpointTable.quantize {α : ℕ} (T : BreakpointTable α) (x : ℝ) : Fin α := by
  classical
  let k := (Finset.univ.filter fun i : Fin (α - 1) ↦ T.cut i ≤ x).card
  refine ⟨k, ?_⟩
  have hle : k ≤ α - 1 := by
    calc k ≤ (Finset.univ : Finset (Fin (α - 1))).card := Finset.card_filter_le _ _
      _ = α - 1 := by simp
  have hα := T.hα
  omega

private lemma mem_downward_closed_iff_lt_card {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ a b : Fin m, a ≤ b → b ∈ S → a ∈ S) (j : Fin m) :
    j ∈ S ↔ j.val < S.card := by
  constructor
  · intro hj
    have hsub : Finset.univ.filter (fun i : Fin m ↦ i.val ≤ j.val) ⊆ S := by
      intro i hi
      exact hdown i j (Finset.mem_filter.mp hi).2 hj
    have hcard : (Finset.univ.filter (fun i : Fin m ↦ i.val ≤ j.val)).card = j.val + 1 := by
      let f : Fin (j.val + 1) → Fin m := fun r ↦ ⟨r.val, by have := r.isLt; have := j.isLt; omega⟩
      have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin m ↦ i.val ≤ j.val) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩; exact Nat.lt_succ_iff.mp r.isLt
        · intro hi; exact ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, Fin.ext rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hv : a.val = b.val := congrArg (Fin.val (n := m)) hab
        exact Fin.ext hv
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega
  · intro hlt
    by_contra hj
    have hsub : S ⊆ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hj (hdown j i (not_lt.mp hge) hi)
    have hcard : (Finset.univ.filter (fun i : Fin m ↦ i.val < j.val)).card = j.val := by
      let f : Fin j.val → Fin m := fun r ↦ ⟨r.val, by have := r.isLt; have := j.isLt; omega⟩
      have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩; exact r.isLt
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hv : a.val = b.val := congrArg (Fin.val (n := m)) hab
        exact Fin.ext hv
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega

/-- Unconditional half-open bin membership: for every `x : ℝ`, `T.quantize x` maps `x` into a bin
containing `x` in the half-open sense (`main.tex:267-271`). -/
theorem BreakpointTable.containsHalfOpen_quantize {α : ℕ} (T : BreakpointTable α) (x : ℝ) :
    (T.binOfSymbol (T.quantize x)).ContainsHalfOpen x := by
  classical
  let S : Finset (Fin (α - 1)) := Finset.univ.filter fun i : Fin (α - 1) ↦ T.cut i ≤ x
  have hdown : ∀ a b : Fin (α - 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, (T.mono hab).trans hb.2⟩
  have hq : (T.quantize x).val = S.card := by
    simp [BreakpointTable.quantize, S]
  rw [QuantBin.containsHalfOpen_iff]
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [BreakpointTable.binOfSymbol] at hl
    split_ifs at hl with h0
    cases hl
    have hmem : (⟨(T.quantize x).val - 1, by have := (T.quantize x).isLt; omega⟩ : Fin (α - 1))
        ∈ S := by
      rw [mem_downward_closed_iff_lt_card S hdown]
      dsimp
      omega
    exact (Finset.mem_filter.mp hmem).2
  · simp only [BreakpointTable.binOfSymbol] at hu
    split_ifs at hu with hlt
    cases hu
    have hnot : (⟨(T.quantize x).val, by omega⟩ : Fin (α - 1)) ∉ S := by
      rw [mem_downward_closed_iff_lt_card S hdown]
      dsimp
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot

/-- Unconditional closed bin membership for `T.quantize x`. -/
theorem BreakpointTable.contains_quantize {α : ℕ} (T : BreakpointTable α) (x : ℝ) :
    (T.binOfSymbol (T.quantize x)).Contains x :=
  (T.containsHalfOpen_quantize x).contains

/-- Single-coordinate quantization lower bound for any `BreakpointTable`:
`mind (T.binOfSymbol (T.quantize a)) b ≤ |a - b|`. -/
theorem BreakpointTable.mind_quantize_le_abs_sub {α : ℕ} (T : BreakpointTable α) (a b : ℝ) :
    mind (T.binOfSymbol (T.quantize a)) b ≤ |a - b| :=
  mind_le_abs_sub (T.contains_quantize a) b

/-- Table `T₂` refines `T₁` if every breakpoint of `T₁` also appears in `T₂`. -/
def BreakpointTable.Refines {α₁ α₂ : ℕ} (T₂ : BreakpointTable α₂) (T₁ : BreakpointTable α₁) :
    Prop :=
  ∀ i : Fin (α₁ - 1), ∃ j : Fin (α₂ - 1), T₂.cut j = T₁.cut i

/-- Characterization of `BreakpointTable.Refines`. -/
theorem BreakpointTable.refines_iff {α₁ α₂ : ℕ} (T₂ : BreakpointTable α₂)
    (T₁ : BreakpointTable α₁) :
    T₂.Refines T₁ ↔ ∀ i : Fin (α₁ - 1), ∃ j : Fin (α₂ - 1), T₂.cut j = T₁.cut i := by
  rfl

/-- If `T₂` refines `T₁`, then for every `x : ℝ`, the quantized bin of `x` under `T₂` is a
sub-bin of its quantized bin under `T₁`. -/
theorem BreakpointTable.subBin_quantize_of_refines {α₁ α₂ : ℕ} {T₂ : BreakpointTable α₂}
    {T₁ : BreakpointTable α₁} (href : T₂.Refines T₁) (x : ℝ) :
    (T₂.binOfSymbol (T₂.quantize x)).SubBin (T₁.binOfSymbol (T₁.quantize x)) := by
  classical
  let S₂ : Finset (Fin (α₂ - 1)) := Finset.univ.filter fun j : Fin (α₂ - 1) ↦ T₂.cut j ≤ x
  have hdown₂ : ∀ a b : Fin (α₂ - 1), a ≤ b → b ∈ S₂ → a ∈ S₂ := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, (T₂.mono hab).trans hb.2⟩
  have hq₂ : (T₂.quantize x).val = S₂.card := by simp [BreakpointTable.quantize, S₂]
  have hx₁ := T₁.containsHalfOpen_quantize x
  rw [QuantBin.subBin_iff]
  refine ⟨fun l₁ hl₁ ↦ ?_, fun u₁ hu₁ ↦ ?_⟩
  · have hl₁x : l₁ ≤ x := hx₁.1 l₁ hl₁
    simp only [BreakpointTable.binOfSymbol] at hl₁
    split_ifs at hl₁ with h0₁
    cases hl₁
    obtain ⟨j, hj⟩ := href ⟨(T₁.quantize x).val - 1, by have := (T₁.quantize x).isLt; omega⟩
    have hj_mem : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hl₁x⟩
    have hj_lt : j.val < S₂.card := (mem_downward_closed_iff_lt_card S₂ hdown₂ j).mp hj_mem
    have h0₂ : 0 < (T₂.quantize x).val := by omega
    refine ⟨T₂.cut ⟨(T₂.quantize x).val - 1, by have := (T₂.quantize x).isLt; omega⟩, ?_, ?_⟩
    · simp [BreakpointTable.binOfSymbol, h0₂]
    · rw [← hj]
      exact T₂.mono (show j ≤ ⟨(T₂.quantize x).val - 1, by have := (T₂.quantize x).isLt; omega⟩ by
        change j.val ≤ (T₂.quantize x).val - 1; omega)
  · have hxu₁ : x < u₁ := hx₁.2 u₁ hu₁
    simp only [BreakpointTable.binOfSymbol] at hu₁
    split_ifs at hu₁ with hlt₁
    cases hu₁
    obtain ⟨j, hj⟩ := href ⟨(T₁.quantize x).val, by omega⟩
    have hj_not : j ∉ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hj.symm ▸ hxu₁
    have hj_ge : S₂.card ≤ j.val :=
      not_lt.mp ((mem_downward_closed_iff_lt_card S₂ hdown₂ j).not.mp hj_not)
    have hlt₂ : (T₂.quantize x).val + 1 < α₂ := by have := j.isLt; omega
    refine ⟨T₂.cut ⟨(T₂.quantize x).val, by omega⟩, ?_, ?_⟩
    · simp [BreakpointTable.binOfSymbol, hlt₂]
    · rw [← hj]
      exact T₂.mono (show (⟨(T₂.quantize x).val, by omega⟩ : Fin (α₂ - 1)) ≤ j by
        change (T₂.quantize x).val ≤ j.val; omega)

/-- Refining a breakpoint table monotonically tightens `mind` (`main.tex:732, 769`). -/
theorem BreakpointTable.mind_quantize_mono_of_refines {α₁ α₂ : ℕ} {T₂ : BreakpointTable α₂}
    {T₁ : BreakpointTable α₁} (href : T₂.Refines T₁) (a b : ℝ) :
    mind (T₁.binOfSymbol (T₁.quantize a)) b ≤ mind (T₂.binOfSymbol (T₂.quantize a)) b :=
  mind_anti_of_subBin (subBin_quantize_of_refines href a) b

/-! ### Equi-Width Binning (`alg:mcb` Step 3, `main.tex:272, 356-360`) -/

/-- Minimum value of a nonempty finite sample `vals : Fin m → ℝ`. -/
noncomputable def sampleMin {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) : ℝ :=
  (Finset.univ.image vals).min' (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

/-- Maximum value of a nonempty finite sample `vals : Fin m → ℝ`. -/
noncomputable def sampleMax {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) : ℝ :=
  (Finset.univ.image vals).max' (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

/-- `sampleMin ≤ sampleMax` on every nonempty finite sample. -/
theorem sampleMin_le_sampleMax {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) :
    sampleMin hm vals ≤ sampleMax hm vals :=
  le_trans (Finset.min'_le _ (vals ⟨0, hm⟩) (Finset.mem_image_of_mem vals (Finset.mem_univ _)))
    (Finset.le_max' _ (vals ⟨0, hm⟩) (Finset.mem_image_of_mem vals (Finset.mem_univ _)))

/-- Equi-width breakpoint table learned from a nonempty sample (`alg:mcb` line 10,
`main.tex:272, 359`): places `α - 1` equally spaced interior breakpoints across
`[sampleMin, sampleMax]`. -/
noncomputable def equiWidthBreakpoints {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) (α : ℕ)
    (hα : 1 ≤ α) : BreakpointTable α where
  hα := hα
  cut := fun k ↦
    sampleMin hm vals + ((k.val + 1 : ℝ) / (α : ℝ)) * (sampleMax hm vals - sampleMin hm vals)
  mono := by
    intro i j hij
    have hdiff : 0 ≤ sampleMax hm vals - sampleMin hm vals :=
      sub_nonneg.mpr (sampleMin_le_sampleMax hm vals)
    have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac : (i.val + 1 : ℝ) / (α : ℝ) ≤ (j.val + 1 : ℝ) / (α : ℝ) := by
      apply div_le_div_of_nonneg_right _ hα_pos.le
      exact_mod_cast Nat.add_le_add_right hij 1
    exact add_le_add_right (mul_le_mul_of_nonneg_right hfrac hdiff) _

/-- Consecutive interior breakpoints in `equiWidthBreakpoints` have uniform width
`(sampleMax - sampleMin) / α` (`main.tex:272`). -/
theorem equiWidthBreakpoints_width {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) {α : ℕ} (hα : 1 ≤ α)
    (k : ℕ) (hk : k + 1 < α - 1) :
    (equiWidthBreakpoints hm vals α hα).cut ⟨k + 1, hk⟩ -
      (equiWidthBreakpoints hm vals α hα).cut ⟨k, by omega⟩ =
      (sampleMax hm vals - sampleMin hm vals) / (α : ℝ) := by
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [equiWidthBreakpoints, Nat.cast_add, Nat.cast_one]
  field_simp [hα_ne]
  ring

/-- Doubling the alphabet size `α → 2 * α` refines the equi-width breakpoint table
(formalizing why increasing `|Σ|` in Tables 4–5 / Figure 12 monotonically increases TLB,
`main.tex:734-780`). -/
theorem equiWidthBreakpoints_refines_double {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) {α : ℕ}
    (hα : 1 ≤ α) :
    (equiWidthBreakpoints hm vals (2 * α) (by omega)).Refines
      (equiWidthBreakpoints hm vals α hα) := by
  rw [BreakpointTable.refines_iff]
  intro i
  refine ⟨⟨2 * i.val + 1, by have := i.isLt; omega⟩, ?_⟩
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [equiWidthBreakpoints, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  congr 1
  field_simp [hα_ne]
  ring

/-! ### Variance-Based Feature Selection (`sec:feature_selection`, `alg:mcb` Step 2) -/

/-- Empirical mean of a Fourier feature `f` across a finite dataset `D : Fin m → DataSeries n`. -/
noncomputable def featureMean {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (f : FourierFeature n) : ℝ :=
  TauCeti.finiteMean ℝ (fun s : Fin m ↦ featureVal (D s) f)

/-- Empirical variance `VAR(DFT(D))_f` of a Fourier feature `f` across dataset `D`
(`main.tex:290-292, 352`). -/
noncomputable def featureVariance {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (f : FourierFeature n) : ℝ :=
  TauCeti.finiteMean ℝ (fun s : Fin m ↦ (featureVal (D s) f - featureMean D f) ^ 2)

/-- `featureVariance` is always nonnegative. -/
theorem featureVariance_nonneg {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (f : FourierFeature n) :
    0 ≤ featureVariance D f := by
  rw [featureVariance, TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [smul_eq_mul]
  positivity

/-- Variance-based `k-argmax` feature selection (`main.tex:290, 352`): sorts candidate features in
descending order of empirical variance and retains the top `l`. -/
noncomputable def selectTopVarianceFeatures {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (cand : List (FourierFeature n)) (l : ℕ) : List (FourierFeature n) := by
  classical
  exact (cand.mergeSort (fun f₁ f₂ ↦ decide (featureVariance D f₂ ≤ featureVariance D f₁))).take l

/-- `selectTopVarianceFeatures` returns `min l cand.length` features. -/
theorem selectTopVarianceFeatures_length {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (cand : List (FourierFeature n)) (l : ℕ) :
    (selectTopVarianceFeatures D cand l).length = min l cand.length := by
  classical
  simp [selectTopVarianceFeatures, List.length_take, List.length_mergeSort]

/-- `selectTopVarianceFeatures` preserves duplicate-freeness. -/
theorem selectTopVarianceFeatures_nodup {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    {cand : List (FourierFeature n)} (hnd : cand.Nodup) (l : ℕ) :
    (selectTopVarianceFeatures D cand l).Nodup := by
  classical
  unfold selectTopVarianceFeatures
  have hperm := List.mergeSort_perm cand
    (fun f₁ f₂ ↦ decide (featureVariance D f₂ ≤ featureVariance D f₁))
  exact (hperm.nodup_iff.mpr hnd).take

/-- Every selected feature comes from the candidate list `cand`. -/
theorem selectTopVarianceFeatures_subset {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (cand : List (FourierFeature n)) (l : ℕ) {f : FourierFeature n}
    (hf : f ∈ selectTopVarianceFeatures D cand l) :
    f ∈ cand := by
  classical
  unfold selectTopVarianceFeatures at hf
  have hmem := List.mem_of_mem_take hf
  exact (List.mergeSort_perm cand _).subset hmem

/-- `k-argmax` optimality (`main.tex:290, 352`): every selected feature has empirical variance at
least as large as every unselected candidate feature. -/
theorem selectTopVarianceFeatures_ge {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    (cand : List (FourierFeature n)) (l : ℕ)
    {f_sel f_rem : FourierFeature n}
    (hsel : f_sel ∈ selectTopVarianceFeatures D cand l)
    (hrem_cand : f_rem ∈ cand)
    (hrem_not : f_rem ∉ selectTopVarianceFeatures D cand l) :
    featureVariance D f_rem ≤ featureVariance D f_sel := by
  classical
  let leR : FourierFeature n → FourierFeature n → Bool :=
    fun f₁ f₂ ↦ decide (featureVariance D f₂ ≤ featureVariance D f₁)
  let sorted := cand.mergeSort leR
  have hperm : sorted.Perm cand := List.mergeSort_perm cand leR
  have hsorted : sorted.Pairwise (fun a b ↦ leR a b = true) := by
    refine List.pairwise_mergeSort (le := leR) ?_ ?_ cand
    · intro a b c hab hbc
      simp only [leR, decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab
    · intro a b
      simp only [leR, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (featureVariance D b) (featureVariance D a)
  have hsel_take : f_sel ∈ sorted.take l := hsel
  have hrem_sorted : f_rem ∈ sorted := hperm.mem_iff.mpr hrem_cand
  have hrem_drop : f_rem ∈ sorted.drop l := by
    have hsplit : sorted = sorted.take l ++ sorted.drop l := (List.take_append_drop l sorted).symm
    rw [hsplit, List.mem_append] at hrem_sorted
    exact hrem_sorted.resolve_left hrem_not
  have hpair : (sorted.take l ++ sorted.drop l).Pairwise (fun a b ↦ leR a b = true) := by
    rwa [List.take_append_drop]
  have hrel := (List.pairwise_append.mp hpair).2.2 f_sel hsel_take f_rem hrem_drop
  simp only [leR, decide_eq_true_eq] at hrel
  exact hrel

/-- Sum-of-variances optimality: the top-`l` features selected by `selectTopVarianceFeatures`
achieve maximum total variance among all `l`-element subsets of `cand.toFinset`. -/
theorem selectTopVarianceFeatures_sum_var_ge {n m : ℕ} [NeZero n] (D : Fin m → DataSeries n)
    {cand : List (FourierFeature n)} (hnd : cand.Nodup) {l : ℕ} (hl : l ≤ cand.length)
    {T : Finset (FourierFeature n)} (hTsub : T ⊆ cand.toFinset) (hTcard : T.card = l) :
    ∑ f ∈ T, featureVariance D f ≤
      ∑ f ∈ (selectTopVarianceFeatures D cand l).toFinset, featureVariance D f := by
  classical
  let S : Finset (FourierFeature n) := (selectTopVarianceFeatures D cand l).toFinset
  have hScard : S.card = l := by
    rw [List.toFinset_card_of_nodup (selectTopVarianceFeatures_nodup D hnd l),
      selectTopVarianceFeatures_length, Nat.min_eq_left hl]
  have hcard_diff : (T \ S).card = (S \ T).card := by
    have h1 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
    have h2 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hdiff_le : ∑ f ∈ T \ S, featureVariance D f ≤ ∑ f ∈ S \ T, featureVariance D f := by
    by_cases hne : (S \ T).Nonempty
    · let thresh := (S \ T).inf' hne (featureVariance D)
      have hle_thresh : ∀ f ∈ T \ S, featureVariance D f ≤ thresh := by
        intro f hf
        rw [Finset.le_inf'_iff]
        intro g hg
        have hf_cand : f ∈ cand := List.mem_toFinset.mp (hTsub (Finset.mem_sdiff.mp hf).1)
        have hf_notS : f ∉ selectTopVarianceFeatures D cand l := by
          intro hmem
          exact (Finset.mem_sdiff.mp hf).2 (List.mem_toFinset.mpr hmem)
        have hg_S : g ∈ selectTopVarianceFeatures D cand l :=
          List.mem_toFinset.mp (Finset.mem_sdiff.mp hg).1
        exact selectTopVarianceFeatures_ge D cand l hg_S hf_cand hf_notS
      have hge_thresh : ∀ g ∈ S \ T, thresh ≤ featureVariance D g :=
        fun g hg ↦ Finset.inf'_le (featureVariance D) hg
      calc ∑ f ∈ T \ S, featureVariance D f
          ≤ ∑ _f ∈ T \ S, thresh := Finset.sum_le_sum hle_thresh
        _ = (T \ S).card • thresh := Finset.sum_const thresh
        _ = (S \ T).card • thresh := by rw [hcard_diff]
        _ = ∑ _g ∈ S \ T, thresh := (Finset.sum_const thresh).symm
        _ ≤ ∑ g ∈ S \ T, featureVariance D g := Finset.sum_le_sum hge_thresh
    · have hST_empty : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hTS_empty : T \ S = ∅ := Finset.card_eq_zero.mp (by rw [hcard_diff, hST_empty]; rfl)
      simp [hST_empty, hTS_empty]
  have hTsplit : ∑ f ∈ T, featureVariance D f =
      (∑ f ∈ T \ S, featureVariance D f) + ∑ f ∈ T ∩ S, featureVariance D f := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hSsplit : ∑ f ∈ S, featureVariance D f =
      (∑ f ∈ S \ T, featureVariance D f) + ∑ f ∈ S ∩ T, featureVariance D f := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  rw [hTsplit, hSsplit, Finset.inter_comm]
  linarith

/-! ### Algorithms 1 & 2 (`alg:mcb`, `alg:sfa_transform`) and SFA LBD (`eq:dftsax2`) -/

/-- A learned SFA quantization model of word length `l` and alphabet size `α` for data series of
length `n`, storing `l` distinct half-spectrum Fourier features and one breakpoint table per
feature (`alg:mcb`, `main.tex:339-365`). -/
@[ext]
structure SFAModel (n l α : ℕ) where
  /-- Selected distinct half-spectrum Fourier features (`best_l` in `alg:mcb`). -/
  features : Fin l → FourierFeature n
  /-- Distinctness of selected features (ensuring no Parseval double-counting). -/
  features_injective : Function.Injective features
  /-- Learned breakpoint table per feature (`bins` in `alg:mcb`). -/
  tables : Fin l → BreakpointTable α

/-- Finset of Fourier features selected by an `SFAModel`. -/
def SFAModel.featureFinset {n l α : ℕ} (model : SFAModel n l α) : Finset (FourierFeature n) :=
  Finset.univ.image model.features

/-- Characterization of `SFAModel.featureFinset` as the image of `model.features`. -/
theorem SFAModel.featureFinset_eq_image {n l α : ℕ} (model : SFAModel n l α) :
    model.featureFinset = Finset.univ.image model.features := by
  rfl

/-- Algorithm 1 (`alg:mcb`, `main.tex:339-365`): MCB Quantization.
Given a nonempty subsample `X_sub`, duplicate-free candidate list `cand`, word length
`l ≤ cand.length`, and alphabet size `α ≥ 1`, selects the `l` highest-variance Fourier features
and learns equi-width quantization bins for each selected feature. -/
noncomputable def mcbQuantization {n m l α : ℕ} [NeZero n] (hm : 0 < m)
    (X_sub : Fin m → DataSeries n) (cand : List (FourierFeature n)) (hnd : cand.Nodup)
    (hl : l ≤ cand.length) (hα : 1 ≤ α) : SFAModel n l α :=
  let sel := selectTopVarianceFeatures X_sub cand l
  have hlen : sel.length = l := by
    rw [selectTopVarianceFeatures_length, Nat.min_eq_left hl]
  let feats : Fin l → FourierFeature n := fun j ↦ sel.get (Fin.cast hlen.symm j)
  { features := feats
    features_injective := by
      intro i j hij
      have hnd_sel : sel.Nodup := selectTopVarianceFeatures_nodup X_sub hnd l
      have hcast := (List.nodup_iff_injective_get.mp hnd_sel) hij
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    tables := fun j ↦ equiWidthBreakpoints hm (fun s ↦ featureVal (X_sub s) (feats j)) α hα }

/-- An SFA symbolic word of length `l` over alphabet `Fin α`. -/
abbrev SFAWord (l α : ℕ) := Fin l → Fin α

/-- Algorithm 2 (`alg:sfa_transform`, `main.tex:369-386`): SFA Transform.
Transforms a single data series `T` using the learned `SFAModel`, retaining its selected Fourier
coefficients and quantizing each into a symbol of `Fin α`. -/
noncomputable def sfaTransform {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (T : DataSeries n) : SFAWord l α :=
  fun j ↦ (model.tables j).quantize (featureVal T (model.features j))

/-- Coordinate evaluation of `sfaTransform`. -/
theorem sfaTransform_apply {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (T : DataSeries n) (j : Fin l) :
    sfaTransform model T j = (model.tables j).quantize (featureVal T (model.features j)) := by
  rfl

/-- Equation (`eq:dftsax2`, `main.tex:307-310`): squared SFA Euclidean lower-bounding distance
between an indexed SFA word `word` and the DFT representation of query series `B`. -/
noncomputable def sfaLbdSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) : ℝ :=
  ∑ j : Fin l,
    featureWeight n (model.features j) *
      mind ((model.tables j).binOfSymbol (word j)) (featureVal B (model.features j)) ^ 2

/-- Sum expansion of `sfaLbdSq`. -/
theorem sfaLbdSq_eq_sum {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) :
    sfaLbdSq model word B =
      ∑ j : Fin l,
        featureWeight n (model.features j) *
          mind ((model.tables j).binOfSymbol (word j)) (featureVal B (model.features j)) ^ 2 := by
  rfl

/-- Unsquared SFA Euclidean lower-bounding distance `d_{SFA}(A', B')`. -/
noncomputable def sfaLbd {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) : ℝ :=
  Real.sqrt (sfaLbdSq model word B)

/-- `sfaLbdSq` is always nonnegative. -/
theorem sfaLbdSq_nonneg {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) :
    0 ≤ sfaLbdSq model word B :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (featureWeight_nonneg n _) (sq_nonneg _)

/-- `sfaLbd` is always nonnegative. -/
theorem sfaLbd_nonneg {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) :
    0 ≤ sfaLbd model word B :=
  Real.sqrt_nonneg _

/-- SFA LBD lower-bounds the corresponding feature-selected DFT LBD (`main.tex:305-310`). -/
theorem sfaLbdSq_le_selectedDftLbdSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (A B : DataSeries n) :
    sfaLbdSq model (sfaTransform model A) B ≤
      selectedDftLbdSq model.featureFinset A B := by
  rw [sfaLbdSq_eq_sum, selectedDftLbdSq_eq_sum, SFAModel.featureFinset,
    Finset.sum_image (fun i _ j _ h ↦ model.features_injective h)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (featureWeight_nonneg n (model.features j))
  exact mind_sq_le_sq_sub ((model.tables j).contains_quantize (featureVal A (model.features j))) _

/-- Main SFA Euclidean Lower Bounding Theorem (`eq:dftsax2`, `main.tex:309`):
`d_{SFA}^2(SFA(A), DFT(B)) ≤ d_{ED}^2(A, B)` for all data series `A, B` and any learned
`SFAModel` (including any output of Algorithm 1 `mcbQuantization`). -/
theorem sfaLbdSq_le_edSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (A B : DataSeries n) :
    sfaLbdSq model (sfaTransform model A) B ≤ edSq A B :=
  (sfaLbdSq_le_selectedDftLbdSq model A B).trans (selectedDftLbdSq_le_edSq _ A B)

/-- Unsquared SFA Euclidean lower bound: `d_{SFA}(SFA(A), DFT(B)) ≤ d_{ED}(A, B)`. -/
theorem sfaLbd_le_ed {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (A B : DataSeries n) :
    sfaLbd model (sfaTransform model A) B ≤ ed A B := by
  rw [sfaLbd, ed_eq_sqrt_edSq]
  exact Real.sqrt_le_sqrt (sfaLbdSq_le_edSq model A B)

/-- SFA with `sfaLbd` satisfies the asymmetric Lower Bounding Distance property
(`Definition 4`, `main.tex:134-139, 305-310`) for Euclidean distance. -/
theorem sfaLbd_isAsymLowerBoundingDistance {n l α : ℕ} [NeZero n] (model : SFAModel n l α) :
    IsAsymLowerBoundingDistance (sfaTransform model) id ed (sfaLbd model) := by
  rw [isAsymLowerBoundingDistance_iff]
  intro A B
  exact sfaLbd_le_ed model A B

/-- SFA lower-bounds z-normalized Euclidean distance when applied to z-normalized series
(`main.tex:116-122, 309`). -/
theorem sfaLbd_zNormalize_le_zEd {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (A B : DataSeries n) :
    sfaLbd model (sfaTransform model (zNormalize A)) (zNormalize B) ≤ zEd A B := by
  rw [zEd_eq_ed_zNormalize]
  exact sfaLbd_le_ed model (zNormalize A) (zNormalize B)

/-- For z-normalized (zero-mean) series `A` and `B`, any DC (`freq = 0`) summand in `sfaLbdSq`
is `0` and may be omitted (`main.tex:304, 312`). -/
theorem sfaLbdSq_dc_term_eq_zero {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    {A B : DataSeries n} (hA : seriesMean A = 0) (hB : seriesMean B = 0)
    {j : Fin l} (hj : (model.features j).freq.val = 0) :
    mind ((model.tables j).binOfSymbol (sfaTransform model A j))
        (featureVal B (model.features j)) = 0 := by
  have hfreq : (model.features j).freq = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := Fin.ext hj
  have hfA : featureVal A (model.features j) = 0 :=
    featureVal_eq_zero_of_dft_eq_zero
      (by rw [hfreq]; exact unitaryDft_zero_of_seriesMean_eq_zero hA)
  have hfB : featureVal B (model.features j) = 0 :=
    featureVal_eq_zero_of_dft_eq_zero
      (by rw [hfreq]; exact unitaryDft_zero_of_seriesMean_eq_zero hB)
  rw [sfaTransform_apply, hfA, hfB]
  exact mind_eq_zero_of_contains ((model.tables j).contains_quantize 0)

/-- Refinement monotonicity for `sfaLbdSq`: refining every breakpoint table on the same feature
set monotonically increases `sfaLbdSq` (`main.tex:732, 769`). -/
theorem sfaLbdSq_mono_of_refines {n l α₁ α₂ : ℕ} [NeZero n]
    {m₁ : SFAModel n l α₁} {m₂ : SFAModel n l α₂}
    (hfeat : m₁.features = m₂.features)
    (href : ∀ j : Fin l, (m₂.tables j).Refines (m₁.tables j))
    (A B : DataSeries n) :
    sfaLbdSq m₁ (sfaTransform m₁ A) B ≤ sfaLbdSq m₂ (sfaTransform m₂ A) B := by
  rw [sfaLbdSq_eq_sum, sfaLbdSq_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hfeat]
  refine mul_le_mul_of_nonneg_left ?_ (featureWeight_nonneg n (m₂.features j))
  have hle := BreakpointTable.mind_quantize_mono_of_refines (href j)
    (featureVal A (m₂.features j)) (featureVal B (m₂.features j))
  have h0 := mind_nonneg ((m₁.tables j).binOfSymbol ((m₁.tables j).quantize
    (featureVal A (m₂.features j)))) (featureVal B (m₂.features j))
  rw [sfaTransform_apply, sfaTransform_apply, hfeat]
  exact sq_le_sq' (by linarith) hle

/-- Refinement monotonicity for Tightness of Lower Bound (`main.tex:732, 769`): refining the
breakpoint tables (for example, doubling the alphabet size `α → 2α` in equi-width MCB)
monotonically increases TLB. -/
theorem tlb_mono_of_refines {n l α₁ α₂ : ℕ} [NeZero n]
    {m₁ : SFAModel n l α₁} {m₂ : SFAModel n l α₂}
    (hfeat : m₁.features = m₂.features)
    (href : ∀ j : Fin l, (m₂.tables j).Refines (m₁.tables j))
    {A B : DataSeries n} (hed : 0 < ed A B) :
    tightnessOfLowerBound (sfaLbd m₁ (sfaTransform m₁ A) B) (ed A B) ≤
      tightnessOfLowerBound (sfaLbd m₂ (sfaTransform m₂ A) B) (ed A B) := by
  refine tightnessOfLowerBound_mono ?_ hed
  rw [sfaLbd, sfaLbd]
  exact Real.sqrt_le_sqrt (sfaLbdSq_mono_of_refines hfeat href A B)

end Papers.arxiv_2411_17483
