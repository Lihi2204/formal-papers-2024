module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Banach Sequence Spaces, Strict Monotonicity, and Order Continuity

Core foundational definitions and theorems for `arXiv:2411.09430` (*Direct sums and abstract
Kadets--Klee properties* by Tomasz Kiwerski and Paweł Kolwicz): Banach sequence spaces over an
index type `Γ`, localized strict monotonicity `SM(γ₀)` and its geometric convexity lemma, and
sequential order continuity `OC`.

## Main declarations

- `Papers.«arxiv-2411.09430».IsBanachSequenceSpace`, `seqSingle`, `seqEvalCLM`, `seqRestrictCLM`,
  `exists_subseq_abs_sub_le_smul`, `instIsBanachSequenceSpaceLp`
- `Papers.«arxiv-2411.09430».IsStrictlyMonotoneAt`, `IsStrictlyMonotone`,
  `isStrictlyMonotone_iff_forall`, `isStrictlyMonotoneAt_iff_zero`,
  `exists_norm_eq_one_of_not_isStrictlyMonotoneAt`, `isStrictlyMonotone_lp`
- `Papers.«arxiv-2411.09430».IsSeqOrderContinuous`, `isSeqOrderContinuous_iff_cofinite_tail`,
  `tendsto_of_abs_le_of_pointwise`, `exists_finset_exhaustion_tendsto_seq`,
  `isSeqOrderContinuous_lp`

## Source correspondence

- `main.tex` §2.b--2.c (lines 482--661).
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Banach sequence spaces over an arbitrary index set -/

/-- A real Banach space `E` coerced to scalar functions `Γ → ℝ` is a *Banach sequence space*
(Köthe sequence space over counting measure on `Γ`) if coordinate evaluation is `ℝ`-linear and
separates points, finite subset indicators belong to `E`, and `E` has the solid ideal property. -/
class IsBanachSequenceSpace (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop where
  /-- Elements of `E` are determined by their coordinates on `Γ`. -/
  ext : ∀ x y : E, (∀ γ, x γ = y γ) → x = y
  /-- Addition in `E` is computed coordinatewise. -/
  coe_add : ∀ x y : E, ∀ γ, (x + y) γ = x γ + y γ
  /-- Real scalar multiplication in `E` is computed coordinatewise. -/
  coe_smul : ∀ (c : ℝ) (x : E) (γ : Γ), (c • x) γ = c * x γ
  /-- Every finite subset `F ⊆ Γ` has its characteristic function in `E`. -/
  mem_finsetIndicator : ∀ F : Finset Γ, ∃ e : E, ∀ γ, e γ = (F : Set Γ).indicator 1 γ
  /-- Solid ideal property: coordinatewise modulus domination preserves membership and norm. -/
  solid : ∀ (x : E) (y : Γ → ℝ), (∀ γ, |y γ| ≤ |x γ|) → ∃ z : E, (∀ γ, z γ = y γ) ∧ ‖z‖ ≤ ‖x‖

/-- Coordinatewise nonnegativity of an element in a sequence space (`x ∈ E_+`). -/
def IsSeqNonneg (Γ : Type*) {E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] (x : E) : Prop := ∀ γ, 0 ≤ x γ
@[simp, grind =] theorem isSeqNonneg_iff {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] {x : E} :
    IsSeqNonneg Γ x ↔ ∀ γ : Γ, 0 ≤ x γ := by rfl
/-- Coordinatewise order comparison `x(γ) ≤ y(γ)` for all `γ ∈ Γ`. -/
def SeqLe (Γ : Type*) {E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] (x y : E) : Prop := ∀ γ, x γ ≤ y γ
@[simp, grind =] theorem seqLe_iff {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] {x y : E} :
    SeqLe Γ x y ↔ ∀ γ : Γ, x γ ≤ y γ := by rfl
/-- Coordinatewise disjointness `min |x(γ)| |y(γ)| = 0` for all `γ ∈ Γ`. -/
def IsSeqDisjoint (Γ : Type*) {E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] (x y : E) : Prop :=
  ∀ γ : Γ, min |x γ| |y γ| = 0
@[simp, grind =] theorem isSeqDisjoint_iff {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] {x y : E} :
    IsSeqDisjoint Γ x y ↔ ∀ γ : Γ, min |x γ| |y γ| = 0 := by rfl
/-- Two elements are coordinatewise disjoint iff at every index at least one vanishes. -/
theorem isSeqDisjoint_iff_eq_zero_or_eq_zero {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)] {x y : E} :
    IsSeqDisjoint Γ x y ↔ ∀ γ : Γ, x γ = 0 ∨ y γ = 0 := by
  simp only [isSeqDisjoint_iff]
  refine forall_congr' fun γ ↦ ⟨fun h ↦ ?_, by rintro (h0 | h0) <;> simp [h0]⟩
  rcases min_cases |x γ| |y γ| with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    [exact .inl (abs_eq_zero.mp (h1.symm.trans h)); exact .inr (abs_eq_zero.mp (h1.symm.trans h))]

section BanachSequenceSpaceAPI
variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

@[scoped simp, grind =] theorem coe_add (x y : E) (γ : Γ) : (x + y) γ = x γ + y γ :=
  IsBanachSequenceSpace.coe_add (Γ := Γ) x y γ
@[scoped simp, grind =] theorem coe_smul (c : ℝ) (x : E) (γ : Γ) : (c • x) γ = c * x γ :=
  IsBanachSequenceSpace.coe_smul (Γ := Γ) c x γ
@[scoped simp, grind =] theorem coe_zero (γ : Γ) : (0 : E) γ = 0 := by
  rw [← zero_smul ℝ (0 : E), coe_smul, zero_mul]
@[scoped simp, grind =] theorem coe_neg (x : E) (γ : Γ) : (-x) γ = -x γ := by
  rw [← neg_one_smul ℝ x, coe_smul, neg_one_mul]
@[scoped simp, grind =] theorem coe_sub (x y : E) (γ : Γ) : (x - y) γ = x γ - y γ := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]
@[scoped simp, grind =] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → E) (γ : Γ) :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

/-- Coordinatewise modulus domination implies norm domination in a Banach sequence space. -/
theorem norm_le_of_abs_le {x y : E} (h : ∀ γ : Γ, |x γ| ≤ |y γ|) : ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z, hz, hzn⟩ := IsBanachSequenceSpace.solid y (fun γ ↦ x γ) h
  rwa [IsBanachSequenceSpace.ext (Γ := Γ) z x hz] at hzn
/-- For nonnegative elements, coordinatewise order domination implies norm domination. -/
theorem norm_le_of_seqNonneg_of_seqLe {x y : E} (hx : IsSeqNonneg Γ x) (hxy : SeqLe Γ x y) :
    ‖x‖ ≤ ‖y‖ := norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
  rw [abs_of_nonneg (hx γ), abs_of_nonneg ((hx γ).trans (hxy γ))]; exact hxy γ

variable (Γ E) in
/-- Coordinatewise modulus `|x|` in a Banach sequence space `E`. -/
noncomputable def seqAbs (x : E) : E :=
  (IsBanachSequenceSpace.solid x (fun γ ↦ |x γ|) fun _ ↦ by simp).choose
@[simp, grind =] theorem seqAbs_apply (x : E) (γ : Γ) : seqAbs Γ E x γ = |x γ| :=
  (IsBanachSequenceSpace.solid x (fun γ ↦ |x γ|) fun _ ↦ by simp).choose_spec.1 γ
theorem isSeqNonneg_seqAbs (x : E) : IsSeqNonneg Γ (seqAbs Γ E x) := fun _ ↦ by simp
@[simp, grind =] theorem norm_seqAbs (x : E) : ‖seqAbs Γ E x‖ = ‖x‖ :=
  le_antisymm (norm_le_of_abs_le (Γ := Γ) fun _ ↦ by simp)
    (norm_le_of_abs_le (Γ := Γ) fun _ ↦ by simp)

private lemma abs_max_min_le (x y : E) (γ : Γ) :
    |max (x γ) (y γ)| ≤ |(seqAbs Γ E x + seqAbs Γ E y) γ| ∧
      |min (x γ) (y γ)| ≤ |(seqAbs Γ E x + seqAbs Γ E y) γ| := by
  rw [coe_add, seqAbs_apply, seqAbs_apply]
  refine ⟨by rcases max_choice (x γ) (y γ) with h | h <;> rw [h] <;>
    [exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _);
     exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)],
    by rcases min_choice (x γ) (y γ) with h | h <;> rw [h] <;>
    [exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _);
     exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)]⟩
variable (Γ E) in
/-- Coordinatewise supremum `x ⊔ y` in a Banach sequence space `E`. -/
noncomputable def seqSup (x y : E) : E :=
  (IsBanachSequenceSpace.solid (seqAbs Γ E x + seqAbs Γ E y) (fun γ ↦ max (x γ) (y γ))
    fun γ ↦ (abs_max_min_le x y γ).1).choose
@[simp, grind =] theorem seqSup_apply (x y : E) (γ : Γ) : seqSup Γ E x y γ = max (x γ) (y γ) :=
  (IsBanachSequenceSpace.solid (seqAbs Γ E x + seqAbs Γ E y) (fun γ ↦ max (x γ) (y γ))
    fun γ ↦ (abs_max_min_le x y γ).1).choose_spec.1 γ
variable (Γ E) in
/-- Coordinatewise infimum `x ⊓ y` in a Banach sequence space `E`. -/
noncomputable def seqInf (x y : E) : E :=
  (IsBanachSequenceSpace.solid (seqAbs Γ E x + seqAbs Γ E y) (fun γ ↦ min (x γ) (y γ))
    fun γ ↦ (abs_max_min_le x y γ).2).choose
@[simp, grind =] theorem seqInf_apply (x y : E) (γ : Γ) : seqInf Γ E x y γ = min (x γ) (y γ) :=
  (IsBanachSequenceSpace.solid (seqAbs Γ E x + seqAbs Γ E y) (fun γ ↦ min (x γ) (y γ))
    fun γ ↦ (abs_max_min_le x y γ).2).choose_spec.1 γ
variable (Γ E) in
/-- Characteristic function `1_F ∈ E` of a finite subset `F : Finset Γ`. -/
noncomputable def seqFinsetIndicator (F : Finset Γ) : E :=
  (IsBanachSequenceSpace.mem_finsetIndicator F).choose
@[simp, grind =] theorem seqFinsetIndicator_apply (F : Finset Γ) (γ : Γ) [Decidable (γ ∈ F)] :
    seqFinsetIndicator Γ E F γ = if γ ∈ F then 1 else 0 := by
  have h := (IsBanachSequenceSpace.mem_finsetIndicator (E := E) F).choose_spec γ
  change seqFinsetIndicator Γ E F γ = _ at h; rw [h]; by_cases hm : γ ∈ F <;> simp [hm]
variable (Γ E) in
/-- Canonical unit coordinate vector `e_γ ∈ E` supported at `γ ∈ Γ`. -/
noncomputable def seqSingle (γ : Γ) : E := seqFinsetIndicator Γ E {γ}
@[simp, grind =] theorem seqSingle_apply_self (γ : Γ) : seqSingle Γ E γ γ = 1 := by
  classical simp [seqSingle]
theorem seqSingle_apply_ne {γ γ' : Γ} (h : γ' ≠ γ) : seqSingle Γ E γ γ' = 0 := by
  classical simp [seqSingle, h]
theorem seqSingle_apply (γ γ' : Γ) [Decidable (γ' = γ)] :
    seqSingle Γ E γ γ' = if γ' = γ then 1 else 0 := by
  split_ifs with h; exacts [h ▸ seqSingle_apply_self (Γ := Γ) (E := E) γ, seqSingle_apply_ne h]
/-- Every coordinate unit vector `seqSingle Γ E γ` has strictly positive norm. -/
theorem norm_seqSingle_pos (γ : Γ) : 0 < ‖seqSingle Γ E γ‖ :=
  norm_pos_iff.mpr fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) <| by
    simpa using congrArg (fun z : E ↦ z γ) h
/-- Finite subset indicators decompose as finite sums of unit coordinate vectors. -/
theorem seqFinsetIndicator_eq_sum_seqSingle (F : Finset Γ) :
    seqFinsetIndicator Γ E F = ∑ γ ∈ F, seqSingle Γ E γ := by
  classical
  exact IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ' ↦ by simp [seqSingle_apply]
/-- Coordinate evaluation bound `|x γ| * ‖seqSingle Γ E γ‖ ≤ ‖x‖` in any Banach sequence space. -/
theorem abs_apply_mul_norm_seqSingle_le (x : E) (γ : Γ) : |x γ| * ‖seqSingle Γ E γ‖ ≤ ‖x‖ := by
  have hle : ∀ γ', |(x γ • seqSingle Γ E γ) γ'| ≤ |x γ'| := fun γ' ↦ by
    classical
    rw [coe_smul, seqSingle_apply]; split_ifs with h <;> [subst h; skip] <;> simp
  simpa [norm_smul, Real.norm_eq_abs] using norm_le_of_abs_le (Γ := Γ) hle
variable (Γ E) in
/-- Coordinate evaluation at `γ` as a continuous linear functional `E →L[ℝ] ℝ`. -/
noncomputable def seqEvalCLM (γ : Γ) : E →L[ℝ] ℝ :=
  ({ toFun := fun x ↦ x γ, map_add' := fun x y ↦ coe_add x y γ,
     map_smul' := fun _ _ ↦ by simp } : E →ₗ[ℝ] ℝ).mkContinuous ‖seqSingle Γ E γ‖⁻¹ fun x ↦ by
    rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ)]
    exact abs_apply_mul_norm_seqSingle_le x γ
@[simp, grind =] theorem seqEvalCLM_apply (γ : Γ) (x : E) : seqEvalCLM Γ E γ x = x γ := by rfl
theorem norm_seqEvalCLM_le (γ : Γ) : ‖seqEvalCLM Γ E γ‖ ≤ ‖seqSingle Γ E γ‖⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (norm_nonneg _)) _

private noncomputable def mkSolidCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →ₗ[ℝ] (Γ → ℝ)) (ht : ∀ v, ∃ p : E, ‖p‖ ≤ ‖v‖ ∧ ∀ γ, |T v γ| ≤ |p γ|) : V →L[ℝ] E :=
  let hs (v : V) := IsBanachSequenceSpace.solid (ht v).choose (T v) (ht v).choose_spec.2
  ({ toFun := fun v ↦ (hs v).choose
     map_add' := fun x y ↦ IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
       rw [(hs (x + y)).choose_spec.1 γ, coe_add, (hs x).choose_spec.1 γ, (hs y).choose_spec.1 γ,
         map_add, Pi.add_apply]
     map_smul' := fun c x ↦ IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
       rw [(hs (c • x)).choose_spec.1 γ, RingHom.id_apply, coe_smul, (hs x).choose_spec.1 γ,
         map_smul, Pi.smul_apply, smul_eq_mul] } : V →ₗ[ℝ] E).mkContinuous 1 fun v ↦ by
    simpa using (hs v).choose_spec.2.trans (ht v).choose_spec.1
private lemma mkSolidCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →ₗ[ℝ] (Γ → ℝ)) (ht : ∀ v, ∃ p : E, ‖p‖ ≤ ‖v‖ ∧ ∀ γ, |T v γ| ≤ |p γ|) (v : V)
    (γ : Γ) : mkSolidCLM T ht v γ = T v γ :=
  (IsBanachSequenceSpace.solid (ht v).choose (T v) (ht v).choose_spec.2).choose_spec.1 γ
variable (Γ E) in
/-- Contractive coordinate cutoff projection onto a subset `S : Set Γ`. -/
noncomputable def seqRestrictCLM (S : Set Γ) : E →L[ℝ] E :=
  mkSolidCLM ({ toFun := fun x ↦ S.indicator fun γ ↦ x γ
                map_add' := fun x y ↦ funext fun γ ↦ by by_cases h : γ ∈ S <;> simp [h]
                map_smul' := fun c x ↦ funext fun γ ↦ by by_cases h : γ ∈ S <;> simp [h] })
    fun x ↦ ⟨x, le_rfl, fun γ ↦ by by_cases h : γ ∈ S <;> simp [Set.indicator, h]⟩
@[simp, grind =] theorem seqRestrictCLM_apply (S : Set Γ) (x : E) (γ : Γ) [Decidable (γ ∈ S)] :
    seqRestrictCLM Γ E S x γ = if γ ∈ S then x γ else 0 := by
  rw [seqRestrictCLM, mkSolidCLM_apply]; by_cases h : γ ∈ S <;> simp [Set.indicator, h]
theorem seqRestrictCLM_apply_of_mem {S : Set Γ} (x : E) {γ : Γ} (h : γ ∈ S) :
    seqRestrictCLM Γ E S x γ = x γ := by classical simp [h]
theorem seqRestrictCLM_apply_of_notMem {S : Set Γ} (x : E) {γ : Γ} (h : γ ∉ S) :
    seqRestrictCLM Γ E S x γ = 0 := by classical simp [h]
theorem isSeqNonneg_seqRestrictCLM (S : Set Γ) {x : E} (hx : IsSeqNonneg Γ x) :
    IsSeqNonneg Γ (seqRestrictCLM Γ E S x) := fun γ ↦ by
  classical
  rw [seqRestrictCLM_apply]; split_ifs with h; exacts [hx γ, le_rfl]
theorem norm_seqRestrictCLM_apply_le (S : Set Γ) (x : E) : ‖seqRestrictCLM Γ E S x‖ ≤ ‖x‖ :=
  norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    classical
    rw [seqRestrictCLM_apply]; split_ifs <;> simp
theorem norm_seqRestrictCLM_le (S : Set Γ) : ‖seqRestrictCLM Γ E S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_seqRestrictCLM_apply_le S x

theorem seqRestrictCLM_add_compl (S : Set Γ) :
    seqRestrictCLM Γ E S + seqRestrictCLM Γ E Sᶜ = ContinuousLinearMap.id ℝ E := by
  classical
  ext1 x; refine IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, coe_add, seqRestrictCLM_apply, Set.mem_compl_iff,
    ContinuousLinearMap.id_apply]; split_ifs <;> simp

/-- Cutoff onto a finite set `F : Finset Γ` expands as a finite linear combination of `seqSingle`.
-/
theorem seqRestrictCLM_finset_eq_sum (F : Finset Γ) (x : E) :
    seqRestrictCLM Γ E (F : Set Γ) x = ∑ γ ∈ F, x γ • seqSingle Γ E γ := by
  classical
  exact IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun _ ↦ by simp [seqSingle_apply]

/-- Riesz--Fischer subsequence majorization (Kantorovich--Akilov, Lemma 2, p. 97): every sequence
`u : ℕ → E` converging in norm to `x : E` admits a strictly increasing subsequence `u ∘ φ`, a
nonnegative majorant `y : E`, and a decreasing positive null sequence `ε : ℕ → ℝ` such that
`|x γ - u (φ k) γ| ≤ ε k * y γ` for all `k : ℕ` and `γ : Γ`. -/
theorem exists_subseq_abs_sub_le_smul {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (y : E) (ε : ℕ → ℝ), StrictMono φ ∧ IsSeqNonneg Γ y ∧ Antitone ε ∧
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ k γ, |x γ - u (φ k) γ| ≤ ε k * y γ := by
  have hN_ex : ∀ k : ℕ, ∃ N, ∀ n ≥ N, ‖x - u n‖ ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ((1 / 4 : ℝ) ^ k) (pow_pos (by norm_num) k)
    exact ⟨N, fun n hn ↦ by have hd := hN n hn; rw [dist_comm, dist_eq_norm] at hd; exact hd.le⟩
  choose N hN using hN_ex
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hφ_bd : ∀ k, ‖x - u (φ k)‖ ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
    cases k with | zero => exact hN 0 _ le_rfl | succ k => exact hN (k + 1) _ (le_max_right _ _)
  let w : ℕ → E := fun k ↦ ((2 : ℝ) ^ k) • seqAbs Γ E (x - u (φ k))
  have hw_sum : Summable w := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) k), norm_seqAbs]
      exact (mul_le_mul_of_nonneg_left (hφ_bd k) (pow_nonneg (by norm_num) k)).trans_eq
        (by rw [← mul_pow]; norm_num)
  let y : E := ∑' k, w k
  have hy_c : ∀ γ, HasSum (fun k ↦ w k γ) (y γ) := fun γ ↦ by
    simpa using (seqEvalCLM Γ E γ).hasSum hw_sum.hasSum
  have hw_nn : ∀ k γ, 0 ≤ w k γ := fun k γ ↦ by
    rw [coe_smul, seqAbs_apply]; exact mul_nonneg (pow_nonneg (by norm_num) k) (abs_nonneg _)
  refine ⟨φ, y, fun k ↦ (1 / 2 : ℝ) ^ k,
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_succ_le (le_max_left _ _),
    fun γ ↦ (hy_c γ).tsum_eq ▸ tsum_nonneg fun k ↦ hw_nn k γ,
    fun _ _ hmn ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn,
    fun k ↦ pow_pos (by norm_num) k,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun k γ ↦ ?_⟩
  have hle := (hy_c γ).tsum_eq ▸ Summable.le_tsum (hy_c γ).summable k fun j _ ↦ hw_nn j γ
  rw [coe_smul, seqAbs_apply, coe_sub] at hle
  refine (?_ : |x γ - u (φ k) γ| = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k * |x γ - u (φ k) γ|)).trans_le
    (mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) k))
  rw [← mul_assoc, ← mul_pow]; norm_num
end BanachSequenceSpaceAPI

/-- Every real `ℓ^p(Γ)` space (`1 ≤ p ≤ ∞`) is a Banach sequence space. -/
instance instIsBanachSequenceSpaceLp (Γ : Type*) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    IsBanachSequenceSpace Γ (lp (fun _ : Γ ↦ ℝ) p) where
  ext _ _ h := lp.ext (funext h); coe_add _ _ _ := rfl; coe_smul _ _ _ := rfl
  mem_finsetIndicator F := by
    have := Classical.decEq Γ
    refine ⟨∑ γ ∈ F, lp.single p γ (1 : ℝ), fun γ' ↦ ?_⟩
    change (↑(∑ γ ∈ F, lp.single p γ (1 : ℝ)) : Γ → ℝ) γ' = (F : Set Γ).indicator 1 γ'
    rw [lp.coeFn_sum, Finset.sum_apply]; by_cases h : γ' ∈ F <;> simp [lp.single_apply, h]
  solid x y hy :=
    have hy' : ∀ γ : Γ, ‖y γ‖ ≤ ‖(x : Γ → ℝ) γ‖ := fun γ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hy γ
    ⟨⟨y, (lp.memℓp x).mono' hy'⟩, fun _ ↦ rfl, lp.norm_mono (zero_lt_one.trans_le hp.elim).ne' hy'⟩

/-! ### 2. Strict monotonicity and the geometric lemma -/

section StrictMonotonicity
/-- Localized strict monotonicity `SM(γ₀)` on coordinate `γ₀ ∈ Γ`. -/
def IsStrictlyMonotoneAt (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    (γ₀ : Γ) : Prop := ∀ x y : E, IsSeqNonneg Γ x → IsSeqNonneg Γ y →
  (∀ γ, γ ≠ γ₀ → x γ ≤ y γ) → x γ₀ < y γ₀ → ‖x‖ < ‖y‖
@[simp, grind =] theorem isStrictlyMonotoneAt_iff {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] {γ₀ : Γ} :
    IsStrictlyMonotoneAt Γ E γ₀ ↔ ∀ x y : E, IsSeqNonneg Γ x → IsSeqNonneg Γ y →
      (∀ γ, γ ≠ γ₀ → x γ ≤ y γ) → x γ₀ < y γ₀ → ‖x‖ < ‖y‖ := by rfl
/-- Strict monotonicity (`SM`): `0 ≤ x ≤ y` and `x ≠ y` imply `‖x‖ < ‖y‖`. -/
def IsStrictlyMonotone (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ x y : E, IsSeqNonneg Γ x → SeqLe Γ x y → x ≠ y → ‖x‖ < ‖y‖
@[simp, grind =] theorem isStrictlyMonotone_iff {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    IsStrictlyMonotone Γ E ↔ ∀ x y : E, IsSeqNonneg Γ x → SeqLe Γ x y → x ≠ y → ‖x‖ < ‖y‖ := by rfl

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
/-- A Banach sequence space `E` is strictly monotone iff it is `SM(γ₀)` for every `γ₀ : Γ`. -/
theorem isStrictlyMonotone_iff_forall :
    IsStrictlyMonotone Γ E ↔ ∀ γ₀ : Γ, IsStrictlyMonotoneAt Γ E γ₀ := by
  refine ⟨fun hSM γ₀ x y hx _ hle hlt ↦ hSM x y hx
    (fun γ ↦ by by_cases h : γ = γ₀; exacts [h ▸ hlt.le, hle γ h])
    (fun hEq ↦ hlt.ne (congrArg (fun z : E ↦ z γ₀) hEq)), fun hAt x y hx hxy hne ↦ ?_⟩
  have hex : ∃ γ₀ : Γ, x γ₀ ≠ y γ₀ := by
    by_contra! hall; exact hne (IsBanachSequenceSpace.ext (Γ := Γ) x y hall)
  obtain ⟨γ₀, hne₀⟩ := hex
  exact hAt γ₀ x y hx (fun γ ↦ (hx γ).trans (hxy γ)) (fun γ _ ↦ hxy γ)
    (lt_of_le_of_ne (hxy γ₀) hne₀)
/-- Geometric characterization of `SM(γ₀)`: `E` is strictly monotone at `γ₀` iff `‖x‖ < ‖y‖`
whenever nonnegative `x, y : E` agree away from `γ₀` and satisfy `x(γ₀) = 0 < y(γ₀)`. -/
theorem isStrictlyMonotoneAt_iff_zero (γ₀ : Γ) :
    IsStrictlyMonotoneAt Γ E γ₀ ↔ ∀ x y : E, IsSeqNonneg Γ x → IsSeqNonneg Γ y →
      (∀ γ, γ ≠ γ₀ → x γ = y γ) → x γ₀ = 0 → 0 < y γ₀ → ‖x‖ < ‖y‖ := by
  refine ⟨fun hSM x y hx hy heq hx0 hy0 ↦
    hSM x y hx hy (fun γ hne ↦ (heq γ hne).le) (hx0 ▸ hy0), fun hzero x y hx _ hle hlt ↦ ?_⟩
  have hxy_le : SeqLe Γ x y := fun γ ↦ by by_cases h : γ = γ₀; exacts [h ▸ hlt.le, hle γ h]
  have hy0_pos : 0 < y γ₀ := (hx γ₀).trans_lt hlt
  let ztilde : E := seqRestrictCLM Γ E ({γ₀}ᶜ : Set Γ) x
  let z : E := ztilde + y γ₀ • seqSingle Γ E γ₀
  have hz_self : z γ₀ = y γ₀ := by
    change (ztilde + y γ₀ • seqSingle Γ E γ₀) γ₀ = y γ₀
    rw [coe_add, coe_smul, seqRestrictCLM_apply_of_notMem x (by simp), seqSingle_apply_self]; ring
  have hz_ne : ∀ γ, γ ≠ γ₀ → z γ = x γ := fun γ hne ↦ by
    change (ztilde + y γ₀ • seqSingle Γ E γ₀) γ = x γ
    rw [coe_add, coe_smul, seqRestrictCLM_apply_of_mem x (by simpa using hne),
      seqSingle_apply_ne hne]; ring
  have hz_nn : IsSeqNonneg Γ z := fun γ ↦ by
    by_cases h : γ = γ₀; exacts [h ▸ hz_self ▸ hy0_pos.le, (hz_ne γ h).symm ▸ hx γ]
  have hzt_lt : ‖ztilde‖ < ‖z‖ := hzero ztilde z (isSeqNonneg_seqRestrictCLM _ hx) hz_nn
    (fun γ hne ↦ (seqRestrictCLM_apply_of_mem x (by simpa using hne)).trans (hz_ne γ hne).symm)
    (seqRestrictCLM_apply_of_notMem x (by simp)) (hz_self ▸ hy0_pos)
  by_contra hnot_lt
  have hnorm_eq : ‖x‖ = ‖y‖ :=
    le_antisymm (norm_le_of_seqNonneg_of_seqLe hx hxy_le) (not_lt.mp hnot_lt)
  have hz_norm : ‖z‖ = ‖x‖ := le_antisymm
    ((norm_le_of_seqNonneg_of_seqLe hz_nn fun γ ↦ by
      by_cases h : γ = γ₀; exacts [h ▸ hz_self.le, (hz_ne γ h).trans_le (hle γ h)]).trans_eq
      hnorm_eq.symm)
    (norm_le_of_seqNonneg_of_seqLe hx fun γ ↦ by
      by_cases h : γ = γ₀; exacts [h ▸ hz_self ▸ hlt.le, (hz_ne γ h).symm.le])
  rcases eq_or_lt_of_le (hx γ₀) with hx0 | hx0_pos
  · have hxeq : x = ztilde := IsBanachSequenceSpace.ext (Γ := Γ) x ztilde fun γ ↦ by
      by_cases h : γ = γ₀
      · subst h; rw [← hx0, seqRestrictCLM_apply_of_notMem x (by simp)]
      · rw [seqRestrictCLM_apply_of_mem x (by simpa using h)]
    exact (hxeq ▸ hzt_lt).ne hz_norm.symm
  · let lam : ℝ := x γ₀ / y γ₀
    have hlam : 0 < lam := div_pos hx0_pos hy0_pos
    have h1lam : 0 < 1 - lam := sub_pos.mpr ((div_lt_one hy0_pos).mpr hlt)
    have hconv : lam • z + (1 - lam) • ztilde = x :=
      IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
        rw [coe_add, coe_smul, coe_smul]
        by_cases h : γ = γ₀
        · subst h; rw [hz_self, seqRestrictCLM_apply_of_notMem x (by simp), mul_zero, add_zero]
          exact div_mul_cancel₀ (x γ) hy0_pos.ne'
        · rw [hz_ne γ h, seqRestrictCLM_apply_of_mem x (by simpa using h)]; ring
    have hbd := hconv ▸ norm_add_le (lam • z) ((1 - lam) • ztilde)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam.le, Real.norm_of_nonneg h1lam.le] at hbd
    linarith [mul_lt_mul_of_pos_left hzt_lt h1lam]
/-- Failure of `SM(γ₀)` yields nonnegative `a : E` with `‖a‖ = 1`, `0 < a(γ₀)`, and
`‖1_{Γ \ {γ₀}} a‖ = 1`. -/
theorem exists_norm_eq_one_of_not_isStrictlyMonotoneAt {γ₀ : Γ}
    (h : ¬ IsStrictlyMonotoneAt Γ E γ₀) : ∃ a : E, IsSeqNonneg Γ a ∧ ‖a‖ = 1 ∧ 0 < a γ₀ ∧
      ‖seqRestrictCLM Γ E ({γ₀}ᶜ : Set Γ) a‖ = 1 := by
  rw [isStrictlyMonotoneAt_iff_zero] at h; push Not at h
  obtain ⟨x, y, _, hy, heq, hx0, hy0, hle⟩ := h
  have hx_eq : x = seqRestrictCLM Γ E ({γ₀}ᶜ : Set Γ) y :=
    IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
      by_cases hγ : γ = γ₀
      · subst hγ; rw [hx0, seqRestrictCLM_apply_of_notMem y (by simp)]
      · rw [heq γ hγ, seqRestrictCLM_apply_of_mem y (by simpa using hγ)]
  have hnorm_eq : ‖x‖ = ‖y‖ := le_antisymm (hx_eq ▸ norm_seqRestrictCLM_apply_le _ y) hle
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hyz ↦
    hy0.ne' (by simpa using congrArg (fun z : E ↦ z γ₀) hyz)
  refine ⟨‖y‖⁻¹ • y, fun γ ↦ by rw [coe_smul]; exact mul_nonneg (inv_nonneg.mpr hy_pos.le) (hy γ),
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne'],
    by rw [coe_smul]; exact mul_pos (inv_pos.mpr hy_pos) hy0, ?_⟩
  rw [map_smul, ← hx_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), hnorm_eq,
    inv_mul_cancel₀ hy_pos.ne']
end StrictMonotonicity

/-- Real `ℓ^p(Γ)` is strictly monotone at every coordinate for `1 ≤ p < ∞`. -/
theorem isStrictlyMonotoneAt_lp (Γ : Type*) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (γ₀ : Γ) : IsStrictlyMonotoneAt Γ (lp (fun _ : Γ ↦ ℝ) p) γ₀ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.elim).ne' hp_top
  intro x y hx hy hle hlt
  have hrpow : ‖x‖ ^ p.toReal < ‖y‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hp_pos x, lp.norm_rpow_eq_tsum hp_pos y]
    have hxy₀ : ‖x γ₀‖ < ‖y γ₀‖ :=
      (Real.norm_of_nonneg (hx γ₀)).trans_lt (hlt.trans_eq (Real.norm_of_nonneg (hy γ₀)).symm)
    refine Summable.tsum_lt_tsum (fun γ ↦ ?_) (Real.rpow_lt_rpow (norm_nonneg _) hxy₀ hp_pos)
      ((lp.memℓp x).summable hp_pos) ((lp.memℓp y).summable hp_pos)
    have hleγ : CoeFun.coe x γ ≤ CoeFun.coe y γ := by
      by_cases h : γ = γ₀; exacts [h ▸ hlt.le, hle γ h]
    have hxy : ‖x γ‖ ≤ ‖y γ‖ :=
      (Real.norm_of_nonneg (hx γ)).trans_le (hleγ.trans_eq (Real.norm_of_nonneg (hy γ)).symm)
    exact Real.rpow_le_rpow (norm_nonneg _) hxy hp_pos.le
  by_contra! hge; exact hrpow.not_ge (Real.rpow_le_rpow (norm_nonneg y) hge hp_pos.le)

/-- Real `ℓ^p(Γ)` is strictly monotone for `1 ≤ p < ∞`. -/
theorem isStrictlyMonotone_lp (Γ : Type*) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsStrictlyMonotone Γ (lp (fun _ : Γ ↦ ℝ) p) :=
  (isStrictlyMonotone_iff_forall (Γ := Γ)).mpr (isStrictlyMonotoneAt_lp Γ hp_top)

/-! ### 3. Order continuity -/

/-- Pointwise convergence on a finite set implies convergence of the finite sum. -/
theorem tendsto_sum_finset {ι α V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [ContinuousAdd V] {l : Filter α} (s : Finset ι) {f : ι → α → V} {g : ι → V}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every countable type `Γ` admits a monotone exhaustion by finite subsets. -/
theorem exists_finset_exhaustion (Γ : Type*) [Countable Γ] :
    ∃ F : ℕ → Finset Γ, Monotone F ∧ (⋃ n, (F n : Set Γ)) = Set.univ := by
  classical
  by_cases hne : Nonempty Γ
  · obtain ⟨f, hf⟩ := exists_surjective_nat Γ
    refine ⟨fun n ↦ (Finset.range n).image f,
      fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn),
      Set.eq_univ_of_forall fun γ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hf γ
    exact Set.mem_iUnion.mpr ⟨k + 1, Finset.mem_coe.mpr <|
      Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
  · have : IsEmpty Γ := not_nonempty_iff.mp hne
    exact ⟨fun _ ↦ ∅, monotone_const, Set.eq_univ_of_forall isEmptyElim⟩

section OrderContinuity

/-- Order continuity (`OC`) of a sequence space `E`: nonnegative pairwise-disjoint sequences
bounded coordinatewise by `|x|` (`x : E`) converge to zero in norm. -/
def IsSeqOrderContinuous (Γ E : Type*) [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] : Prop :=
  ∀ (x : E) (u : ℕ → E), (∀ n, IsSeqNonneg Γ (u n)) →
    Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) →
    (∀ n γ, u n γ ≤ |x γ|) → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0)
@[simp, grind =] theorem isSeqOrderContinuous_iff {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    IsSeqOrderContinuous Γ E ↔ ∀ (x : E) (u : ℕ → E), (∀ n, IsSeqNonneg Γ (u n)) →
      Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) →
      (∀ n γ, u n γ ≤ |x γ|) → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by rfl

/-- Any pairwise-disjoint sequence of scalar sequences converges pointwise to zero. -/
theorem tendsto_coord_zero_of_pairwise_isSeqDisjoint {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)]
    {u : ℕ → E} (hdisj : Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n))) (γ : Γ) :
    Tendsto (fun n ↦ u n γ) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
  by_cases hex : ∃ m, u m γ ≠ 0
  · obtain ⟨m, hm⟩ := hex; exact ⟨m + 1, fun n hn ↦
      ((isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj (Nat.ne_of_lt hn)) γ).resolve_left hm).symm⟩
  · push Not at hex; exact ⟨0, fun n _ ↦ (hex n).symm⟩

/-- Equivalence with the formulation including explicit pointwise convergence to zero. -/
theorem isSeqOrderContinuous_iff_disjoint_pointwise {Γ E : Type*} [NormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] :
    IsSeqOrderContinuous Γ E ↔ ∀ (x : E) (u : ℕ → E), (∀ n, IsSeqNonneg Γ (u n)) →
      Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) → (∀ n γ, u n γ ≤ |x γ|) →
      (∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 0)) → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) :=
  ⟨fun h x u hnn hd hb _ ↦ h x u hnn hd hb,
    fun h x u hnn hd hb ↦ h x u hnn hd hb (tendsto_coord_zero_of_pairwise_isSeqDisjoint hd)⟩

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]

/-- Decreasing subset cutoffs with empty intersection vanish in norm when `E` is `OC`. -/
theorem tendsto_seqRestrictCLM_of_antitone_iInter_empty (hOC : IsSeqOrderContinuous Γ E) (x : E)
    {S : ℕ → Set Γ} (hS_anti : Antitone S) (hS_empty : (⋂ n, S n) = ∅) :
    Tendsto (fun n ↦ ‖seqRestrictCLM Γ E (S n) x‖) atTop (𝓝 0) := by
  let v : ℕ → E := fun n ↦ seqRestrictCLM Γ E (S n) x
  have hv_pt : ∀ γ : Γ, Tendsto (fun n ↦ v n γ) atTop (𝓝 0) := fun γ ↦ by
    have hnot : γ ∉ ⋂ n, S n := by simp [hS_empty]
    rw [Set.mem_iInter, not_forall] at hnot; obtain ⟨N, hN⟩ := hnot
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨N, fun n hn ↦ (seqRestrictCLM_apply_of_notMem x fun hm ↦ hN (hS_anti hn hm)).symm⟩)
  by_cases hc : CauchySeq v
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    have hz0 : z = 0 := IsBanachSequenceSpace.ext (Γ := Γ) z 0 fun γ ↦
      (coe_zero (Γ := Γ) (E := E) γ).symm ▸
        tendsto_nhds_unique (((seqEvalCLM Γ E γ).continuous.tendsto z).comp hz) (hv_pt γ)
    simpa [v, hz0] using hz.norm
  · rw [Metric.cauchySeq_iff] at hc; push Not at hc; obtain ⟨δ, hδ, hbad⟩ := hc
    have hstep_ex : ∀ N : ℕ, ∃ q : ℕ × ℕ, N ≤ q.1 ∧ q.1 < q.2 ∧ δ ≤ ‖v q.1 - v q.2‖ := fun N ↦ by
      obtain ⟨m, hm, n, hn, hdist⟩ := hbad N; rw [dist_eq_norm] at hdist
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact ⟨(m, n), hm, hlt, hdist⟩
      · exact (hδ.not_ge (by simpa using hdist)).elim
      · exact ⟨(n, m), hn, hgt, by rwa [norm_sub_rev]⟩
    choose step hstep_le hstep_lt hstep_norm using hstep_ex
    let p : ℕ → ℕ × ℕ := Nat.rec (step 0) fun _ prev ↦ step prev.2
    have hlt_p : ∀ k, (p k).1 < (p k).2 := fun k ↦ by
      cases k with | zero => exact hstep_lt 0 | succ k => exact hstep_lt (p k).2
    have hnorm_p : ∀ k, δ ≤ ‖v (p k).1 - v (p k).2‖ := fun k ↦ by
      cases k with | zero => exact hstep_norm 0 | succ k => exact hstep_norm (p k).2
    have hchain : ∀ {j k}, j < k → (p j).2 ≤ (p k).1 := fun {j _} hjk ↦ by
      induction hjk with
      | refl => exact hstep_le (p j).2
      | @step m _ ih => exact ih.trans ((hlt_p m).le.trans (hstep_le (p m).2))
    let u : ℕ → E := fun k ↦ seqRestrictCLM Γ E (S (p k).1 \ S (p k).2) (seqAbs Γ E x)
    have hu_disj : Pairwise (fun j k ↦ IsSeqDisjoint Γ (u j) (u k)) := fun j k hjk ↦ by
      dsimp only; rw [isSeqDisjoint_iff_eq_zero_or_eq_zero]; intro γ
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · by_cases hm : γ ∈ S (p k).1
        · exact .inl (seqRestrictCLM_apply_of_notMem _ fun h ↦ h.2 (hS_anti (hchain hlt) hm))
        · exact .inr (seqRestrictCLM_apply_of_notMem _ fun h ↦ hm h.1)
      · by_cases hm : γ ∈ S (p j).1
        · exact .inr (seqRestrictCLM_apply_of_notMem _ fun h ↦ h.2 (hS_anti (hchain hgt) hm))
        · exact .inl (seqRestrictCLM_apply_of_notMem _ fun h ↦ hm h.1)
    have hu_le : ∀ k γ, u k γ ≤ |x γ| := fun k γ ↦ by
      classical
      dsimp only [u]; rw [seqRestrictCLM_apply, seqAbs_apply]; split_ifs <;> simp
    have hu_norm : ∀ k, ‖u k‖ = ‖v (p k).1 - v (p k).2‖ := fun k ↦ by
      have habs : ∀ γ, |u k γ| = |(v (p k).1 - v (p k).2) γ| := fun γ ↦ by
        classical
        have hsub : S (p k).2 ⊆ S (p k).1 := hS_anti (hlt_p k).le
        dsimp only [u, v]
        rw [coe_sub, seqRestrictCLM_apply, seqRestrictCLM_apply, seqRestrictCLM_apply, seqAbs_apply]
        by_cases h2 : γ ∈ S (p k).2
        · simp [show γ ∉ S (p k).1 \ S (p k).2 from fun h ↦ h.2 h2, h2, hsub h2]
        · by_cases h1 : γ ∈ S (p k).1 <;>
            simp [show (γ ∈ S (p k).1 \ S (p k).2) ↔ γ ∈ S (p k).1 from
              ⟨fun h ↦ h.1, fun h ↦ ⟨h, h2⟩⟩, h1, h2]
      exact le_antisymm (norm_le_of_abs_le (Γ := Γ) fun γ ↦ (habs γ).le)
        (norm_le_of_abs_le (Γ := Γ) fun γ ↦ (habs γ).ge)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (hOC x u (fun _ ↦ isSeqNonneg_seqRestrictCLM _ (isSeqNonneg_seqAbs x)) hu_disj hu_le) δ hδ
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hu_norm N] at hlt
    exact (hlt.not_ge (hnorm_p N)).elim

private lemma tendsto_of_cofinite_tail [Countable Γ]
    (htail : ∀ (x : E) (S : ℕ → Set Γ), Antitone S → (⋂ n, S n) = ∅ → (∀ n, (S n)ᶜ.Finite) →
      Tendsto (fun n ↦ ‖seqRestrictCLM Γ E (S n) x‖) atTop (𝓝 0))
    {x : E} {u : ℕ → E} (hdom : ∀ n γ, |u n γ| ≤ |x γ|)
    (hpt : ∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨F, hF_mono, hF_univ⟩ := exists_finset_exhaustion Γ
  let S : ℕ → Set Γ := fun n ↦ (F n : Set Γ)ᶜ
  have hS_anti : Antitone S := fun _ _ h ↦
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hF_mono h))
  have hS_empty : (⋂ n, S n) = ∅ := by rw [← Set.compl_iUnion, hF_univ, Set.compl_univ]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp (htail x S hS_anti hS_empty fun _ ↦ by simp [S]) (ε / 2) (half_pos hε)
  have htail_lt : ‖seqRestrictCLM Γ E (S N₀) x‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ N₀ le_rfl
  have hfin : Tendsto (fun n ↦ seqRestrictCLM Γ E (F N₀ : Set Γ) (u n)) atTop (𝓝 0) := by
    simp_rw [seqRestrictCLM_finset_eq_sum]
    simpa using tendsto_sum_finset (F N₀) fun γ _ ↦ (hpt γ).smul_const (seqSingle Γ E γ)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  have hS_le : ‖seqRestrictCLM Γ E (S N₀) (u n)‖ ≤ ‖seqRestrictCLM Γ E (S N₀) x‖ :=
    norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
      classical
      rw [seqRestrictCLM_apply, seqRestrictCLM_apply]; split_ifs; exacts [hdom n γ, le_rfl]
  have hF_lt : ‖seqRestrictCLM Γ E (F N₀ : Set Γ) (u n)‖ < ε / 2 := by
    simpa [dist_zero_right] using hN₁ n hn
  have hsplit : seqRestrictCLM Γ E (F N₀ : Set Γ) (u n) + seqRestrictCLM Γ E (S N₀) (u n) = u n :=
    congrArg (fun T : E →L[ℝ] E ↦ T (u n)) (seqRestrictCLM_add_compl (Γ := Γ) (F N₀ : Set Γ))
  exact (hsplit ▸ norm_add_le _ _).trans_lt
    ((add_lt_add hF_lt (hS_le.trans_lt htail_lt)).trans_eq (add_halves ε))

/-- Cofinite-tail characterization of order continuity over a countable index set `Γ`. -/
theorem isSeqOrderContinuous_iff_cofinite_tail [Countable Γ] :
    IsSeqOrderContinuous Γ E ↔ ∀ (x : E) (S : ℕ → Set Γ), Antitone S → (⋂ n, S n) = ∅ →
      (∀ n, (S n)ᶜ.Finite) → Tendsto (fun n ↦ ‖seqRestrictCLM Γ E (S n) x‖) atTop (𝓝 0) :=
  ⟨fun hOC x S hS hEmpty _ ↦ tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC x hS hEmpty,
    fun htail _ u hnn hdisj hdom ↦ by
      simpa using (tendsto_of_cofinite_tail htail
        (fun n γ ↦ by rw [abs_of_nonneg (hnn n γ)]; exact hdom n γ)
        (tendsto_coord_zero_of_pairwise_isSeqDisjoint hdisj)).norm⟩

/-- Dominated pointwise convergence in an order-continuous Banach sequence space (`[Countable Γ]`).
-/
theorem tendsto_of_abs_le_of_pointwise [Countable Γ] (hOC : IsSeqOrderContinuous Γ E) {x : E}
    {u : ℕ → E} (hdom : ∀ n γ, |u n γ| ≤ |x γ|) (hpt : ∀ γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_of_cofinite_tail
    (fun y _ hS hEmpty _ ↦ tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC y hS hEmpty) hdom hpt

/-- Over `[Countable Γ]`, order continuity of `E` yields an increasing exhaustion by finite sets
whose coordinate cutoffs converge in norm to the identity on `E`. -/
theorem exists_finset_exhaustion_tendsto_seq [Countable Γ] (hOC : IsSeqOrderContinuous Γ E) :
    ∃ F : ℕ → Finset Γ, Monotone F ∧ (⋃ n, (F n : Set Γ)) = Set.univ ∧ ∀ x : E,
      Tendsto (fun n ↦ seqRestrictCLM Γ E (F n : Set Γ) x) atTop (𝓝 x) := by
  obtain ⟨F, hF_mono, hF_univ⟩ := exists_finset_exhaustion Γ
  have hS_anti : Antitone (fun n ↦ (F n : Set Γ)ᶜ) := fun _ _ h ↦
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hF_mono h))
  have hS_empty : (⋂ n, (F n : Set Γ)ᶜ) = ∅ := by rw [← Set.compl_iUnion, hF_univ, Set.compl_univ]
  refine ⟨F, hF_mono, hF_univ, fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hcompl : ∀ n, ‖seqRestrictCLM Γ E (F n : Set Γ) x - x‖ =
      ‖seqRestrictCLM Γ E (F n : Set Γ)ᶜ x‖ := fun n ↦ by
    have hadd : seqRestrictCLM Γ E (F n : Set Γ) x + seqRestrictCLM Γ E (F n : Set Γ)ᶜ x = x :=
      congrArg (fun T : E →L[ℝ] E ↦ T x) (seqRestrictCLM_add_compl (Γ := Γ) (F n : Set Γ))
    have hsub : seqRestrictCLM Γ E (F n : Set Γ) x - x =
        -seqRestrictCLM Γ E (F n : Set Γ)ᶜ x := by
      nth_rw 2 [← hadd]; abel
    rw [hsub, norm_neg]
  simp_rw [hcompl]
  exact tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC x hS_anti hS_empty

end OrderContinuity

/-- Real `ℓ^p(Γ)` is order continuous for `1 ≤ p < ∞`. -/
theorem isSeqOrderContinuous_lp (Γ : Type*) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsSeqOrderContinuous Γ (lp (fun _ : Γ ↦ ℝ) p) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp.elim).ne' hp_top
  intro x u hnn hdisj hdom
  have hbdd : ∀ N, ∑ k ∈ Finset.range N, ‖u k‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := fun N ↦ by
    simp_rw [fun k ↦ lp.norm_rpow_eq_tsum hp_pos (u k)]
    rw [← Summable.tsum_finsetSum fun k _ ↦ (lp.memℓp (u k)).summable hp_pos,
      lp.norm_rpow_eq_tsum hp_pos x]
    refine Summable.tsum_le_tsum (fun γ ↦ ?_)
      (summable_sum fun k _ ↦ (lp.memℓp (u k)).summable hp_pos) ((lp.memℓp x).summable hp_pos)
    by_cases hex : ∃ k ∈ Finset.range N, (u k : Γ → ℝ) γ ≠ 0
    · obtain ⟨k₀, hk₀, hne₀⟩ := hex; rw [Finset.sum_eq_single k₀]
      · have huk : ‖u k₀ γ‖ ≤ ‖x γ‖ := (Real.norm_of_nonneg (hnn k₀ γ)).trans_le
          ((hdom k₀ γ).trans_eq (Real.norm_eq_abs _).symm)
        exact Real.rpow_le_rpow (norm_nonneg _) huk hp_pos.le
      · intro k _ hk_ne
        have h0 : (u k : Γ → ℝ) γ = 0 :=
          (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj hk_ne) γ).resolve_right hne₀
        simp [h0, Real.zero_rpow hp_pos.ne']
      · exact fun h' ↦ absurd hk₀ h'
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk, Real.zero_rpow hp_pos.ne']]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hsum : Summable (fun k : ℕ ↦ ‖u k‖ ^ p.toReal) :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ by
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _).trans (hbdd N)
  have hlim := (Real.continuousAt_rpow_const 0 p.toReal⁻¹
    (.inr (inv_pos.mpr hp_pos).le)).tendsto.comp hsum.tendsto_atTop_zero
  rw [Real.zero_rpow (inv_pos.mpr hp_pos).ne'] at hlim
  exact hlim.congr fun n ↦ Real.rpow_rpow_inv (norm_nonneg (u n)) hp_pos.ne'

end Papers.arxiv_2411_09430
