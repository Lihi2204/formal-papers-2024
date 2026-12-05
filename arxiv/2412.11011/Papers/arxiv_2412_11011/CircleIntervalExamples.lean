module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.ContinuousConvergence
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circle Finite-Tail Convergence, One-Sided Interval Convergence, and Pasting Counterexample

Finite-tail chordal limit preconvergence on `Circle` and its indiscrete topological modification,
one-sided convergence at `1 / 2` on `unitInterval` lacking stability, and the path-concatenation
and closed binary pasting counterexample on `unitInterval` for Sections 2.1, 2.2, and 3.1 of
`arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Preconvergence.circleFiniteTail`,
  `convergesNet_circleFiniteTail_iff`, `convergesNet_circleFiniteTail_iff_exists_tuple`,
  `isLimit_circleFiniteTail`, `IsOpen.mem_of_dist_le_circleFiniteTail`,
  `exists_circle_chain_dist_le`, `topologicalModification_circleFiniteTail`,
  `circleFiniteTail_ne_chaotic`, `not_isTopological_circleFiniteTail`: finite-tail chordal limit
  preconvergence on `Circle` and its indiscrete topological modification.
- `Papers.arxiv_2412_11011.halfUnitInterval`, `leftHalfSet`, `rightHalfSet`,
  `Preconvergence.oneSidedHalf`, `Preconvergence.convergesNet_oneSidedHalf_iff`,
  `Preconvergence.isConvergence_oneSidedHalf`, `Preconvergence.not_isStable_oneSidedHalf`,
  `Preconvergence.not_isLimit_oneSidedHalf`, `Preconvergence.not_isTopological_oneSidedHalf`:
  one-sided convergence at `1 / 2` on `unitInterval`.
- `Papers.arxiv_2412_11011.leftHalfPath`, `rightHalfPath`,
  `pathConcatFun_leftHalfPath_rightHalfPath`, `not_isContinuous_id_oneSidedHalf`,
  `not_isContinuous_pathConcatFun_leftHalfPath_rightHalfPath`: failure of path concatenation and
  closed binary pasting into a non-stable codomain.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`):
  Section 2.1, Section 2.2, and Section 3.1
  (`TCC-Arxiv.tex:1728-1738`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Finite-Tail Chordal Limit Space on `Circle` and Its Topological Modification -/

section CircleFiniteTail
namespace Preconvergence

/-- Chordal distance on `Circle` coincides with the Euclidean norm distance in `ℂ`. -/
theorem dist_circle_eq (y x : Circle) : dist y x = ‖(y : ℂ) - (x : ℂ)‖ := by
  change dist (y : ℂ) (x : ℂ) = ‖(y : ℂ) - (x : ℂ)‖; exact dist_eq_norm (y : ℂ) (x : ℂ)

/-- Finite-tail chordal preconvergence `L_r` on `Circle`: `F` converges to `x` iff `F` contains a
finite subset of `Circle` within chordal distance `r` of `x`. -/
def circleFiniteTail (r : ℝ) : Preconvergence Circle where
  lim F _ := {x : Circle | ∃ s : Finset Circle, (∀ y ∈ s, dist y x ≤ r) ∧ (s : Set Circle) ∈ F}
theorem circleFiniteTail_def (r : ℝ) :
    circleFiniteTail r = { lim := fun F _ ↦
      {x : Circle | ∃ s : Finset Circle, (∀ y ∈ s, dist y x ≤ r) ∧ (s : Set Circle) ∈ F} } := by rfl
@[simp, grind =] theorem convergesFilter_circleFiniteTail_iff (r : ℝ) (F : Filter Circle)
    [F.NeBot] (x : Circle) : (circleFiniteTail r).ConvergesFilter F x ↔
      ∃ s : Finset Circle, (∀ y ∈ s, dist y x ≤ r) ∧ (s : Set Circle) ∈ F := by rfl

/-- Upward-closure filter characterization of `circleFiniteTail r`. -/
theorem convergesFilter_circleFiniteTail_iff_upwardClosure (r : ℝ) (F : Filter Circle)
    [F.NeBot] (x : Circle) : (circleFiniteTail r).ConvergesFilter F x ↔
      ∃ s : Finset Circle, s.Nonempty ∧ (∀ y ∈ s, dist y x ≤ r) ∧
        Filter.upwardClosure {(s : Set Circle)} ⊆ F.sets := by
  rw [convergesFilter_circleFiniteTail_iff]
  refine ⟨fun ⟨s, hdist, hsF⟩ ↦ ⟨s, Finset.coe_nonempty.mp (Filter.nonempty_of_mem hsF), hdist,
      fun A hA ↦ ?_⟩, fun ⟨s, _, hdist, hsub⟩ ↦
      ⟨s, hdist, hsub (Filter.subset_upwardClosure {(s : Set Circle)} rfl)⟩⟩
  obtain ⟨B, hB, hBA⟩ := Filter.mem_upwardClosure_iff.mp hA
  rw [Set.mem_singleton_iff] at hB; subst hB; exact Filter.mem_of_superset hsF hBA

@[simp, grind =] theorem convergesNet_circleFiniteTail_iff {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (r : ℝ) (φ : D → Circle) (x : Circle) :
    (circleFiniteTail r).ConvergesNet φ x ↔
      ∃ s : Finset Circle, (∀ y ∈ s, dist y x ≤ r) ∧ (s : Set Circle) ∈ inducedNetFilter φ := by
  rw [convergesNet_iff, convergesFilter_circleFiniteTail_iff]

/-- Finite-tuple upward-closure net characterization of `circleFiniteTail r`. -/
theorem convergesNet_circleFiniteTail_iff_exists_tuple {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (r : ℝ) (φ : D → Circle) (x : Circle) :
    (circleFiniteTail r).ConvergesNet φ x ↔ ∃ (n : ℕ) (pts : Fin (n + 1) → Circle),
      Filter.upwardClosure {Set.range pts} ⊆ (inducedNetFilter φ).sets ∧
        ∀ i : Fin (n + 1), dist (pts i) x ≤ r := by
  classical
  rw [convergesNet_iff, convergesFilter_circleFiniteTail_iff_upwardClosure]; constructor
  · rintro ⟨s, hs, hdist, hsub⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
    let e : Fin (n + 1) ≃ ↥s := (finCongr hn.symm).trans s.equivFin.symm
    let pts : Fin (n + 1) → Circle := fun i ↦ (e i).1
    have hrange : Set.range pts = (s : Set Circle) := by
      ext y; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp [pts]⟩⟩
    exact ⟨n, pts, by rwa [hrange], fun i ↦ hdist (pts i) (e i).2⟩
  · rintro ⟨n, pts, hsub, hdist⟩
    let s : Finset Circle := Finset.univ.image pts
    have hcoe : (s : Set Circle) = Set.range pts := by simp [s]
    refine ⟨s, ⟨pts 0, Finset.mem_image_of_mem pts (Finset.mem_univ 0)⟩, ?_, by rwa [hcoe]⟩
    intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hdist i

/-- `circleFiniteTail r` is isotone for every `r : ℝ`. -/
theorem isIsotone_circleFiniteTail (r : ℝ) : (circleFiniteTail r).IsIsotone := by
  rw [isIsotone_iff_forall_le]; intro F G _ _ x hGF hFx
  rw [convergesFilter_circleFiniteTail_iff] at hFx ⊢
  obtain ⟨s, hdist, hsF⟩ := hFx; exact ⟨s, hdist, hGF hsF⟩

/-- `circleFiniteTail r` is stable for every `r : ℝ`. -/
theorem isStable_circleFiniteTail (r : ℝ) : (circleFiniteTail r).IsStable := by
  classical
  rw [isStable_iff]; intro D _ _ _ φ ψ ρ x hφ hψ hmix
  rw [convergesNet_circleFiniteTail_iff] at hφ hψ ⊢
  obtain ⟨s₁, hd₁, hs₁⟩ := hφ; obtain ⟨s₂, hd₂, hs₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hy with h₁ | h₂ <;> [exact hd₁ y h₁; exact hd₂ y h₂]
  · rw [Finset.coe_union]
    exact hmix.inter_sets_subset ⟨Filter.mem_of_superset hs₁ subset_union_left,
      Filter.mem_of_superset hs₂ subset_union_right⟩

/-- `circleFiniteTail r` is centered if and only if `0 ≤ r`. -/
@[simp] theorem isCentered_circleFiniteTail_iff (r : ℝ) :
    (circleFiniteTail r).IsCentered ↔ 0 ≤ r := by
  rw [isCentered_iff_forall_pure]; constructor
  · intro h
    obtain ⟨s, hdist, hs⟩ := (convergesFilter_circleFiniteTail_iff r (pure 1) 1).mp (h 1)
    simpa only [dist_self] using hdist 1 (Finset.mem_coe.mp (mem_pure.mp hs))
  · intro hr x; rw [convergesFilter_circleFiniteTail_iff]; exact ⟨{x}, by simp [hr], by simp⟩
/-- For `0 ≤ r`, `circleFiniteTail r` is centered. -/
theorem isCentered_circleFiniteTail {r : ℝ} (hr : 0 ≤ r) : (circleFiniteTail r).IsCentered :=
  (isCentered_circleFiniteTail_iff r).mpr hr
/-- `circleFiniteTail r` is a convergence if and only if `0 ≤ r`. -/
@[simp] theorem isConvergence_circleFiniteTail_iff (r : ℝ) :
    (circleFiniteTail r).IsConvergence ↔ 0 ≤ r :=
  ⟨fun h ↦ (isCentered_circleFiniteTail_iff r).mp h.1,
    fun hr ↦ ⟨isCentered_circleFiniteTail hr, isIsotone_circleFiniteTail r⟩⟩
/-- For `0 ≤ r`, `circleFiniteTail r` is a convergence. -/
theorem isConvergence_circleFiniteTail {r : ℝ} (hr : 0 ≤ r) :
    (circleFiniteTail r).IsConvergence := (isConvergence_circleFiniteTail_iff r).mpr hr
/-- `circleFiniteTail r` is a limit convergence if and only if `0 ≤ r`. -/
@[simp] theorem isLimit_circleFiniteTail_iff (r : ℝ) :
    (circleFiniteTail r).IsLimit ↔ 0 ≤ r :=
  ⟨fun h ↦ (isConvergence_circleFiniteTail_iff r).mp h.1,
    fun hr ↦ ⟨isConvergence_circleFiniteTail hr, isStable_circleFiniteTail r⟩⟩
/-- For `0 ≤ r`, `circleFiniteTail r` is a limit convergence on `Circle`. -/
theorem isLimit_circleFiniteTail {r : ℝ} (hr : 0 ≤ r) : (circleFiniteTail r).IsLimit :=
  (isLimit_circleFiniteTail_iff r).mpr hr

/-- Ball-absorption property for `(circleFiniteTail r)`-open sets: if `S` is `L_r`-open, `x ∈ S`,
and `dist y x ≤ r`, then `pure y` `L_r`-converges to `x`, forcing `y ∈ S`. -/
theorem IsOpen.mem_of_dist_le_circleFiniteTail {r : ℝ} {S : Set Circle}
    (hS : (circleFiniteTail r).IsOpen S) {x y : Circle} (hx : x ∈ S) (hyx : dist y x ≤ r) :
    y ∈ S := mem_pure.mp (hS hx (pure y)
  ((convergesFilter_circleFiniteTail_iff r (pure y) x).mpr ⟨{y}, by simp [hyx], by simp⟩))

/-- Explicit finite stepping chain on `Circle` with step size `< r / 2` and `seq m = y`. -/
theorem exists_circle_chain_dist_lt_half {r : ℝ} (hr : 0 < r) (x y : Circle) :
    ∃ (m : ℕ) (seq : ℕ → Circle),
      seq 0 = x ∧ (∀ n, dist (seq (n + 1)) (seq n) < r / 2) ∧ seq m = y := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x; obtain ⟨b, rfl⟩ := Circle.exp_surjective y
  let γ : unitInterval → Circle := fun t ↦ Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b)
  have hγ_cont : Continuous γ := Circle.exp.continuous.comp
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const))
  obtain ⟨δ, hδ, hstep⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hγ_cont) (r / 2) (half_pos hr)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ); let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hinv_lt : (1 : ℝ) / m < δ := by
    rw [div_lt_iff₀ hm_pos]; have hk' : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    have hle : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_succ k
    nlinarith
  let param : ℕ → unitInterval := fun n ↦
    ⟨min 1 ((n : ℝ) / m), le_min zero_le_one (div_nonneg (Nat.cast_nonneg n) hm_pos.le),
      min_le_left 1 _⟩
  let seq : ℕ → Circle := fun n ↦ γ (param n)
  refine ⟨m, seq, by simp [seq, param, γ], fun n ↦ ?_, by simp [seq, param, γ]⟩
  by_cases hn : n + 1 ≤ m
  · have hmin₁ : min (1 : ℝ) (((n + 1 : ℕ) : ℝ) / m) = ((n + 1 : ℕ) : ℝ) / m :=
      min_eq_right ((div_le_one hm_pos).mpr (by exact_mod_cast hn))
    have hmin₀ : min (1 : ℝ) ((n : ℝ) / m) = (n : ℝ) / m :=
      min_eq_right ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hn))
    apply hstep; rw [Subtype.dist_eq, Real.dist_eq]
    change |min (1 : ℝ) (((n + 1 : ℕ) : ℝ) / m) - min (1 : ℝ) ((n : ℝ) / m)| < δ
    rw [hmin₁, hmin₀]
    have hdiff : ((n + 1 : ℕ) : ℝ) / m - (n : ℝ) / m = 1 / m := by push_cast; ring
    rw [hdiff, abs_of_pos (one_div_pos.mpr hm_pos)]; exact hinv_lt
  · have hmin₁ : min (1 : ℝ) (((n + 1 : ℕ) : ℝ) / m) = 1 :=
      min_eq_left ((one_le_div hm_pos).mpr (by exact_mod_cast (show m ≤ n + 1 by omega)))
    have hmin₀ : min (1 : ℝ) ((n : ℝ) / m) = 1 :=
      min_eq_left ((one_le_div hm_pos).mpr (by exact_mod_cast (show m ≤ n by omega)))
    have hpeq : param (n + 1) = param n := by
      ext; change min (1 : ℝ) (((n + 1 : ℕ) : ℝ) / m) = min (1 : ℝ) ((n : ℝ) / m)
      rw [hmin₁, hmin₀]
    simp [seq, hpeq, half_pos hr]

/-- Finite chain witness on `Circle` with chordal step bound `≤ r`. -/
theorem exists_circle_chain_dist_le {r : ℝ} (hr : 0 < r) (x y : Circle) :
    ∃ (m : ℕ) (seq : ℕ → Circle),
      seq 0 = x ∧ (∀ n, dist (seq (n + 1)) (seq n) ≤ r) ∧ dist (seq m) y ≤ r := by
  obtain ⟨m, seq, h0, hlt, hm⟩ := exists_circle_chain_dist_lt_half hr x y
  exact ⟨m, seq, h0, fun n ↦ (hlt n).le.trans (by linarith), by rw [hm, dist_self]; exact hr.le⟩

/-- Every nonempty `(circleFiniteTail r)`-open set (`0 < r`) is all of `Circle`. -/
theorem IsOpen.eq_univ_of_nonempty_circleFiniteTail {r : ℝ} (hr : 0 < r) {S : Set Circle}
    (hS : (circleFiniteTail r).IsOpen S) (hne : S.Nonempty) : S = Set.univ := by
  obtain ⟨x, hx⟩ := hne; refine eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨m, seq, h0, hstep, hmy⟩ := exists_circle_chain_dist_le hr x y
  have hmem : ∀ n : ℕ, seq n ∈ S := fun n ↦ by
    induction n with
    | zero => rwa [h0]
    | succ n ih => exact hS.mem_of_dist_le_circleFiniteTail ih (hstep n)
  exact hS.mem_of_dist_le_circleFiniteTail (hmem m) (by rwa [dist_comm])

/-- For `0 < r`, `S : Set Circle` is `(circleFiniteTail r)`-open iff `S = ∅` or `S = Set.univ`. -/
theorem isOpen_circleFiniteTail_iff {r : ℝ} (hr : 0 < r) {S : Set Circle} :
    (circleFiniteTail r).IsOpen S ↔ S = ∅ ∨ S = Set.univ := by
  refine ⟨fun hS ↦ S.eq_empty_or_nonempty.imp id (hS.eq_univ_of_nonempty_circleFiniteTail hr), ?_⟩
  rintro (rfl | rfl) <;> [exact isOpen_empty _; exact isOpen_univ _]

/-- For `0 < r`, `(circleFiniteTail r).topologicalModification` is the indiscrete topology `⊤`. -/
@[simp] theorem topologicalModification_circleFiniteTail {r : ℝ} (hr : 0 < r) :
    (circleFiniteTail r).topologicalModification = ⊤ := by
  rw [eq_top_iff, TopologicalSpace.le_def]; intro U hU
  rcases (isOpen_circleFiniteTail_iff hr).mp hU with rfl | rfl
  · exact @_root_.isOpen_empty Circle ⊤
  · exact @_root_.isOpen_univ Circle ⊤

/-- For `0 < r`, the preconvergence induced by `(circleFiniteTail r).topologicalModification` is
`chaotic Circle`. -/
theorem ofTopologicalSpace_topologicalModification_circleFiniteTail {r : ℝ} (hr : 0 < r) :
    @ofTopologicalSpace Circle (circleFiniteTail r).topologicalModification = chaotic Circle := by
  refine eq_bot_iff.mpr (le_iff_convergesFilter.mpr fun F _ x _ V hV ↦ ?_)
  obtain ⟨U, hUV, hUopen, hxU⟩ :=
    (@mem_nhds_iff Circle (circleFiniteTail r).topologicalModification x V).mp hV
  have hUuniv : U = Set.univ := hUopen.eq_univ_of_nonempty_circleFiniteTail hr ⟨x, hxU⟩
  subst hUuniv; exact Filter.mem_of_superset Filter.univ_mem hUV

private lemma injective_circle_exp_one_div_succ :
    Function.Injective (fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 1))) := by
  intro m n hmn
  have hpi : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have heq : 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := Circle.exp_injOn_Icc hpi
    ⟨by positivity, div_le_one_of_le₀ hm_ge (by positivity)⟩
    ⟨by positivity, div_le_one_of_le₀ hn_ge (by positivity)⟩ hmn
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : (m : ℝ) + 1 = (n : ℝ) + 1 := by field_simp [hm_ne, hn_ne] at heq; linarith
  exact_mod_cast (by linarith : (m : ℝ) = n)

/-- An injective sequence in `Circle` never `(circleFiniteTail r)`-converges. -/
theorem not_convergesFilter_circleFiniteTail_seqTailFilter_of_injective (r : ℝ)
    {seq : ℕ → Circle} (hinj : Function.Injective seq) (x : Circle) :
    ¬ (circleFiniteTail r).ConvergesFilter (Filter.seqTailFilter seq) x := by
  classical
  rw [convergesFilter_circleFiniteTail_iff]; rintro ⟨s, _, hs⟩
  obtain ⟨n₀, hn₀⟩ := Filter.mem_seqTailFilter_iff.mp hs
  let idx : Finset ℕ := Finset.Ico n₀ (n₀ + s.card + 1)
  have hsub : idx.image seq ⊆ s := fun y hy ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_coe.mp (hn₀ n (Finset.mem_Ico.mp hn).1)
  have hcard_le : (idx.image seq).card ≤ s.card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective idx hinj, Nat.card_Ico] at hcard_le; omega

/-- `circleFiniteTail r` is distinct from `chaotic Circle` for every `r : ℝ`. -/
theorem circleFiniteTail_ne_chaotic (r : ℝ) : circleFiniteTail r ≠ chaotic Circle := fun heq ↦
  not_convergesFilter_circleFiniteTail_seqTailFilter_of_injective r
    injective_circle_exp_one_div_succ 1 (by rw [heq]; trivial)

/-- For `0 < r`, `circleFiniteTail r` is not induced by any topology on `Circle`. -/
theorem not_isTopological_circleFiniteTail {r : ℝ} (hr : 0 < r) :
    ¬ (circleFiniteTail r).IsTopological := by
  rw [isTopological_iff_eq_ofTopologicalSpace_topologicalModification,
    ofTopologicalSpace_topologicalModification_circleFiniteTail hr]
  exact circleFiniteTail_ne_chaotic r

end Preconvergence
end CircleFiniteTail

/-! ### One-Sided Convergence at `1 / 2` on `unitInterval` -/

section OneSidedInterval

/-- Midpoint `1 / 2` in `unitInterval`. -/
noncomputable def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
theorem halfUnitInterval_def : halfUnitInterval = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl
@[simp, grind =] theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by rfl
/-- Left half `[0, 1 / 2]` of `unitInterval`. -/
def leftHalfSet : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ 1 / 2}
theorem leftHalfSet_def : leftHalfSet = {t : unitInterval | (t : ℝ) ≤ 1 / 2} := by rfl
@[simp, grind =] theorem mem_leftHalfSet_iff {t : unitInterval} :
    t ∈ leftHalfSet ↔ (t : ℝ) ≤ 1 / 2 := by rfl
/-- Right half `[1 / 2, 1]` of `unitInterval`. -/
def rightHalfSet : Set unitInterval := {t : unitInterval | 1 / 2 ≤ (t : ℝ)}
theorem rightHalfSet_def : rightHalfSet = {t : unitInterval | 1 / 2 ≤ (t : ℝ)} := by rfl
@[simp, grind =] theorem mem_rightHalfSet_iff {t : unitInterval} :
    t ∈ rightHalfSet ↔ 1 / 2 ≤ (t : ℝ) := by rfl
/-- `halfUnitInterval` belongs to `leftHalfSet`. -/
theorem halfUnitInterval_mem_leftHalfSet : halfUnitInterval ∈ leftHalfSet := by simp
/-- `halfUnitInterval` belongs to `rightHalfSet`. -/
theorem halfUnitInterval_mem_rightHalfSet : halfUnitInterval ∈ rightHalfSet := by simp
/-- `[0, 1 / 2]` is closed in `unitInterval`. -/
theorem isClosed_leftHalfSet : IsClosed leftHalfSet := by
  rw [leftHalfSet_def]; exact isClosed_le continuous_subtype_val continuous_const
/-- `[1 / 2, 1]` is closed in `unitInterval`. -/
theorem isClosed_rightHalfSet : IsClosed rightHalfSet := by
  rw [rightHalfSet_def]; exact isClosed_le continuous_const continuous_subtype_val
/-- `[0, 1 / 2]` and `[1 / 2, 1]` cover `unitInterval`. -/
theorem leftHalfSet_union_rightHalfSet : leftHalfSet ∪ rightHalfSet = Set.univ := by
  ext t; simp only [Set.mem_union, mem_leftHalfSet_iff, mem_rightHalfSet_iff, Set.mem_univ,
    iff_true]; exact le_total (t : ℝ) (1 / 2)

private noncomputable def leftApproachSeq (n : ℕ) : unitInterval :=
  ⟨1 / 2 - 1 / (2 * ((n : ℝ) + 1)), by
    have hge : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge
    have hlt : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith⟩⟩
private lemma coe_leftApproachSeq_lt_half (n : ℕ) : (leftApproachSeq n : ℝ) < 1 / 2 := by
  change 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) < 1 / 2
  linarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity]
private lemma tendsto_leftApproachSeq :
    Filter.Tendsto leftApproachSeq Filter.atTop (𝓝 halfUnitInterval) := by
  rw [tendsto_subtype_rng, coe_halfUnitInterval]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2) * (1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) - (1 / 2) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, sub_zero] at hlim
  exact hlim.congr fun n ↦ by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    change (1 / 2 : ℝ) - (1 / 2) * (1 / ((n : ℝ) + 1)) = 1 / 2 - 1 / (2 * ((n : ℝ) + 1))
    field_simp [hn]

private noncomputable def rightApproachSeq (n : ℕ) : unitInterval :=
  ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)), by
    have hge : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hge
    have hlt : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith⟩⟩
private lemma half_lt_coe_rightApproachSeq (n : ℕ) : 1 / 2 < (rightApproachSeq n : ℝ) := by
  change 1 / 2 < 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
  linarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity]
private lemma tendsto_rightApproachSeq :
    Filter.Tendsto rightApproachSeq Filter.atTop (𝓝 halfUnitInterval) := by
  rw [tendsto_subtype_rng, coe_halfUnitInterval]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2) * (1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) + (1 / 2) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hlim
  exact hlim.congr fun n ↦ by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    change (1 / 2 : ℝ) + (1 / 2) * (1 / ((n : ℝ) + 1)) = 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
    field_simp [hn]

namespace Preconvergence

/-- One-sided preconvergence on `unitInterval`: ordinary convergence away from `1 / 2`, and
convergence within `[0, 1 / 2]` or within `[1 / 2, 1]` at `1 / 2`. -/
def oneSidedHalf : Preconvergence unitInterval where
  lim F _ :=
    {x : unitInterval | F ≤ 𝓝 x ∧ (x = halfUnitInterval → leftHalfSet ∈ F ∨ rightHalfSet ∈ F)}
theorem oneSidedHalf_def :
    oneSidedHalf =
      { lim := fun F _ ↦
          {x : unitInterval |
            F ≤ 𝓝 x ∧ (x = halfUnitInterval → leftHalfSet ∈ F ∨ rightHalfSet ∈ F)} } := by rfl
@[simp, grind =] theorem convergesFilter_oneSidedHalf_iff (F : Filter unitInterval) [F.NeBot]
    (x : unitInterval) : oneSidedHalf.ConvergesFilter F x ↔
      F ≤ 𝓝 x ∧ (x = halfUnitInterval → leftHalfSet ∈ F ∨ rightHalfSet ∈ F) := by rfl

private lemma exists_sub_net_of_mem_inducedNetFilter {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] {φ : D → unitInterval}
    {S : Set unitInterval} (hφ : Filter.Tendsto φ Filter.atTop (𝓝 halfUnitInterval))
    (hS : S ∈ inducedNetFilter φ) : ∃ ψ : Net ↥S,
      Filter.Tendsto (Subtype.val ∘ ψ.toFun) Filter.atTop (𝓝 halfUnitInterval) ∧
        IsAASubnet (Subtype.val ∘ ψ.toFun) φ := by
  let F : Filter unitInterval := inducedNetFilter φ; let G : Filter ↥S := Filter.comap Subtype.val F
  have _ : G.NeBot := Filter.comap_neBot_of_preimage_nonempty fun B hB ↦
    let ⟨y, hyB, hyS⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB hS); ⟨⟨y, hyS⟩, hyB⟩
  have hmapG : Filter.map Subtype.val G = F := by
    refine le_antisymm Filter.map_comap_le fun B hB ↦ ?_
    obtain ⟨C, hCF, hCB⟩ := Filter.mem_comap.mp (Filter.mem_map.mp hB)
    exact Filter.mem_of_superset (Filter.inter_mem hCF hS) fun y ⟨hyC, hyS⟩ ↦
      hCB (show (⟨y, hyS⟩ : ↥S) ∈ Subtype.val ⁻¹' C from hyC)
  let ψ : Net ↥S := Net.ofFilter G
  have hψ_filter : inducedNetFilter (Subtype.val ∘ ψ.toFun) = F := by
    rw [inducedNetFilter_comp, ← Net.inducedFilter_def, Net.inducedFilter_ofFilter, hmapG]
  exact ⟨ψ, by change inducedNetFilter _ ≤ _; rwa [hψ_filter],
    by rw [isAASubnet_iff_le, hψ_filter]⟩

/-- Net characterization of `oneSidedHalf` via one-sided subnets at `1 / 2`. -/
theorem convergesNet_oneSidedHalf_iff {D : Type*}
    [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D] (φ : D → unitInterval) (x : unitInterval) :
    oneSidedHalf.ConvergesNet φ x ↔
      (x ≠ halfUnitInterval ∧ Filter.Tendsto φ Filter.atTop (𝓝 x)) ∨
        (x = halfUnitInterval ∧
          ((∃ ψ : Net ↥leftHalfSet,
              Filter.Tendsto (Subtype.val ∘ ψ.toFun) Filter.atTop (𝓝 halfUnitInterval) ∧
                IsAASubnet (Subtype.val ∘ ψ.toFun) φ) ∨
            (∃ ψ : Net ↥rightHalfSet,
              Filter.Tendsto (Subtype.val ∘ ψ.toFun) Filter.atTop (𝓝 halfUnitInterval) ∧
                IsAASubnet (Subtype.val ∘ ψ.toFun) φ) ∨
            inducedNetFilter φ = pure halfUnitInterval)) := by
  rw [convergesNet_iff, convergesFilter_oneSidedHalf_iff]
  change (Filter.Tendsto φ Filter.atTop (𝓝 x) ∧
      (x = halfUnitInterval → leftHalfSet ∈ inducedNetFilter φ ∨
        rightHalfSet ∈ inducedNetFilter φ)) ↔ _
  by_cases hx : x = halfUnitInterval
  · subst hx
    simp only [ne_eq, not_true_eq_false, false_and, true_and, true_implies, false_or]; constructor
    · rintro ⟨hφ, hleft | hright⟩
      · exact Or.inl (exists_sub_net_of_mem_inducedNetFilter hφ hleft)
      · exact Or.inr (Or.inl (exists_sub_net_of_mem_inducedNetFilter hφ hright))
    · rintro (⟨ψ, hψ, hsub⟩ | ⟨ψ, hψ, hsub⟩ | hpure)
      · exact ⟨hsub.tendsto hψ, Or.inl (hsub (mem_inducedNetFilter_iff.mpr
          ⟨Classical.arbitrary ψ.Dom, fun d _ ↦ (ψ.toFun d).2⟩))⟩
      · exact ⟨hsub.tendsto hψ, Or.inr (hsub (mem_inducedNetFilter_iff.mpr
          ⟨Classical.arbitrary ψ.Dom, fun d _ ↦ (ψ.toFun d).2⟩))⟩
      · refine ⟨by change inducedNetFilter φ ≤ _; rw [hpure]; exact pure_le_nhds _, Or.inl ?_⟩
        rw [hpure, mem_pure]; exact halfUnitInterval_mem_leftHalfSet
  · simp [hx]

/-- `oneSidedHalf` is centered. -/
theorem isCentered_oneSidedHalf : oneSidedHalf.IsCentered := by
  rw [isCentered_iff_forall_pure]; intro x; rw [convergesFilter_oneSidedHalf_iff]
  exact ⟨pure_le_nhds x, fun hx ↦ hx ▸ Or.inl (mem_pure.mpr halfUnitInterval_mem_leftHalfSet)⟩
/-- `oneSidedHalf` is isotone. -/
theorem isIsotone_oneSidedHalf : oneSidedHalf.IsIsotone := by
  rw [isIsotone_iff_forall_le]; intro F G _ _ x hGF hFx
  rw [convergesFilter_oneSidedHalf_iff] at hFx ⊢
  exact ⟨hGF.trans hFx.1, fun hx ↦ (hFx.2 hx).imp (fun h ↦ hGF h) (fun h ↦ hGF h)⟩
/-- `oneSidedHalf` is a convergence (centered and isotone). -/
theorem isConvergence_oneSidedHalf : oneSidedHalf.IsConvergence :=
  ⟨isCentered_oneSidedHalf, isIsotone_oneSidedHalf⟩

private lemma inducedNetFilter_div_two {X : Type*} (s : ℕ → X) :
    inducedNetFilter (fun n : ℕ ↦ s (n / 2)) = inducedNetFilter s := by
  ext A; rw [mem_inducedNetFilter_iff, mem_inducedNetFilter_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun m hm ↦ ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨2 * M, fun n hn ↦ hM (n / 2) (by omega)⟩⟩
  simpa only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using hN (2 * m) (by omega)

/-- Parity interleaving `z_{2n} = s_n, z_{2n+1} = t_n` of sequences `s` in `[0, 1 / 2)` and `t`
in `(1 / 2, 1]` fails to `oneSidedHalf`-converge to `1 / 2`. -/
theorem not_convergesNet_oneSidedHalf_interleave {s t : ℕ → unitInterval}
    (hs : ∀ n, (s n : ℝ) < 1 / 2) (ht : ∀ n, 1 / 2 < (t n : ℝ)) :
    ¬ oneSidedHalf.ConvergesNet (fun n : ℕ ↦ if n % 2 = 0 then s (n / 2) else t (n / 2))
        halfUnitInterval := by
  rw [convergesNet_iff, convergesFilter_oneSidedHalf_iff]; rintro ⟨_, hside⟩
  rcases hside rfl with hleft | hright
  · obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp hleft
    have hmem := hN (2 * N + 1) (by omega)
    have hodd : (2 * N + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * N + 1) / 2 = N := by omega
    simp only [hodd, ↓reduceIte, hdiv, mem_leftHalfSet_iff] at hmem; linarith [ht N]
  · obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp hright
    have hmem := hN (2 * N) (by omega)
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      mem_rightHalfSet_iff] at hmem; linarith [hs N]

/-- `oneSidedHalf` is not stable: interleaving strict left-hand and right-hand sequences
converging to `1 / 2` destroys one-sided tail confinement. -/
theorem not_isStable_oneSidedHalf : ¬ oneSidedHalf.IsStable := by
  intro hstable
  let φ : ℕ → unitInterval := fun n ↦ leftApproachSeq (n / 2)
  let ψ : ℕ → unitInterval := fun n ↦ rightApproachSeq (n / 2)
  let ρ : ℕ → unitInterval :=
    fun n ↦ if n % 2 = 0 then leftApproachSeq (n / 2) else rightApproachSeq (n / 2)
  have hφ : oneSidedHalf.ConvergesNet φ halfUnitInterval := by
    rw [convergesNet_iff]
    refine (oneSidedHalf.convergesFilter_congr (inducedNetFilter_div_two leftApproachSeq)).mpr ?_
    rw [convergesFilter_oneSidedHalf_iff]
    exact ⟨tendsto_leftApproachSeq, fun _ ↦ Or.inl (mem_inducedNetFilter_iff.mpr
      ⟨0, fun n _ ↦ mem_leftHalfSet_iff.mpr (coe_leftApproachSeq_lt_half n).le⟩)⟩
  have hψ : oneSidedHalf.ConvergesNet ψ halfUnitInterval := by
    rw [convergesNet_iff]
    refine (oneSidedHalf.convergesFilter_congr (inducedNetFilter_div_two rightApproachSeq)).mpr ?_
    rw [convergesFilter_oneSidedHalf_iff]
    exact ⟨tendsto_rightApproachSeq, fun _ ↦ Or.inr (mem_inducedNetFilter_iff.mpr
      ⟨0, fun n _ ↦ mem_rightHalfSet_iff.mpr (half_lt_coe_rightApproachSeq n).le⟩)⟩
  have hmix : IsNetMixing φ ψ ρ := fun n ↦ by by_cases hn : n % 2 = 0 <;> simp [φ, ψ, ρ, hn]
  exact not_convergesNet_oneSidedHalf_interleave coe_leftApproachSeq_lt_half
    half_lt_coe_rightApproachSeq (isStable_iff.mp hstable hφ hψ hmix)

/-- `oneSidedHalf` is not a limit convergence. -/
theorem not_isLimit_oneSidedHalf : ¬ oneSidedHalf.IsLimit := fun h ↦ not_isStable_oneSidedHalf h.2
/-- `oneSidedHalf` is not induced by any topology on `unitInterval`. -/
theorem not_isTopological_oneSidedHalf : ¬ oneSidedHalf.IsTopological :=
  fun h ↦ not_isLimit_oneSidedHalf h.isPretopological.isPseudotopological.isLimit

end Preconvergence
end OneSidedInterval

/-! ### Path-Concatenation and Closed Binary Pasting Counterexample -/

section PastingCounterexample

/-- Every scaled parameter `(t : ℝ) / 2` lies in `unitInterval`. -/
theorem leftHalfFun_mem_unitInterval (t : unitInterval) : (t : ℝ) / 2 ∈ unitInterval :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
/-- Affine map `t ↦ t / 2` from `unitInterval` onto `[0, 1 / 2]`. -/
noncomputable def leftHalfFun (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, leftHalfFun_mem_unitInterval t⟩
theorem leftHalfFun_def (t : unitInterval) :
    leftHalfFun t = ⟨(t : ℝ) / 2, leftHalfFun_mem_unitInterval t⟩ := by rfl
@[simp, grind =] theorem coe_leftHalfFun (t : unitInterval) :
    (leftHalfFun t : ℝ) = (t : ℝ) / 2 := by rfl
@[simp] theorem leftHalfFun_zero : leftHalfFun 0 = 0 := by ext; simp
@[simp] theorem leftHalfFun_one : leftHalfFun 1 = halfUnitInterval := by ext; simp

/-- `leftHalfFun` is continuous into `Preconvergence.oneSidedHalf`. -/
theorem isContinuous_leftHalfFun_oneSidedHalf :
    Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
      Preconvergence.oneSidedHalf leftHalfFun := by
  have hcont : Continuous leftHalfFun :=
    Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  intro F _ t hFt
  rw [Preconvergence.convergesFilter_ofTopologicalSpace_iff] at hFt
  rw [Preconvergence.convergesFilter_oneSidedHalf_iff]
  refine ⟨(Filter.map_mono hFt).trans (hcont.tendsto t), fun _ ↦ Or.inl ?_⟩
  refine Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun s _ ↦ ?_)
  rw [Set.mem_preimage, mem_leftHalfSet_iff, coe_leftHalfFun]; linarith [s.2.2]

/-- Bundled preconvergence path `t ↦ t / 2` from `0` to `1 / 2` in `oneSidedHalf`. -/
noncomputable def leftHalfPath :
    Preconvergence.Path Preconvergence.oneSidedHalf 0 halfUnitInterval where
  toContinuousMap := ⟨leftHalfFun, isContinuous_leftHalfFun_oneSidedHalf⟩
  source' := leftHalfFun_zero
  target' := leftHalfFun_one
theorem leftHalfPath_def : leftHalfPath =
    { toContinuousMap := ⟨leftHalfFun, isContinuous_leftHalfFun_oneSidedHalf⟩
      source' := leftHalfFun_zero, target' := leftHalfFun_one } := by rfl
@[simp, grind =] theorem leftHalfPath_apply (t : unitInterval) :
    leftHalfPath t = leftHalfFun t := by rfl

/-- Every shifted scaled parameter `(t : ℝ) / 2 + 1 / 2` lies in `unitInterval`. -/
theorem rightHalfFun_mem_unitInterval (t : unitInterval) :
    (t : ℝ) / 2 + 1 / 2 ∈ unitInterval := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
/-- Affine map `t ↦ t / 2 + 1 / 2` from `unitInterval` onto `[1 / 2, 1]`. -/
noncomputable def rightHalfFun (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2 + 1 / 2, rightHalfFun_mem_unitInterval t⟩
theorem rightHalfFun_def (t : unitInterval) :
    rightHalfFun t = ⟨(t : ℝ) / 2 + 1 / 2, rightHalfFun_mem_unitInterval t⟩ := by rfl
@[simp, grind =] theorem coe_rightHalfFun (t : unitInterval) :
    (rightHalfFun t : ℝ) = (t : ℝ) / 2 + 1 / 2 := by rfl
@[simp] theorem rightHalfFun_zero : rightHalfFun 0 = halfUnitInterval := by ext; simp
@[simp] theorem rightHalfFun_one : rightHalfFun 1 = 1 := by
  ext; rw [coe_rightHalfFun]; change (1 : ℝ) / 2 + 1 / 2 = 1; norm_num

/-- `rightHalfFun` is continuous into `Preconvergence.oneSidedHalf`. -/
theorem isContinuous_rightHalfFun_oneSidedHalf :
    Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
      Preconvergence.oneSidedHalf rightHalfFun := by
  have hcont : Continuous rightHalfFun :=
    Continuous.subtype_mk ((continuous_subtype_val.div_const 2).add continuous_const) _
  intro F _ t hFt
  rw [Preconvergence.convergesFilter_ofTopologicalSpace_iff] at hFt
  rw [Preconvergence.convergesFilter_oneSidedHalf_iff]
  refine ⟨(Filter.map_mono hFt).trans (hcont.tendsto t), fun _ ↦ Or.inr ?_⟩
  refine Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun s _ ↦ ?_)
  rw [Set.mem_preimage, mem_rightHalfSet_iff, coe_rightHalfFun]; linarith [s.2.1]

/-- Bundled preconvergence path `t ↦ t / 2 + 1 / 2` from `1 / 2` to `1` in `oneSidedHalf`. -/
noncomputable def rightHalfPath :
    Preconvergence.Path Preconvergence.oneSidedHalf halfUnitInterval 1 where
  toContinuousMap := ⟨rightHalfFun, isContinuous_rightHalfFun_oneSidedHalf⟩
  source' := rightHalfFun_zero
  target' := rightHalfFun_one
theorem rightHalfPath_def : rightHalfPath =
    { toContinuousMap := ⟨rightHalfFun, isContinuous_rightHalfFun_oneSidedHalf⟩
      source' := rightHalfFun_zero, target' := rightHalfFun_one } := by rfl
@[simp, grind =] theorem rightHalfPath_apply (t : unitInterval) :
    rightHalfPath t = rightHalfFun t := by rfl

/-- Concatenating `leftHalfPath` and `rightHalfPath` yields the identity on `unitInterval`. -/
@[simp] theorem pathConcatFun_leftHalfPath_rightHalfPath_apply (t : unitInterval) :
    pathConcatFun ⇑leftHalfPath ⇑rightHalfPath t = t := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [pathConcatFun_of_le_half ⇑leftHalfPath ⇑rightHalfPath ht]
    ext; simp only [leftHalfPath_apply, coe_leftHalfFun]; ring
  · rw [pathConcatFun_of_half_lt ⇑leftHalfPath ⇑rightHalfPath (not_le.mp ht)]
    ext; simp only [rightHalfPath_apply, coe_rightHalfFun]; ring
/-- Function-level identity `pathConcatFun ⇑leftHalfPath ⇑rightHalfPath = id`. -/
theorem pathConcatFun_leftHalfPath_rightHalfPath :
    pathConcatFun ⇑leftHalfPath ⇑rightHalfPath = _root_.id :=
  funext pathConcatFun_leftHalfPath_rightHalfPath_apply

/-- `𝓝 halfUnitInterval` does not converge to `halfUnitInterval` in `oneSidedHalf`. -/
theorem not_convergesFilter_oneSidedHalf_nhds_half :
    ¬ Preconvergence.oneSidedHalf.ConvergesFilter (𝓝 halfUnitInterval) halfUnitInterval := by
  rw [Preconvergence.convergesFilter_oneSidedHalf_iff]; rintro ⟨_, hside⟩
  rcases hside rfl with hleft | hright
  · obtain ⟨n, hn⟩ := (tendsto_rightApproachSeq.eventually hleft).exists
    exact not_le.mpr (half_lt_coe_rightApproachSeq n) (mem_leftHalfSet_iff.mp hn)
  · obtain ⟨n, hn⟩ := (tendsto_leftApproachSeq.eventually hright).exists
    exact not_le.mpr (coe_leftApproachSeq_lt_half n) (mem_rightHalfSet_iff.mp hn)

/-- `_root_.id` is discontinuous from `ofTopologicalSpace unitInterval` to `oneSidedHalf`. -/
theorem not_isContinuous_id_oneSidedHalf :
    ¬ Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
        Preconvergence.oneSidedHalf _root_.id := fun hid ↦
  not_convergesFilter_oneSidedHalf_nhds_half
    ((Preconvergence.oneSidedHalf.convergesFilter_congr Filter.map_id).mp (hid
      ((Preconvergence.convergesFilter_ofTopologicalSpace_iff
        (𝓝 halfUnitInterval) halfUnitInterval).mpr le_rfl)))

/-- `pathConcatFun ⇑leftHalfPath ⇑rightHalfPath` fails to be continuous into `oneSidedHalf`. -/
theorem not_isContinuous_pathConcatFun_leftHalfPath_rightHalfPath :
    ¬ Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
        Preconvergence.oneSidedHalf (pathConcatFun ⇑leftHalfPath ⇑rightHalfPath) := by
  rw [pathConcatFun_leftHalfPath_rightHalfPath]; exact not_isContinuous_id_oneSidedHalf

/-- Inclusion of `[0, 1 / 2]` into `(unitInterval, oneSidedHalf)` is continuous. -/
theorem isContinuous_subtype_val_leftHalfSet_oneSidedHalf :
    Preconvergence.IsContinuous
      ((Preconvergence.ofTopologicalSpace unitInterval).subspace leftHalfSet)
      Preconvergence.oneSidedHalf (Subtype.val : ↥leftHalfSet → unitInterval) := by
  intro F _ x hFx
  rw [Preconvergence.convergesFilter_subspace_iff,
    Preconvergence.convergesFilter_ofTopologicalSpace_iff] at hFx
  exact (Preconvergence.convergesFilter_oneSidedHalf_iff _ _).mpr ⟨hFx, fun _ ↦ Or.inl
    (Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun y _ ↦ y.2))⟩

/-- Inclusion of `[1 / 2, 1]` into `(unitInterval, oneSidedHalf)` is continuous. -/
theorem isContinuous_subtype_val_rightHalfSet_oneSidedHalf :
    Preconvergence.IsContinuous
      ((Preconvergence.ofTopologicalSpace unitInterval).subspace rightHalfSet)
      Preconvergence.oneSidedHalf (Subtype.val : ↥rightHalfSet → unitInterval) := by
  intro F _ x hFx
  rw [Preconvergence.convergesFilter_subspace_iff,
    Preconvergence.convergesFilter_ofTopologicalSpace_iff] at hFx
  exact (Preconvergence.convergesFilter_oneSidedHalf_iff _ _).mpr ⟨hFx, fun _ ↦ Or.inr
    (Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun y _ ↦ y.2))⟩

end PastingCounterexample

end Papers.arxiv_2412_11011
