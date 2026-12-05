module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.RectangleLabeling

import Papers.arxiv_2406_12149.SimplexCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for `k`-Parallel Approximate Counting

Formalization of the ROBP and streaming space lower bounds for `k`-parallel approximate counting
with additive error `n / 3` (`arXiv:2406.12149`, Section 5 and Section 1):

1. **Hypercube and potential function**: the integer cube `kParallelCube n k = {0, …, ⌊n/10⌋}^k`,
   pointwise potential `kParallelPhiPt`, and layer potential `kParallelPhi`.
2. **Potential growth and terminal upper bound**: initial nonnegativity
   (`kParallelPhi_start_nonneg`), single-step potential growth (`kParallelPhi_step_growth`) via
   cube-shift containment and boundary exclusion, and terminal potential upper bound
   (`kParallelPhi_final_le`).
3. **Main `k`-parallel lower bounds**: explicit algebraic width lower bound
   (`kParallel_width_explicit_lb`), output-distinctness lower bound `2 ^ k ≤ P.width`
   (`kParallel_width_two_pow`), interpolated lower bound `n ^ (k / 60) ≤ P.width`
   (`kParallel_width_lower_bound`), existential `Ω(k)`-exponent form (`intro_thm_k_par`), and
   streaming corollaries (`kParallel_stream_card_lower_bound`,
   `kParallel_stream_space_lower_bound`).

## Main declarations

- `Papers.arxiv_2406_12149.kParallelCube`,
  `Papers.arxiv_2406_12149.mem_kParallelCube`, `Papers.arxiv_2406_12149.kParallelCube_card`.
- `Papers.arxiv_2406_12149.kParallelPhiPt`,
`Papers.arxiv_2406_12149.le_kParallelPhiPt_of_mem`,
  `Papers.arxiv_2406_12149.kParallelPhiPt_eq_of_mem`,
  `Papers.arxiv_2406_12149.kParallelPhiPt_le_of_forall`, `Papers.arxiv_2406_12149.kParallelPhi`.
- `Papers.arxiv_2406_12149.kParallelPhi_start_nonneg`,
  `Papers.arxiv_2406_12149.kParallelPhi_step_growth`,
  `Papers.arxiv_2406_12149.kParallelPhi_final_le`.
- `Papers.arxiv_2406_12149.kParallel_width_explicit_lb`,
  `Papers.arxiv_2406_12149.kParallel_width_two_pow`,
`Papers.arxiv_2406_12149.kParallel_width_lower_bound`,
  `Papers.arxiv_2406_12149.intro_thm_k_par`,
  `Papers.arxiv_2406_12149.kParallel_stream_card_lower_bound`,
  `Papers.arxiv_2406_12149.kParallel_stream_space_lower_bound`.

## Source correspondence

From `main.tex` (`arXiv:2406.12149`):

- `\label{sec.k-par-lb}` (Section 5.2): `Papers.arxiv_2406_12149.kParallelCube`,
  `Papers.arxiv_2406_12149.kParallelPhiPt`, `Papers.arxiv_2406_12149.kParallelPhi`.
- `\label{lem.k-par.growth}`: `Papers.arxiv_2406_12149.kParallelPhi_start_nonneg`,
  `Papers.arxiv_2406_12149.kParallelPhi_step_growth`.
- `\label{lem.k-par.final}`: `Papers.arxiv_2406_12149.kParallelPhi_final_le`.
- `\label{thm.k-par-lb}`: `Papers.arxiv_2406_12149.kParallel_width_explicit_lb`,
`Papers.arxiv_2406_12149.kParallel_width_two_pow`,
  `Papers.arxiv_2406_12149.kParallel_width_lower_bound`.
- `\label{intro.thm.k-par}`: `Papers.arxiv_2406_12149.kParallel_width_lower_bound`,
`Papers.arxiv_2406_12149.intro_thm_k_par`,
  `Papers.arxiv_2406_12149.kParallel_stream_card_lower_bound`,
  `Papers.arxiv_2406_12149.kParallel_stream_space_lower_bound`.


-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

universe w

/-! ### 1. Hypercube and Potential Function -/

section Potential

/-- The discrete hypercube `{0, …, n / 10}^k` inside `Fin k → ℕ`. -/
def kParallelCube (n k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.range (n / 10 + 1)

/-- Membership characterization for `kParallelCube`. -/
@[simp, grind =]
theorem mem_kParallelCube {n k : ℕ} {x : Fin k → ℕ} :
    x ∈ kParallelCube n k ↔ ∀ j : Fin k, x j ≤ n / 10 := by
  simp only [kParallelCube, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- Cardinality of `kParallelCube n k`. -/
theorem kParallelCube_card (n k : ℕ) : (kParallelCube n k).card = (n / 10 + 1) ^ k := by
  rw [kParallelCube, Fintype.card_piFinset]
  simp

/-- Local potential `ϕ_t(x)` at lattice point `x : Fin k → ℕ` in layer `t` of a `k`-parallel
ROBP `P`: for `t ≤ n`, the supremum of `∑ j, R.2 j - ∑ j, x j` over rectangles `R` in layer `t`
containing `x` (and `0` if `n < t`). -/
noncomputable def kParallelPhiPt {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) (t : ℕ) (x : Fin k → ℕ) : ℕ :=
  if ht : t ≤ n then
    (kParallelRectSet P ⟨t, Nat.lt_succ_of_le ht⟩).sup fun R ↦
      @ite ℕ (rectMem R x) (Classical.propDecidable _)
        (∑ j : Fin k, R.2 j - ∑ j : Fin k, x j) 0
  else 0

/-- Any rectangle `R` in layer `t ≤ n` containing `x` bounds `kParallelPhiPt P t x` from below
by `∑ j, R.2 j - ∑ j, x j`. -/
theorem le_kParallelPhiPt_of_mem {k n t : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) (htn : t ≤ n)
    {x : Fin k → ℕ} {R : (Fin k → ℕ) × (Fin k → ℕ)}
    (hR : R ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_le htn⟩) (hxR : rectMem R x) :
    ∑ j : Fin k, R.2 j - ∑ j : Fin k, x j ≤ kParallelPhiPt P t x := by
  rw [kParallelPhiPt]
  simp only [htn, ↓reduceDIte]
  have hle := Finset.le_sup (f := fun R' : (Fin k → ℕ) × (Fin k → ℕ) ↦
    @ite ℕ (rectMem R' x) (Classical.propDecidable _)
      (∑ j : Fin k, R'.2 j - ∑ j : Fin k, x j) 0) hR
  simp only [hxR, ↓reduceIte] at hle
  exact hle

/-- When `n / 10 ≤ t ≤ n` and `x ∈ kParallelCube n k`, some rectangle `R₀` in layer `t`
containing `x` attains `kParallelPhiPt P t x = ∑ j, R₀.2 j - ∑ j, x j`. -/
theorem kParallelPhiPt_eq_of_mem {k n t : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    (htn : t ≤ n) (hnt : n / 10 ≤ t) {x : Fin k → ℕ} (hx : x ∈ kParallelCube n k) :
    ∃ R₀ ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_le htn⟩,
      rectMem R₀ x ∧ kParallelPhiPt P t x = ∑ j : Fin k, R₀.2 j - ∑ j : Fin k, x j := by
  classical
  have hxt : ∀ j : Fin k, x j ≤ t := fun j ↦ (mem_kParallelCube.mp hx j).trans hnt
  obtain ⟨Rw, hRw, hxRw⟩ := exists_rect_mem_kParallelRectSet htn P hxt
  let f : (Fin k → ℕ) × (Fin k → ℕ) → ℕ :=
    fun R ↦ ∑ j : Fin k, R.2 j - ∑ j : Fin k, x j
  let S : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    (kParallelRectSet P ⟨t, Nat.lt_succ_of_le htn⟩).filter fun R ↦ rectMem R x
  have hSne : S.Nonempty := ⟨Rw, Finset.mem_filter.mpr ⟨hRw, hxRw⟩⟩
  obtain ⟨R₀, hR₀S, hsup⟩ := Finset.exists_mem_eq_sup S hSne f
  rcases Finset.mem_filter.mp hR₀S with ⟨hR₀, hxR₀⟩
  refine ⟨R₀, hR₀, hxR₀, le_antisymm ?_ (le_kParallelPhiPt_of_mem P htn hR₀ hxR₀)⟩
  rw [kParallelPhiPt]
  simp only [htn, ↓reduceDIte]
  refine Finset.sup_le fun R hR ↦ ?_
  by_cases hxR : rectMem R x
  · simp only [hxR, ↓reduceIte]
    change f R ≤ f R₀
    rw [← hsup]
    exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨hR, hxR⟩)
  · simp only [hxR, ↓reduceIte]
    exact Nat.zero_le _

/-- Upper bound on `kParallelPhiPt P t x` from a uniform upper bound over rectangles in layer
`t ≤ n` containing `x`. -/
theorem kParallelPhiPt_le_of_forall {k n t M : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) (htn : t ≤ n) {x : Fin k → ℕ}
    (hM : ∀ R ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_le htn⟩,
      rectMem R x → ∑ j : Fin k, R.2 j - ∑ j : Fin k, x j ≤ M) :
    kParallelPhiPt P t x ≤ M := by
  rw [kParallelPhiPt]
  simp only [htn, ↓reduceDIte]
  refine Finset.sup_le fun R hR ↦ ?_
  by_cases hxR : rectMem R x
  · simp only [hxR, ↓reduceIte]
    exact hM R hR hxR
  · simp only [hxR, ↓reduceIte]
    exact Nat.zero_le _

/-- Total layer potential `Φ_t` of a `k`-parallel ROBP `P`, summed over `kParallelCube n k`. -/
noncomputable def kParallelPhi {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) (t : ℕ) : ℕ :=
  ∑ x ∈ kParallelCube n k, kParallelPhiPt P t x

end Potential

/-! ### 2. Potential Growth and Final Potential Bound -/

section PotentialBounds

/-- The initial `k`-parallel potential at layer `n / 10` is nonnegative. -/
theorem kParallelPhi_start_nonneg {k n : ℕ}
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) :
    0 ≤ kParallelPhi P (n / 10) :=
  Nat.zero_le _

private lemma kParallelPhiPt_mono_step {k n t : ℕ} (hnt : n / 10 ≤ t) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    {x : Fin k → ℕ} (hx : x ∈ kParallelCube n k) :
    kParallelPhiPt P t x ≤ kParallelPhiPt P (t + 1) x := by
  obtain ⟨R₀, hR₀, hxR₀, hphi⟩ := kParallelPhiPt_eq_of_mem P ht.le hnt hx
  obtain ⟨R₁, hR₁, hsub⟩ := prop_rect_k_par_step ht P hR₀ 0
  have hzero : (fun j : Fin k ↦ ((0 : Fin k → Fin 2) j : ℕ)) = 0 := funext fun _ ↦ rfl
  rw [hzero, rectShift_zero] at hsub
  have hxR₁ : rectMem R₁ x := rectMem_of_rectSub hsub hxR₀
  have hsum : ∑ j : Fin k, R₀.2 j ≤ ∑ j : Fin k, R₁.2 j :=
    Finset.sum_le_sum fun j _ ↦ (rectSub_iff.mp hsub j).2
  calc kParallelPhiPt P t x
      = ∑ j : Fin k, R₀.2 j - ∑ j : Fin k, x j := hphi
    _ ≤ ∑ j : Fin k, R₁.2 j - ∑ j : Fin k, x j := Nat.sub_le_sub_right hsum _
    _ ≤ kParallelPhiPt P (t + 1) x := le_kParallelPhiPt_of_mem P ht hR₁ hxR₁

private lemma kParallelPhiPt_growth_of_agree_le {k n t : ℕ} (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ))
    {x : Fin k → ℕ} {R₀ : (Fin k → ℕ) × (Fin k → ℕ)}
    (hR₀ : R₀ ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩)
    (hxR₀ : rectMem R₀ x) (hphi : kParallelPhiPt P t x = ∑ j : Fin k, R₀.2 j - ∑ j : Fin k, x j)
    (hagree : (Finset.univ.filter fun j : Fin k ↦ R₀.1 j = x j).card ≤ k / 10) :
    kParallelPhiPt P t x + (9 * k + 9) / 10 ≤ kParallelPhiPt P (t + 1) x := by
  let d : ℕ := (9 * k + 9) / 10
  have hd_sum : d + k / 10 = k := by omega
  let z : Fin k → Fin 2 := fun j ↦ if R₀.1 j < x j then 1 else 0
  have hx_shift : rectMem (rectShift R₀ (fun j ↦ (z j : ℕ))) x := by
    rw [rectMem_iff]
    intro j
    rw [rectShift_fst_apply, rectShift_snd_apply]
    have hmem := rectMem_iff.mp hxR₀ j
    by_cases hlt : R₀.1 j < x j
    · simp only [z, hlt, ↓reduceIte, Fin.val_one]
      omega
    · simp only [z, hlt, ↓reduceIte, Fin.val_zero]
      omega
  obtain ⟨R₂, hR₂, hsub⟩ := prop_rect_k_par_step ht P hR₀ z
  have hxR₂ : rectMem R₂ x := rectMem_of_rectSub hsub hx_shift
  have hfilt_diff : (Finset.univ.filter fun j : Fin k ↦ R₀.1 j < x j) =
      Finset.univ \ (Finset.univ.filter fun j : Fin k ↦ R₀.1 j = x j) := by
    ext j
    have hle : R₀.1 j ≤ x j := (rectMem_iff.mp hxR₀ j).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  have hd_le_card : d ≤ (Finset.univ.filter fun j : Fin k ↦ R₀.1 j < x j).card := by
    rw [hfilt_diff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hz_sum : (Finset.univ.filter fun j : Fin k ↦ R₀.1 j < x j).card =
      ∑ j : Fin k, (z j : ℕ) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : R₀.1 j < x j <;> simp [z, hlt]
  have hR₂_sum : ∑ j : Fin k, R₀.2 j + d ≤ ∑ j : Fin k, R₂.2 j := by
    have hshift_le : ∑ j : Fin k, (R₀.2 j + (z j : ℕ)) ≤ ∑ j : Fin k, R₂.2 j :=
      Finset.sum_le_sum fun j _ ↦ by
        have hj := (rectSub_iff.mp hsub j).2
        rwa [rectShift_snd_apply] at hj
    rw [Finset.sum_add_distrib] at hshift_le
    linarith [hd_le_card, hz_sum]
  have hx_le_R₀ : ∑ j : Fin k, x j ≤ ∑ j : Fin k, R₀.2 j :=
    Finset.sum_le_sum fun j _ ↦ (rectMem_iff.mp hxR₀ j).2
  calc kParallelPhiPt P t x + d
      = ∑ j : Fin k, R₀.2 j - ∑ j : Fin k, x j + d := by rw [hphi]
    _ = ∑ j : Fin k, R₀.2 j + d - ∑ j : Fin k, x j := (Nat.sub_add_comm hx_le_R₀).symm
    _ ≤ ∑ j : Fin k, R₂.2 j - ∑ j : Fin k, x j := Nat.sub_le_sub_right hR₂_sum _
    _ ≤ kParallelPhiPt P (t + 1) x := le_kParallelPhiPt_of_mem P ht hR₂ hxR₂

private lemma card_filter_agree_cube_le (n k : ℕ) (R : (Fin k → ℕ) × (Fin k → ℕ))
    (S : Finset (Fin k)) :
    ((kParallelCube n k).filter fun x ↦ ∀ j ∈ S, x j = R.1 j).card ≤
      (n / 10 + 1) ^ (k - S.card) := by
  let T : Finset (Fin k → ℕ) := (kParallelCube n k).filter fun x ↦ ∀ j ∈ S, x j = R.1 j
  let U : Finset (↑(Finset.univ \ S) → ℕ) :=
    Fintype.piFinset fun _ : ↑(Finset.univ \ S) ↦ Finset.range (n / 10 + 1)
  have hle : T.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun x j ↦ x j.1) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      have hxC : x ∈ kParallelCube n k := (Finset.mem_filter.mp hx).1
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact mem_kParallelCube.mp hxC j.1
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext j
      by_cases hj : j ∈ S
      · exact (hx.2 j hj).trans (hy.2 j hj).symm
      · have hj' : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        exact congrFun hxy ⟨j, hj'⟩
  have hU : U.card = (n / 10 + 1) ^ (k - S.card) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  exact hU ▸ hle

/-- Single-step potential growth: for `1 ≤ k` and `n / 10 ≤ t < n`,
`Φ_{t+1} - Φ_t ≥ d * ((⌊n/10⌋ + 1)^k - P.width * 2^k * (⌊n/10⌋ + 1)^(d - 1))` where
`d = (9 * k + 9) / 10 = ⌈9k/10⌉`. -/
theorem kParallelPhi_step_growth {k n t : ℕ} (hk : 1 ≤ k) (hnt : n / 10 ≤ t) (ht : t < n)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) :
    (((9 * k + 9) / 10 : ℕ) : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
        (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ ((9 * k + 9) / 10 - 1)) ≤
      (kParallelPhi P (t + 1) : ℤ) - (kParallelPhi P t : ℤ) := by
  classical
  let d : ℕ := (9 * k + 9) / 10
  have hd_pos : 1 ≤ d := by omega
  have hsub_eq : k - (k / 10 + 1) = d - 1 := by omega
  let Bad : Finset (Fin k → ℕ) :=
    (kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩).biUnion fun R ↦
      ((Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1)).biUnion fun S ↦
        (kParallelCube n k).filter fun x ↦ ∀ j ∈ S, x j = R.1 j
  have hBad_sub : Bad ⊆ kParallelCube n k := by
    intro x hx
    simp only [Bad, Finset.mem_biUnion, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, _, hxC, _⟩
    exact hxC
  have hBad_card : Bad.card ≤ P.width * 2 ^ k * (n / 10 + 1) ^ (d - 1) := by
    have h1 : Bad.card ≤ ∑ _R ∈ kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩,
        (((Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1)).card *
          (n / 10 + 1) ^ (d - 1)) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun R _ ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1),
              ((kParallelCube n k).filter fun x ↦ ∀ j ∈ S, x j = R.1 j).card
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1),
              (n / 10 + 1) ^ (d - 1) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hScard : S.card = k / 10 + 1 := (Finset.mem_powersetCard.mp hS).2
            simpa [hScard, hsub_eq] using card_filter_agree_cube_le n k R S
        _ = ((Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1)).card *
              (n / 10 + 1) ^ (d - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hpow_card : ((Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1)).card ≤ 2 ^ k := by
      have hsub : (Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1) ⊆
          (Finset.univ : Finset (Fin k)).powerset :=
        fun S hS ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    have hrect_card : (kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩).card ≤ P.width :=
      kParallelRectSet_card_le P _
    rw [Finset.sum_const, smul_eq_mul] at h1
    calc Bad.card
        ≤ (kParallelRectSet P ⟨t, Nat.lt_succ_of_lt ht⟩).card *
            (((Finset.univ : Finset (Fin k)).powersetCard (k / 10 + 1)).card *
              (n / 10 + 1) ^ (d - 1)) := h1
      _ ≤ P.width * (2 ^ k * (n / 10 + 1) ^ (d - 1)) :=
          Nat.mul_le_mul hrect_card (Nat.mul_le_mul_right _ hpow_card)
      _ = P.width * 2 ^ k * (n / 10 + 1) ^ (d - 1) := by ring
  let Good : Finset (Fin k → ℕ) := kParallelCube n k \ Bad
  have hGood_step : ∀ x ∈ Good, kParallelPhiPt P t x + d ≤ kParallelPhiPt P (t + 1) x := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxBad⟩
    obtain ⟨R₀, hR₀, hxR₀, hphi⟩ := kParallelPhiPt_eq_of_mem P ht.le hnt hxC
    have hagree : (Finset.univ.filter fun j : Fin k ↦ R₀.1 j = x j).card ≤ k / 10 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨S, hSA, hScard⟩ :=
        Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      have hx_in_Bad : x ∈ Bad := by
        refine Finset.mem_biUnion.mpr ⟨R₀, hR₀, Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
        · exact Finset.mem_filter.mpr ⟨hxC, fun j hj ↦ (Finset.mem_filter.mp (hSA hj)).2.symm⟩
      exact hxBad hx_in_Bad
    exact kParallelPhiPt_growth_of_agree_le ht P hR₀ hxR₀ hphi hagree
  have hGood_int : ∀ x ∈ Good,
      (d : ℤ) ≤ (kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ) := by
    intro x hx
    have hnat : (kParallelPhiPt P t x + d : ℤ) ≤ (kParallelPhiPt P (t + 1) x : ℤ) := by
      exact_mod_cast hGood_step x hx
    linarith
  have hBad_int : ∀ x ∈ Bad,
      (0 : ℤ) ≤ (kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ) := by
    intro x hx
    have hnat : (kParallelPhiPt P t x : ℤ) ≤ (kParallelPhiPt P (t + 1) x : ℤ) := by
      exact_mod_cast kParallelPhiPt_mono_step hnt ht P (hBad_sub hx)
    linarith
  have hsplit : (kParallelPhi P (t + 1) : ℤ) - (kParallelPhi P t : ℤ) =
      (∑ x ∈ Good, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ))) +
        ∑ x ∈ Bad, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ)) := by
    rw [kParallelPhi, kParallelPhi]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hBad_sub, add_comm]
  have hsum_good : (Good.card : ℤ) * (d : ℤ) ≤
      ∑ x ∈ Good, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ)) := by
    calc (Good.card : ℤ) * (d : ℤ) = ∑ _x ∈ Good, (d : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Good, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ)) :=
          Finset.sum_le_sum hGood_int
  have hsum_bad : (0 : ℤ) ≤
      ∑ x ∈ Bad, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ)) :=
    Finset.sum_nonneg hBad_int
  have hcard_eq : (Good.card : ℤ) = ((n / 10 + 1 : ℕ) : ℤ) ^ k - (Bad.card : ℤ) := by
    have hnat := Finset.card_sdiff_of_subset hBad_sub
    have hle : Bad.card ≤ (kParallelCube n k).card := Finset.card_le_card hBad_sub
    have hcube := kParallelCube_card n k
    have hcast : (Good.card : ℤ) = ((kParallelCube n k).card : ℤ) - (Bad.card : ℤ) := by
      have hz : ((kParallelCube n k \ Bad).card : ℤ) =
          (((kParallelCube n k).card - Bad.card : ℕ) : ℤ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hle] at hz
    rw [hcast, hcube]
    push_cast
    rfl
  have hBad_int_le : (Bad.card : ℤ) ≤
      (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1) := by
    exact_mod_cast hBad_card
  have hd_nonneg : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  calc (d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
        (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1))
      ≤ (d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k - (Bad.card : ℤ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd_nonneg
    _ = (Good.card : ℤ) * (d : ℤ) := by rw [← hcard_eq, mul_comm]
    _ ≤ (∑ x ∈ Good, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ))) +
          ∑ x ∈ Bad, ((kParallelPhiPt P (t + 1) x : ℤ) - (kParallelPhiPt P t x : ℤ)) := by
        linarith
    _ = (kParallelPhi P (t + 1) : ℤ) - (kParallelPhi P t : ℤ) := hsplit.symm

/-- Terminal potential upper bound: if `P` computes `k`-parallel approximate counting on length
`n` with error `n / 3`, then `Φ_n ≤ (⌊n/10⌋ + 1)^k * (2 * k * n / 3)`. -/
theorem kParallelPhi_final_le {k n : ℕ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n ((n : ℝ) / 3) P) :
    (kParallelPhi P n : ℝ) ≤ (((n / 10 + 1 : ℕ) : ℝ) ^ k) * (2 * (k : ℝ) * (n : ℝ) / 3) := by
  have hpt : ∀ x ∈ kParallelCube n k,
      (kParallelPhiPt P n x : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) / 3 := by
    intro x _
    have hle_floor : kParallelPhiPt P n x ≤ Nat.floor (2 * (k : ℝ) * (n : ℝ) / 3) := by
      refine kParallelPhiPt_le_of_forall P le_rfl fun R hR hxR ↦ ?_
      refine Nat.le_floor ?_
      have hx_le : ∑ j : Fin k, x j ≤ ∑ j : Fin k, R.2 j :=
        Finset.sum_le_sum fun j _ ↦ (rectMem_iff.mp hxR j).2
      have hcast : ((∑ j : Fin k, R.2 j - ∑ j : Fin k, x j : ℕ) : ℝ) =
          ∑ j : Fin k, ((R.2 j : ℝ) - (x j : ℝ)) := by
        rw [Nat.cast_sub hx_le, Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib]
      rw [hcast]
      have hR' : R ∈ kParallelRectSet P (Fin.last n) := by simpa [Fin.last] using hR
      calc ∑ j : Fin k, ((R.2 j : ℝ) - (x j : ℝ))
          ≤ ∑ j : Fin k, ((R.2 j : ℝ) - (R.1 j : ℝ)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hlo : (R.1 j : ℝ) ≤ (x j : ℝ) := by exact_mod_cast (rectMem_iff.mp hxR j).1
            linarith
        _ ≤ ∑ _j : Fin k, (2 * ((n : ℝ) / 3)) :=
            Finset.sum_le_sum fun j _ ↦ (prop_rect_k_par_final hP hR' j).2
        _ = 2 * (k : ℝ) * (n : ℝ) / 3 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hfloor_le : (Nat.floor (2 * (k : ℝ) * (n : ℝ) / 3) : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) / 3 :=
      Nat.floor_le (by positivity)
    exact (by exact_mod_cast hle_floor : (kParallelPhiPt P n x : ℝ) ≤ _).trans hfloor_le
  rw [kParallelPhi, Nat.cast_sum]
  calc ∑ x ∈ kParallelCube n k, (kParallelPhiPt P n x : ℝ)
      ≤ ∑ _x ∈ kParallelCube n k, (2 * (k : ℝ) * (n : ℝ) / 3) := Finset.sum_le_sum hpt
    _ = ((kParallelCube n k).card : ℝ) * (2 * (k : ℝ) * (n : ℝ) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((n / 10 + 1 : ℕ) : ℝ) ^ k) * (2 * (k : ℝ) * (n : ℝ) / 3) := by
        rw [kParallelCube_card, Nat.cast_pow]

end PotentialBounds

/-! ### 3. Main `k`-Parallel ROBP and Streaming Lower Bounds -/

section MainLowerBounds

/-- Explicit algebraic width lower bound for `k`-parallel approximate counting: for `1 ≤ k`,
`1 ≤ n`, any ROBP computing `approxCountParallelRel k n (n / 3)` has width at least
`(43 / 243) * (⌊n/10⌋ + 1)^(⌊k/10⌋ + 1) / 2^k`. -/
theorem kParallel_width_explicit_lb {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n ((n : ℝ) / 3) P) :
    (43 / 243 : ℝ) * ((n / 10 : ℕ) + 1 : ℝ) ^ (k / 10 + 1) / (2 : ℝ) ^ k ≤ (P.width : ℝ) := by
  let d : ℕ := (9 * k + 9) / 10
  have hd_exp : k / 10 + 1 + (d - 1) = k := by omega
  let m : ℝ := ((n / 10 : ℕ) + 1 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hm_pow_split : m ^ k = m ^ (k / 10 + 1) * m ^ (d - 1) := by
    rw [← pow_add, hd_exp]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmd_pos : (0 : ℝ) < m ^ (d - 1) := pow_pos hm_pos _
  let bracket : ℝ := m ^ k - (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1)
  by_cases hneg : bracket < 0
  · have hlt : m ^ (k / 10 + 1) * m ^ (d - 1) < (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1) := by
      rw [← hm_pow_split]
      linarith [show bracket = m ^ k - (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1) from rfl]
    have hlt' : m ^ (k / 10 + 1) < (P.width : ℝ) * (2 : ℝ) ^ k :=
      (mul_lt_mul_iff_left₀ hmd_pos).mp hlt
    have hdiv : m ^ (k / 10 + 1) / (2 : ℝ) ^ k < (P.width : ℝ) := (div_lt_iff₀ h2k_pos).mpr hlt'
    have hpos_term : 0 ≤ m ^ (k / 10 + 1) / (2 : ℝ) ^ k := by positivity
    calc (43 / 243 : ℝ) * m ^ (k / 10 + 1) / (2 : ℝ) ^ k
        = (43 / 243 : ℝ) * (m ^ (k / 10 + 1) / (2 : ℝ) ^ k) := by ring
      _ ≤ 1 * (m ^ (k / 10 + 1) / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos_term
      _ ≤ (P.width : ℝ) := by linarith
  · have hbr_nonneg : 0 ≤ bracket := not_lt.mp hneg
    have hstep_sum :
        ((n - n / 10 : ℕ) : ℤ) * ((d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
            (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1))) ≤
          (kParallelPhi P n : ℤ) - (kParallelPhi P (n / 10) : ℤ) := by
      have htel : ∑ t ∈ Finset.Ico (n / 10) n,
          ((kParallelPhi P (t + 1) : ℤ) - (kParallelPhi P t : ℤ)) =
            (kParallelPhi P n : ℤ) - (kParallelPhi P (n / 10) : ℤ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hsub := Finset.sum_range_sub (fun i ↦ (kParallelPhi P (n / 10 + i) : ℤ)) (n - n / 10)
        have hsum_eq : ∑ x ∈ Finset.range (n - n / 10),
            ((kParallelPhi P (n / 10 + x + 1) : ℤ) - (kParallelPhi P (n / 10 + x) : ℤ)) =
            ∑ x ∈ Finset.range (n - n / 10),
            ((kParallelPhi P (n / 10 + (x + 1)) : ℤ) - (kParallelPhi P (n / 10 + x) : ℤ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_assoc]
        rw [hsum_eq, hsub, Nat.add_sub_of_le (Nat.div_le_self n 10), add_zero]
      rw [← htel]
      calc ((n - n / 10 : ℕ) : ℤ) * ((d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
              (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1)))
          = ∑ _t ∈ Finset.Ico (n / 10) n, ((d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
              (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico (n / 10) n,
              ((kParallelPhi P (t + 1) : ℤ) - (kParallelPhi P t : ℤ)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rcases Finset.mem_Ico.mp ht with ⟨hnt, htn⟩
            exact kParallelPhi_step_growth hk hnt htn P
    have hphi_lb_int :
        ((n - n / 10 : ℕ) : ℤ) * ((d : ℤ) * (((n / 10 + 1 : ℕ) : ℤ) ^ k -
            (P.width : ℤ) * (2 : ℤ) ^ k * ((n / 10 + 1 : ℕ) : ℤ) ^ (d - 1))) ≤
          (kParallelPhi P n : ℤ) := by
      have hnonneg := Int.natCast_nonneg (kParallelPhi P (n / 10))
      linarith
    have hphi_lb_real : ((n - n / 10 : ℕ) : ℝ) * (d : ℝ) * bracket ≤ (kParallelPhi P n : ℝ) := by
      have hcast : ((n - n / 10 : ℕ) : ℝ) * ((d : ℝ) * ((((n / 10 + 1 : ℕ) : ℝ) ^ k) -
          (P.width : ℝ) * (2 : ℝ) ^ k * (((n / 10 + 1 : ℕ) : ℝ) ^ (d - 1)))) ≤
          (kParallelPhi P n : ℝ) := by
        exact_mod_cast hphi_lb_int
      have hm_cast : ((n / 10 + 1 : ℕ) : ℝ) = m := by push_cast; rfl
      rw [hm_cast] at hcast
      have hmul_eq : ((n - n / 10 : ℕ) : ℝ) * (d : ℝ) * bracket =
          ((n - n / 10 : ℕ) : ℝ) * ((d : ℝ) * (m ^ k -
            (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1))) := by
        dsimp only [bracket]
        ring
      linarith
    have hn_910 : 9 * (n : ℝ) / 10 ≤ ((n - n / 10 : ℕ) : ℝ) := by
      have hle : n / 10 ≤ n := Nat.div_le_self n 10
      have h10 : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
      have h10r : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10
      rw [Nat.cast_sub hle]
      linarith
    have hk_910 : 9 * (k : ℝ) / 10 ≤ (d : ℝ) := by
      have h10 : 9 * k ≤ 10 * d := by omega
      have h10r : (9 : ℝ) * (k : ℝ) ≤ 10 * (d : ℝ) := by exact_mod_cast h10
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hprod_lb : (81 / 100 : ℝ) * (k : ℝ) * (n : ℝ) * bracket ≤
        ((n - n / 10 : ℕ) : ℝ) * (d : ℝ) * bracket := by
      have h1 : (9 * (n : ℝ) / 10) * (9 * (k : ℝ) / 10) ≤ ((n - n / 10 : ℕ) : ℝ) * (d : ℝ) :=
        mul_le_mul hn_910 hk_910 (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hbr_nonneg
      linarith [show (81 / 100 : ℝ) * (k : ℝ) * (n : ℝ) * bracket =
          (9 * (n : ℝ) / 10) * (9 * (k : ℝ) / 10) * bracket by ring]
    have hfin := kParallelPhi_final_le hP
    have hcomb : (81 / 100 : ℝ) * (k : ℝ) * (n : ℝ) * bracket ≤
        m ^ k * (2 * (k : ℝ) * (n : ℝ) / 3) := by
      have hm_cast : ((n / 10 + 1 : ℕ) : ℝ) = m := by push_cast; rfl
      rw [hm_cast] at hfin
      exact (hprod_lb.trans hphi_lb_real).trans hfin
    have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
    have hdiv_kn : (81 / 100 : ℝ) * bracket ≤ (2 / 3 : ℝ) * m ^ k := by
      have hmul : (81 / 100 : ℝ) * bracket * ((k : ℝ) * (n : ℝ)) ≤
          ((2 / 3 : ℝ) * m ^ k) * ((k : ℝ) * (n : ℝ)) := by
        linarith [show (81 / 100 : ℝ) * (k : ℝ) * (n : ℝ) * bracket =
            (81 / 100 : ℝ) * bracket * ((k : ℝ) * (n : ℝ)) by ring,
          show m ^ k * (2 * (k : ℝ) * (n : ℝ) / 3) =
            ((2 / 3 : ℝ) * m ^ k) * ((k : ℝ) * (n : ℝ)) by ring]
      exact (mul_le_mul_iff_left₀ hkn_pos).mp hmul
    have h43 : (43 / 243 : ℝ) * m ^ k ≤ (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1) := by
      have hbr_def : bracket = m ^ k - (P.width : ℝ) * (2 : ℝ) ^ k * m ^ (d - 1) := by rfl
      rw [hbr_def] at hdiv_kn
      linarith
    rw [hm_pow_split] at h43
    have h43' : (43 / 243 : ℝ) * m ^ (k / 10 + 1) * m ^ (d - 1) ≤
        ((P.width : ℝ) * (2 : ℝ) ^ k) * m ^ (d - 1) := by
      linarith [show (43 / 243 : ℝ) * (m ^ (k / 10 + 1) * m ^ (d - 1)) =
          (43 / 243 : ℝ) * m ^ (k / 10 + 1) * m ^ (d - 1) by ring]
    have hcancel : (43 / 243 : ℝ) * m ^ (k / 10 + 1) ≤ (P.width : ℝ) * (2 : ℝ) ^ k :=
      (mul_le_mul_iff_left₀ hmd_pos).mp h43'
    exact (div_le_iff₀ h2k_pos).mpr hcancel

/-- Output-distinctness lower bound: for `1 ≤ n`, any ROBP computing
`approxCountParallelRel k n (n / 3)` has width at least `2 ^ k`. -/
theorem kParallel_width_two_pow {k n : ℕ} (hn : 1 ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n ((n : ℝ) / 3) P) :
    2 ^ k ≤ P.width := by
  classical
  let f : (Fin k → Fin 2) → (Fin k → ℝ) := fun z ↦ P.run fun _ ↦ z
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ hfz
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 := computesApproxCountParallel_iff.mp hP (fun _ ↦ z₁) j
    have h2 := computesApproxCountParallel_iff.mp hP (fun _ ↦ z₂) j
    have hval : f z₁ j = f z₂ j := congrFun hfz j
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpc : ∀ z : Fin k → Fin 2,
        parallelCoordCount j (fun _ : Fin n ↦ z) = if z j = 1 then n else 0 := by
      intro z
      rw [parallelCoordCount_eq_card_filter]
      by_cases hz : z j = 1 <;> simp [hz]
    rw [hpc z₁] at h1
    rw [hpc z₂] at h2
    rcases Fin.exists_fin_two.mp ⟨z₁ j, rfl⟩ with hz1 | hz1 <;>
      rcases Fin.exists_fin_two.mp ⟨z₂ j, rfl⟩ with hz2 | hz2
    · exact hj (hz1.trans hz2.symm)
    · simp only [hz1, zero_ne_one, ↓reduceIte, Nat.cast_zero, sub_zero, abs_le] at h1
      simp only [hz2, ↓reduceIte, abs_le] at h2
      have hrun_eq : P.run (fun _ ↦ z₁) j = P.run (fun _ ↦ z₂) j := hval
      linarith
    · simp only [hz1, ↓reduceIte, abs_le] at h1
      simp only [hz2, zero_ne_one, ↓reduceIte, Nat.cast_zero, sub_zero, abs_le] at h2
      have hrun_eq : P.run (fun _ ↦ z₁) j = P.run (fun _ ↦ z₂) j := hval
      linarith
    · exact hj (hz1.trans hz2.symm)
  have hsub : (Finset.univ : Finset (Fin k → Fin 2)).image f ⊆ Finset.univ.image P.run := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
    exact Finset.mem_image.mpr ⟨fun _ ↦ z, Finset.mem_univ _, rfl⟩
  calc 2 ^ k
      = Fintype.card (Fin k → Fin 2) := by simp
    _ = (Finset.univ : Finset (Fin k → Fin 2)).card := (Finset.card_univ).symm
    _ = ((Finset.univ : Finset (Fin k → Fin 2)).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.image P.run).card := Finset.card_le_card hsub
    _ ≤ P.width := P.card_image_run_le_width

/-- Main `k`-parallel ROBP lower bound: for `1 ≤ k` and `3 * k ≤ n`, any ROBP computing
`approxCountParallelRel k n (n / 3)` has width at least `n ^ (k / 60)`. -/
theorem kParallel_width_lower_bound {k n : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n ((n : ℝ) / 3) P) :
    (n : ℝ) ^ ((k : ℝ) / 60) ≤ (P.width : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h2 : (2 : ℝ) ^ k ≤ (P.width : ℝ) := by
    exact_mod_cast kParallel_width_two_pow hn1 hP
  have hbound := kParallel_width_explicit_lb hk hn1 hP
  exact kPar_width_interpolation hk hn P.one_le_width h2 hbound

/-- Existential `n^{Ω(k)}` form of the `k`-parallel ROBP lower bound: there exists a constant
`c > 0` such that for all `k ≥ 1`, `n ≥ 3 * k`, any ROBP solving `k`-parallel approximate
counting on length `n` with error `n / 3` has width at least `n ^ (c * k)`. -/
theorem intro_thm_k_par :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 1 ≤ k → 3 * k ≤ n →
      ∀ P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ),
        ComputesApproxCountParallel k n ((n : ℝ) / 3) P →
          (n : ℝ) ^ (c * (k : ℝ)) ≤ (P.width : ℝ) := by
  refine ⟨1 / 60, by norm_num, fun k n hk hn P hP ↦ ?_⟩
  rw [show (1 / 60 : ℝ) * (k : ℝ) = (k : ℝ) / 60 by ring]
  exact kParallel_width_lower_bound hk hn hP

/-- Finite-state streaming lower bound: any token streaming algorithm with finite state space `S`
solving `k`-parallel approximate counting on length `n ≥ 3 * k` (`k ≥ 1`) with error `n / 3`
satisfies `n ^ (k / 60) ≤ Fintype.card S`. -/
theorem kParallel_stream_card_lower_bound {k n : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountParallel k n ((n : ℝ) / 3) A) :
    (n : ℝ) ^ ((k : ℝ) / 60) ≤ (Fintype.card S : ℝ) := by
  obtain ⟨hP, hw⟩ := hA.toROBP
  have hlb := kParallel_width_lower_bound hk hn hP
  have hw_real : ((streamingToROBP A n).width : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hw
  exact hlb.trans hw_real

/-- Bit-space streaming lower bound: any token streaming algorithm with finite state space `S`
solving `k`-parallel approximate counting on length `n ≥ 3 * k` (`k ≥ 1`) with error `n / 3`
uses at least `(k / 60) * log₂ n` bits of space. -/
theorem kParallel_stream_space_lower_bound {k n : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountParallel k n ((n : ℝ) / 3) A) :
    ((k : ℝ) / 60) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Fintype.card S : ℝ) := by
  have hcard := kParallel_stream_card_lower_bound hk hn hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((k : ℝ) / 60) := Real.rpow_pos_of_pos hn_pos _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hcard
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog

/-- Streaming `SpaceLE` lower bound for `k`-parallel approximate counting: any deterministic
streaming algorithm `A` solving `ApproxCount_{k-parallel}[n, n / 3]` with `1 ≤ k`, `3 * k ≤ n`,
and `A.SpaceLE n b` satisfies `(k / 60) * log_2 n ≤ b`. -/
theorem kParallel_stream_spaceLE_lower_bound {k n b : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    {S : Type w} {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountParallel k n ((n : ℝ) / 3) A) (hS : A.SpaceLE n b) :
    ((k : ℝ) / 60) * Real.logb 2 (n : ℝ) ≤ (b : ℝ) := by
  obtain ⟨hP, hw⟩ := hA.toROBPOfSpaceLE hS
  have hlb := kParallel_width_lower_bound hk hn hP
  have hw_real : ((streamingToROBPOfSpaceLE A hS).width : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((k : ℝ) / 60) := Real.rpow_pos_of_pos hn_pos _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos (hlb.trans hw_real)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

end MainLowerBounds

end Papers.arxiv_2406_12149
