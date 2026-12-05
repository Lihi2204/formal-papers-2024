module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16467.FiniteHilbert
public import Papers.arxiv_2406_16467.VershyninStep

import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# `(1 + εₙ)`-Bounded Non-Schauder Markushevich Bases in Separable Banach Spaces

This module formalizes under standard Lean axioms the general separable Banach-space transfer
theorem (combining finite-dimensional Hilbert basis-constant lower bounds, simultaneous
Quotient-Dvoretzky embeddings, and Vershynin's inductive block perturbation method) together with
concrete unconditional witnesses in `ℓ²(ℕ, 𝕜)` and `ℓ¹(ℕ, 𝕜)`, from Anton Tselishchev, *Almost
Auerbach, Markushevich and Schauder bases in Hilbert and Banach spaces* (`arXiv:2406.16467`).

## Main declarations (in `Papers.arxiv_2406_16467`)

- `exists_bad_block_prefix_extension`
- `exists_not_isPermutedSchauderBasis_of_not_summable_sq`
- `exists_almostAuerbach_not_isPermutedSchauderBasis_of_not_summable_sq`
- `harmonicPerturbation`, `harmonicPerturbation_def`, `harmonicPerturbation_pos`,
  `harmonicPerturbation_nonneg`, `tendsto_harmonicPerturbation_zero`,
  `not_summable_harmonicPerturbation`
- `exists_harmonic_almostAuerbach_not_isStrongMarkushevichBasis_lp_two`,
  `exists_harmonic_almostAuerbach_isStrong_not_isPermutedSchauderBasis_lp_two`
- `invSqrtPerturbation`, `invSqrtPerturbation_def`, `invSqrtPerturbation_pos`,
  `invSqrtPerturbation_nonneg`, `tendsto_invSqrtPerturbation_zero`,
  `not_summable_sq_invSqrtPerturbation`
- `not_finiteDimensional_lp_one`, `separableSpace_lp_one`,
  `exists_invSqrt_almostAuerbach_not_isPermutedSchauderBasis_lp_one`

## Source correspondence

- Section 1.2 (`main.tex` lines 103–107): existence in every infinite-dimensional separable Banach
  space `X` and for every nonnegative sequence `(ε_n)` with `∑ ε_n^2 = ∞` of a `(1 + ε_n)`-bounded
  Markushevich basis (almost Auerbach when `ε_n → 0`) that is not a Schauder basis after any
  permutation of its elements.
- Intended-domain witnesses (`ℓ²(ℕ, 𝕜)` with `ε_n = 1 / (n + 1)` and the non-Hilbert Banach space
  `ℓ¹(ℕ, 𝕜)` with `ε_n = 1 / √(n + 1)`): unconditional instantiations over `ℝ` and `ℂ`
  (`[RCLike 𝕜]`) verifying joint satisfiability of all hypotheses on genuine infinite-dimensional
  sequence spaces.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_16467

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Embedded bad-block prefix extension via Quotient-Dvoretzky -/

section BadBlockExtension

private lemma posSupport_nth_specs {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hdiv : ¬ Summable ε)
    (K : ℕ) :
    let p : ℕ → Prop := fun j ↦ 0 < ε (K + j)
    let g : ℕ → ℕ := Nat.nth p
    let η : ℕ → ℝ := fun i ↦ min (ε (K + g i)) 1 / 4
    {j : ℕ | p j}.Infinite ∧ StrictMono g ∧ (∀ i, 0 < ε (K + g i)) ∧
      (∀ i, 0 < η i) ∧ ¬ Summable η := by
  intro p g η
  have hdiv_shift : ¬ Summable (fun j ↦ ε (K + j)) := by
    have hcomm : (fun j ↦ ε (K + j)) = fun j ↦ ε (j + K) :=
      funext fun j ↦ congrArg ε (Nat.add_comm K j)
    rw [hcomm]
    exact not_summable_nat_add hdiv K
  have hp_inf : {j : ℕ | p j}.Infinite :=
    infinite_posSupport_of_not_summable (fun j ↦ hε (K + j)) hdiv_shift
  have hg_mono : StrictMono g := Nat.nth_strictMono hp_inf
  have hg_pos : ∀ i, 0 < ε (K + g i) := fun i ↦ Nat.nth_mem_of_infinite hp_inf i
  have hη_pos : ∀ i, 0 < η i := fun i ↦
    div_pos (lt_min (hg_pos i) zero_lt_one) (by positivity)
  refine ⟨hp_inf, hg_mono, hg_pos, hη_pos, fun hs_η ↦ ?_⟩
  have hs_min : Summable (fun i ↦ min (ε (K + g i)) 1) := by
    convert hs_η.mul_left 4 using 1
    ext i
    dsimp [η]
    ring
  obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp hs_min.tendsto_atTop_zero 1 zero_lt_one
  have heq_tail : (fun i ↦ ε (K + g (i + I₀))) = fun i ↦ min (ε (K + g (i + I₀))) 1 := by
    ext i
    have hd := hI₀ (i + I₀) (Nat.le_add_left I₀ i)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (le_min (hε (K + g (i + I₀))) zero_le_one)] at hd
    have hlt : ε (K + g (i + I₀)) < 1 := by
      by_contra hge
      rw [min_eq_right (not_lt.mp hge)] at hd
      exact lt_irrefl 1 hd
    exact (min_eq_left hlt.le).symm
  have hs_sub : Summable (fun i ↦ ε (K + g i)) := by
    refine (summable_nat_add_iff I₀).mp ?_
    rw [heq_tail]
    exact (summable_nat_add_iff I₀).mpr hs_min
  have hrange : Set.range g = {j : ℕ | p j} := Nat.range_nth_of_infinite hp_inf
  have hs_full : Summable (fun j ↦ ε (K + j)) := by
    refine (hg_mono.injective.summable_iff ?_).mp hs_sub
    intro j hj_not
    rw [hrange] at hj_not
    exact le_antisymm (not_lt.mp hj_not) (hε (K + j))
  exact hdiv_shift hs_full

private lemma norm_mul_bad_block_le {x_norm f_norm u_norm uStar_norm m δ : ℝ}
    (hf0 : 0 ≤ f_norm) (hu0 : 0 ≤ u_norm)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hδ0 : 0 < δ) (hδm : δ ≤ m / 16)
    (hx : x_norm ≤ (1 + δ) * u_norm) (hf : f_norm ≤ (1 - δ)⁻¹ * uStar_norm)
    (hu : u_norm * uStar_norm ≤ 1 + m / 4) :
    x_norm * f_norm ≤ 1 + m := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hprod1 : x_norm * f_norm ≤ ((1 + δ) * u_norm) * ((1 - δ)⁻¹ * uStar_norm) :=
    mul_le_mul hx hf hf0 (by positivity)
  have hprod2 : ((1 + δ) * u_norm) * ((1 - δ)⁻¹ * uStar_norm) ≤
      ((1 + δ) * (1 - δ)⁻¹) * (1 + m / 4) := by
    calc ((1 + δ) * u_norm) * ((1 - δ)⁻¹ * uStar_norm)
        = ((1 + δ) * (1 - δ)⁻¹) * (u_norm * uStar_norm) := by ring
      _ ≤ ((1 + δ) * (1 - δ)⁻¹) * (1 + m / 4) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
  have hprod3 : ((1 + δ) * (1 - δ)⁻¹) * (1 + m / 4) ≤ 1 + m := by
    rw [show ((1 + δ) * (1 - δ)⁻¹) * (1 + m / 4) = ((1 + δ) * (1 + m / 4)) / (1 - δ) by ring,
      div_le_iff₀ h1δ_pos]
    nlinarith
  exact (hprod1.trans hprod2).trans hprod3

private lemma exists_auerbach_multi_ortho_local {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X)
    {B : ℕ} (x_base : Fin B → X) (f_base : Fin B → StrongDual 𝕜 X) :
    ∀ M₀ : ℕ, ∃ (x_z : Fin M₀ → X) (f_z : Fin M₀ → StrongDual 𝕜 X),
      NormedSpace.IsBiorthogonal x_z f_z ∧
      (∀ r : Fin M₀, ‖x_z r‖ = 1 ∧ ‖f_z r‖ = 1) ∧
      (∀ (b : Fin B) (r : Fin M₀), f_base b (x_z r) = 0 ∧ f_z r (x_base b) = 0)
  | 0 => by
      refine ⟨Fin.elim0, Fin.elim0, ?_, fun r ↦ Fin.elim0 r, fun _ r ↦ Fin.elim0 r⟩
      rw [NormedSpace.isBiorthogonal_iff]
      exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | M₀ + 1 => by
      obtain ⟨x_z, f_z, hbio_z, hnorm_z, hortho_z⟩ :=
        exists_auerbach_multi_ortho_local hX x_base f_base M₀
      let x_tot : Fin (B + M₀) → X := Fin.append x_base x_z
      let f_tot : Fin (B + M₀) → StrongDual 𝕜 X := Fin.append f_base f_z
      let E_tot : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x_tot)
      have : FiniteDimensional 𝕜 E_tot :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x_tot)
      obtain ⟨u, uStar, hu_ker, huStar_E, huStar_u, hu_norm, huStar_norm⟩ :=
        exists_isAuerbach_pair_ortho_subspace hX E_tot f_tot
      refine ⟨Fin.snoc x_z u, Fin.snoc f_z uStar, ?_, ?_, ?_⟩
      · rw [NormedSpace.isBiorthogonal_iff]
        refine ⟨?_, ?_⟩
        · intro r
          induction r using Fin.lastCases with
          | last => simp [huStar_u]
          | cast s => simp [hbio_z.apply_same s]
        · intro r₁ r₂ hne
          induction r₁ using Fin.lastCases with
          | last =>
            induction r₂ using Fin.lastCases with
            | last => exact (hne rfl).elim
            | cast s₂ =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              have hmem : x_z s₂ ∈ E_tot := by
                have heq : x_tot (Fin.natAdd B s₂) = x_z s₂ := Fin.append_right x_base x_z s₂
                rw [← heq]
                exact Submodule.subset_span (Set.mem_range_self _)
              exact huStar_E _ hmem
          | cast s₁ =>
            induction r₂ using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              simpa [f_tot] using hu_ker (Fin.natAdd B s₁)
            | cast s₂ =>
              simp only [Fin.snoc_castSucc]
              exact hbio_z.apply_ne fun hs ↦ hne (congrArg Fin.castSucc hs)
      · intro r
        induction r using Fin.lastCases with
        | last => simp [hu_norm, huStar_norm]
        | cast s => simpa using hnorm_z s
      · intro b r
        induction r using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          refine ⟨by simpa [f_tot] using hu_ker (Fin.castAdd M₀ b), ?_⟩
          have hmem : x_base b ∈ E_tot := by
            have heq : x_tot (Fin.castAdd M₀ b) = x_base b := Fin.append_left x_base x_z b
            rw [← heq]
            exact Submodule.subset_span (Set.mem_range_self _)
          exact huStar_E _ hmem
        | cast s => simpa using hortho_z b s

private lemma assemble_bad_block_prefix {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬ FiniteDimensional 𝕜 X)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {K L N : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X) (hpref : IsValidPrefix ε x f)
    (ψ_blk : Fin N ↪ Fin L) (x_pos : Fin N → X) (f_pos : Fin N → StrongDual 𝕜 X)
    (hbio_pos : NormedSpace.IsBiorthogonal x_pos f_pos)
    (hortho_pos : ∀ (n : Fin K) (i : Fin N), f n (x_pos i) = 0 ∧ f_pos i (x n) = 0)
    (hbound_pos : ∀ i : Fin N, ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + ε (K + (ψ_blk i).1)) :
    ∃ (x' : Fin (K + L) → X) (f' : Fin (K + L) → StrongDual 𝕜 X),
      ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
      ∀ i : Fin N, x' (Fin.natAdd K (ψ_blk i)) = x_pos i := by
  classical
  let J_pos : Finset (Fin L) := Finset.univ.image ψ_blk
  let J_zero : Finset (Fin L) := Finset.univ \ J_pos
  let M₀ : ℕ := J_zero.card
  have hcard_pos : Fintype.card (Fin N) = Fintype.card J_pos := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ ψ_blk.injective,
      Finset.card_univ, Fintype.card_fin]
  have hcard_zero : Fintype.card (Fin M₀) = Fintype.card J_zero := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let e_pos : Fin N ≃ J_pos :=
    Equiv.ofBijective (fun i ↦ ⟨ψ_blk i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i₁ i₂ h ↦ ψ_blk.injective (congrArg Subtype.val h), hcard_pos⟩)
  let e_zero : Fin M₀ ≃ J_zero := Fintype.equivOfCardEq hcard_zero
  let x_base : Fin (K + N) → X := Fin.append x x_pos
  let f_base : Fin (K + N) → StrongDual 𝕜 X := Fin.append f f_pos
  obtain ⟨x_z, f_z, hbio_z, hnorm_z, hortho_z⟩ :=
    exists_auerbach_multi_ortho_local hX x_base f_base M₀
  have hmem_zero {j : Fin L} (hj : j ∉ J_pos) : j ∈ J_zero :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  let x_blk : Fin L → X := fun j ↦
    if hj : j ∈ J_pos then x_pos (e_pos.symm ⟨j, hj⟩) else x_z (e_zero.symm ⟨j, hmem_zero hj⟩)
  let f_blk : Fin L → StrongDual 𝕜 X := fun j ↦
    if hj : j ∈ J_pos then f_pos (e_pos.symm ⟨j, hj⟩) else f_z (e_zero.symm ⟨j, hmem_zero hj⟩)
  have hbio_blk : NormedSpace.IsBiorthogonal x_blk f_blk := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · dsimp only [x_blk, f_blk]
      split_ifs with hj
      · exact hbio_pos.apply_same _
      · exact hbio_z.apply_same _
    · dsimp only [x_blk, f_blk]
      by_cases hj₁ : j₁ ∈ J_pos <;> by_cases hj₂ : j₂ ∈ J_pos
      · simp only [dite_eq_left hj₁, dite_eq_left hj₂]
        exact hbio_pos.apply_ne fun heq ↦ hne (congrArg Subtype.val (e_pos.symm.injective heq))
      · simp only [dite_eq_left hj₁, dite_eq_right hj₂]
        have hor := hortho_z (Fin.natAdd K (e_pos.symm ⟨j₁, hj₁⟩))
          (e_zero.symm ⟨j₂, hmem_zero hj₂⟩)
        simpa [f_base] using hor.1
      · simp only [dite_eq_right hj₁, dite_eq_left hj₂]
        have hor := hortho_z (Fin.natAdd K (e_pos.symm ⟨j₂, hj₂⟩))
          (e_zero.symm ⟨j₁, hmem_zero hj₁⟩)
        simpa [x_base] using hor.2
      · simp only [dite_eq_right hj₁, dite_eq_right hj₂]
        exact hbio_z.apply_ne fun heq ↦ hne (congrArg Subtype.val (e_zero.symm.injective heq))
  have hortho_blk (n : Fin K) (j : Fin L) : f n (x_blk j) = 0 ∧ f_blk j (x n) = 0 := by
    dsimp only [x_blk, f_blk]
    split_ifs with hj
    · exact hortho_pos n _
    · simpa [x_base, f_base] using hortho_z (Fin.castAdd N n) (e_zero.symm ⟨j, hmem_zero hj⟩)
  have hbound_blk (j : Fin L) : ‖x_blk j‖ * ‖f_blk j‖ ≤ 1 + ε (K + j.1) := by
    dsimp only [x_blk, f_blk]
    split_ifs with hj
    · let i := e_pos.symm ⟨j, hj⟩
      have hij : ψ_blk i = j := congrArg Subtype.val (e_pos.apply_symm_apply ⟨j, hj⟩)
      simpa [i, hij] using hbound_pos i
    · obtain ⟨hnx, hnf⟩ := hnorm_z (e_zero.symm ⟨j, hmem_zero hj⟩)
      rw [hnx, hnf, mul_one]
      linarith [hε (K + j.1)]
  let x' : Fin (K + L) → X := Fin.append x x_blk
  let f' : Fin (K + L) → StrongDual 𝕜 X := Fin.append f f_blk
  refine ⟨x', f', ?_, ?_, fun i ↦ ?_⟩
  · rw [extendsPrefix_iff]
    refine ⟨Nat.le_add_right K L, fun n ↦ ?_⟩
    have hcast : (⟨n.1, n.2.trans_le (Nat.le_add_right K L)⟩ : Fin (K + L)) =
        Fin.castAdd L n := rfl
    rw [hcast]
    exact ⟨Fin.append_left x x_blk n, Fin.append_left f f_blk n⟩
  · rw [isValidPrefix_iff, NormedSpace.isBiorthogonal_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      induction k using Fin.addCases with
      | left n => simp [x', f', hpref.isBiorthogonal.apply_same n]
      | right j => simp [x', f', hbio_blk.apply_same j]
    · intro k₁ k₂ hne
      induction k₁ using Fin.addCases with
      | left n₁ =>
        induction k₂ using Fin.addCases with
        | left n₂ =>
          simp only [x', f', Fin.append_left]
          exact hpref.isBiorthogonal.apply_ne fun hn ↦ hne (congrArg (Fin.castAdd L) hn)
        | right j₂ => simp [x', f', (hortho_blk n₁ j₂).1]
      | right j₁ =>
        induction k₂ using Fin.addCases with
        | left n₂ => simp [x', f', (hortho_blk n₂ j₁).2]
        | right j₂ =>
          simp only [x', f', Fin.append_right]
          exact hbio_blk.apply_ne fun hj ↦ hne (congrArg (Fin.natAdd K) hj)
    · intro k
      induction k using Fin.addCases with
      | left n => simpa [x', f'] using hpref.norm_mul_le n
      | right j => simpa [x', f'] using hbound_blk j
  · have hj : ψ_blk i ∈ J_pos := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hsym : e_pos.symm ⟨ψ_blk i, hj⟩ = i := e_pos.symm_apply_apply i
    simp only [x', Fin.append_right]
    dsimp only [x_blk]
    rw [dite_eq_left hj, hsym]

/-- **Embedded bad-block prefix extension.** In an infinite-dimensional normed space `X` over `𝕜`
(`ℝ` or `ℂ`), for any nonnegative divergent sequence `ε : ℕ → ℝ` (`∑ ε n = ∞`), any valid
`(1 + ε)`-prefix `(x, f)` on `Fin K`, and any threshold `C > 0`, there exist a strictly longer valid
`(1 + ε)`-prefix `(x', f')` on `Fin K'` extending `(x, f)`, a dimension `N ≥ 1`, an index embedding
`φ : Fin N ↪ Fin K'`, a biorthogonal system `(u, uStar)` on `EuclideanSpace 𝕜 (Fin N)` whose finite
basis constant in every permutation is at least `3 * C`, and a simultaneous Quotient-Dvoretzky
embedding `T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X` satisfying `(3 / 4) * ‖a‖ ≤ ‖T a‖ ≤ (5 / 4) * ‖a‖`
and `x' (φ i) = T (u i)` for all `i : Fin N`. -/
theorem exists_bad_block_prefix_extension
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : ¬ FiniteDimensional 𝕜 X) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (hdiv : ¬ Summable ε) {K : ℕ} (x : Fin K → X) (f : Fin K → StrongDual 𝕜 X)
    (hpref : IsValidPrefix ε x f) {C : ℝ} (hC : 0 < C) :
    ∃ (K' N : ℕ) (x' : Fin K' → X) (f' : Fin K' → StrongDual 𝕜 X)
      (φ : Fin N ↪ Fin K') (u : Fin N → EuclideanSpace 𝕜 (Fin N))
      (uStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N)))
      (T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X),
      K < K' ∧ 1 ≤ N ∧
      ExtendsPrefix x f x' f' ∧ IsValidPrefix ε x' f' ∧
      NormedSpace.IsBiorthogonal u uStar ∧
      (∀ π : Equiv.Perm (Fin N), 3 * C ≤ finiteBasisConstant (u ∘ π) (uStar ∘ π)) ∧
      (∀ a : EuclideanSpace 𝕜 (Fin N),
        (3 / 4 : ℝ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (5 / 4 : ℝ) * ‖a‖) ∧
      ∀ i : Fin N, x' (φ i) = T (u i) := by
  let p : ℕ → Prop := fun j ↦ 0 < ε (K + j)
  let g : ℕ → ℕ := Nat.nth p
  let η : ℕ → ℝ := fun i ↦ min (ε (K + g i)) 1 / 4
  obtain ⟨-, hg_mono, hg_pos, hη_pos, hη_div⟩ := posSupport_nth_specs hε hdiv K
  obtain ⟨N, u, uStar, hN, hbio_u, hbound_u, hconst_u⟩ :=
    exists_euclideanSpace_biorthogonal_permuted_finiteBasisConstant_ge 𝕜
      (fun i ↦ (hη_pos i).le) hη_div (show 0 < 3 * C by positivity)
  let L : ℕ := g (N - 1) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hg_lt (i : Fin N) : g i.1 < L :=
    Nat.lt_succ_of_le (hg_mono.monotone (Nat.le_sub_one_of_lt i.2))
  let ψ_blk : Fin N ↪ Fin L :=
    ⟨fun i ↦ ⟨g i.1, hg_lt i⟩,
      fun i₁ i₂ hEq ↦ Fin.ext (hg_mono.injective (Fin.ext_iff.mp hEq))⟩
  let m_fn : Fin N → ℝ := fun i ↦ min (ε (K + g i.1)) 1
  have hm_pos (i : Fin N) : 0 < m_fn i := lt_min (hg_pos i.1) zero_lt_one
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let ε_min : ℝ := Finset.univ.inf' huniv_ne m_fn
  have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hm_pos i
  have hε_min_le (i : Fin N) : ε_min ≤ m_fn i := Finset.inf'_le m_fn (Finset.mem_univ i)
  let δ : ℝ := ε_min / 16
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_sixteenth : δ ≤ 1 / 16 := by
    have h0 : ε_min ≤ 1 := (hε_min_le ⟨0, hN⟩).trans (min_le_right _ _)
    dsimp [δ]; linarith
  let E : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
  have : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  obtain ⟨T, hfT, hT_norm, hT_quot⟩ :=
    exists_quotient_dvoretzky_embedding hX E f N hδ_pos (by linarith)
  choose f_pos hf_pos using fun i : Fin N ↦
    exists_dual_extension_vanishing_on_subspace E T (by linarith) hT_quot (uStar i)
  let x_pos : Fin N → X := fun i ↦ T (u i)
  have hbio_pos : NormedSpace.IsBiorthogonal x_pos f_pos := by
    rw [NormedSpace.isBiorthogonal_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [(hf_pos i).2.1 (u i), hbio_u.apply_same i]
    · rw [(hf_pos i).2.1 (u j), hbio_u.apply_ne hij]
  have hortho_pos (n : Fin K) (i : Fin N) : f n (x_pos i) = 0 ∧ f_pos i (x n) = 0 :=
    ⟨hfT n (u i), (hf_pos i).1 (x n) (Submodule.subset_span (Set.mem_range_self n))⟩
  have hbound_pos (i : Fin N) : ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + ε (K + (ψ_blk i).1) := by
    have hle_m : ‖x_pos i‖ * ‖f_pos i‖ ≤ 1 + m_fn i :=
      norm_mul_bad_block_le (norm_nonneg _) (norm_nonneg _)
        (hm_pos i) (min_le_right _ _) hδ_pos (by dsimp [δ]; linarith [hε_min_le i])
        (hT_norm (u i)).2 (hf_pos i).2.2 (hbound_u i)
    have hm_le : 1 + m_fn i ≤ 1 + ε (K + (ψ_blk i).1) := by
      change 1 + min (ε (K + g i.1)) 1 ≤ 1 + ε (K + g i.1)
      linarith [min_le_left (ε (K + g i.1)) 1]
    exact hle_m.trans hm_le
  obtain ⟨x', f', hext, hvalid, hx'_apply⟩ :=
    assemble_bad_block_prefix hX hε x f hpref ψ_blk x_pos f_pos hbio_pos hortho_pos hbound_pos
  let φ : Fin N ↪ Fin (K + L) :=
    ⟨fun i ↦ Fin.natAdd K (ψ_blk i),
      fun i₁ i₂ hEq ↦ ψ_blk.injective (Fin.natAdd_injective L K hEq)⟩
  refine ⟨K + L, N, x', f', φ, u, uStar, T, Nat.lt_add_of_pos_right hL_pos, hN, hext, hvalid,
    hbio_u, hconst_u, fun a ↦ ⟨?_, ?_⟩, hx'_apply⟩
  · calc (3 / 4 : ℝ) * ‖a‖ ≤ (1 - δ) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
      _ ≤ ‖T a‖ := (hT_norm a).1
  · calc ‖T a‖ ≤ (1 + δ) * ‖a‖ := (hT_norm a).2
      _ ≤ (5 / 4 : ℝ) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)

end BadBlockExtension

/-! ### Permuted Schauder basis obstruction in separable Banach spaces -/

section BanachTransfer

private lemma eq_sum_biorthogonal_euclidean {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin N)}
    {uStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))}
    (hbio : NormedSpace.IsBiorthogonal u uStar) (a : EuclideanSpace 𝕜 (Fin N)) :
    a = ∑ i : Fin N, uStar i a • u i := by
  obtain ⟨_, hspan⟩ := eq_of_isBiorthogonal_of_finrank_eq finrank_euclideanSpace_fin hbio hbio
  have ha : a ∈ Submodule.span 𝕜 (Set.range u) := by rw [hspan]; trivial
  symm
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hbio.apply_ne hkj, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), hbio.apply_same, one_smul]
  · intro v w _ _ hv hw
    simp_rw [map_add, add_smul, Finset.sum_add_distrib, hv, hw]
  · intro c v _ hv
    simp_rw [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hv]

private lemma exists_perm_strictMono_nat {N : ℕ} {ψ : Fin N → ℕ}
    (hψ : Function.Injective ψ) : ∃ π : Equiv.Perm (Fin N), StrictMono (ψ ∘ π) := by
  classical
  let s : Finset ℕ := Finset.univ.image ψ
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_univ, Fintype.card_fin]
  let emb : Fin N ↪o ℕ := s.orderEmbOfFin hcard
  have hmem : ∀ j : Fin N, emb j ∈ Set.range ψ := fun j ↦ by
    have hj : emb j ∈ (s : Set ℕ) := s.orderEmbOfFin_mem hcard j
    simpa [s] using hj
  let fn : Fin N → Fin N := fun j ↦ (hmem j).choose
  have hfn_eq : ∀ j : Fin N, ψ (fn j) = emb j := fun j ↦ (hmem j).choose_spec
  have hfn_inj : Function.Injective fn := fun i j hij ↦
    emb.injective (by rw [← hfn_eq i, ← hfn_eq j, hij])
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
  exact ⟨π, (funext hfn_eq : (ψ ∘ π) = ⇑emb) ▸ emb.strictMono⟩

private lemma finiteBasisConstant_le_of_schauderBasis_block
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {x : ℕ → X} {f : ℕ → StrongDual 𝕜 X} (hM : NormedSpace.IsMarkushevichBasis x f)
    (σ : Equiv.Perm ℕ) (b : SchauderBasis 𝕜 X) (hb : ⇑b = x ∘ σ)
    {N : ℕ} (φ_nat : Fin N ↪ ℕ) (u : Fin N → EuclideanSpace 𝕜 (Fin N))
    (uStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N)))
    (T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X)
    (hbio_u : NormedSpace.IsBiorthogonal u uStar)
    (hT_bounds : ∀ a : EuclideanSpace 𝕜 (Fin N),
      (3 / 4 : ℝ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (5 / 4 : ℝ) * ‖a‖)
    (hx_block : ∀ i : Fin N, x (φ_nat i) = T (u i)) :
    ∃ π : Equiv.Perm (Fin N),
      finiteBasisConstant (u ∘ π) (uStar ∘ π) ≤ (5 / 3 : ℝ) * (b.nnNormProjBound : ℝ) := by
  have hM_perm : NormedSpace.IsMarkushevichBasis (x ∘ σ) (f ∘ σ) :=
    isMarkushevichBasis_comp_equiv hM σ
  have hcoord : b.coord = f ∘ σ :=
    eq_of_isFundamental_of_isBiorthogonal hM_perm.isFundamental
      (hb ▸ b.isBiorthogonal) hM_perm.isBiorthogonal
  have hT_expand (a : EuclideanSpace 𝕜 (Fin N)) :
      T a = ∑ i : Fin N, uStar i a • x (φ_nat i) := by
    conv_lhs => rw [eq_sum_biorthogonal_euclidean hbio_u a]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hx_block i]
  have hf_Ta_mem (j : Fin N) (a : EuclideanSpace 𝕜 (Fin N)) :
      f (φ_nat j) (T a) = uStar j a := by
    rw [hT_expand a, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j
      (fun i _ hij ↦ by
        rw [hM.isBiorthogonal.apply_ne (fun hEq ↦ hij (φ_nat.injective hEq).symm), mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
      hM.isBiorthogonal.apply_same, mul_one]
  have hf_Ta_notMem {n : ℕ} (hn : n ∉ Set.range φ_nat) (a : EuclideanSpace 𝕜 (Fin N)) :
      f n (T a) = 0 := by
    rw [hT_expand a, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hM.isBiorthogonal.apply_ne (fun hEq ↦ hn ⟨i, hEq.symm⟩), smul_zero]
  let ψ : Fin N → ℕ := fun i ↦ σ.symm (φ_nat i)
  have hψ_inj : Function.Injective ψ := σ.symm.injective.comp φ_nat.injective
  obtain ⟨π, hmono⟩ := exists_perm_strictMono_nat hψ_inj
  refine ⟨π, (finiteBasisConstant_le_iff (by positivity)).mpr fun r hr1 hrN a ↦ ?_⟩
  let idx : Fin N := ⟨r - 1, by omega⟩
  let Mr : ℕ := ψ (π idx) + 1
  have hproj_eq :
      b.proj Mr (T a) = T (finitePartialSumProj (u ∘ π) (uStar ∘ π) r a) := by
    rw [b.proj_apply, finitePartialSumProj_apply, map_sum, Finset.sum_filter]
    let term : ℕ → X := fun k ↦ if k < Mr then b.coord k (T a) • b k else 0
    rw [show ∑ k ∈ Finset.range Mr, b.coord k (T a) • b k = ∑ k ∈ Finset.range Mr, term k from
      Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_range.mp hk)).symm]
    let img : Finset ℕ := Finset.univ.image (ψ ∘ π)
    have hzero_out (k : ℕ) (hk : k ∉ img) : term k = 0 := by
      dsimp [term]
      split_ifs with hlt
      · rw [hcoord, hb]
        dsimp [Function.comp_apply]
        have hnot : σ k ∉ Set.range φ_nat := by
          rintro ⟨i, hi⟩
          apply hk
          refine Finset.mem_image.mpr ⟨π.symm i, Finset.mem_univ _, ?_⟩
          rw [Function.comp_apply, π.apply_symm_apply]
          dsimp [ψ]
          rw [hi, σ.symm_apply_apply]
        rw [hf_Ta_notMem hnot a, zero_smul]
      · rfl
    have hsum_union : ∑ k ∈ Finset.range Mr, term k = ∑ k ∈ Finset.range Mr ∪ img, term k :=
      Finset.sum_subset Finset.subset_union_left fun k _ hk ↦
        ite_eq_right (mt Finset.mem_range.mpr hk)
    have hsum_img : ∑ k ∈ img, term k = ∑ k ∈ Finset.range Mr ∪ img, term k :=
      Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ hzero_out k hk
    rw [hsum_union, ← hsum_img,
      Finset.sum_image (fun i₁ _ i₂ _ h ↦ (hψ_inj.comp π.injective) h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt_iff : ψ (π j) < Mr ↔ j.1 < r := by
      have hle_iff : ψ (π j) < Mr ↔ (ψ ∘ π) j ≤ (ψ ∘ π) idx := by
        simp only [Mr, Function.comp_apply]; omega
      rw [hle_iff, hmono.le_iff_le, Fin.le_def]; dsimp [idx]; omega
    dsimp [term]
    by_cases hjr : j.1 < r
    · rw [ite_eq_left (hlt_iff.mpr hjr), ite_eq_left hjr, hcoord, hb]
      dsimp [Function.comp_apply]
      rw [show σ (ψ (π j)) = φ_nat (π j) from σ.apply_symm_apply _, hf_Ta_mem, hx_block, map_smul]
    · rw [ite_eq_right (mt hlt_iff.mp hjr), ite_eq_right hjr]
  let w : EuclideanSpace 𝕜 (Fin N) := finitePartialSumProj (u ∘ π) (uStar ∘ π) r a
  have hlow : (3 / 4 : ℝ) * ‖w‖ ≤ ‖b.proj Mr (T a)‖ := by
    rw [hproj_eq]
    exact (hT_bounds w).1
  have hhigh : ‖b.proj Mr (T a)‖ ≤ (b.nnNormProjBound : ℝ) * ((5 / 4 : ℝ) * ‖a‖) := by
    calc ‖b.proj Mr (T a)‖
        ≤ ‖b.proj Mr‖ * ‖T a‖ := (b.proj Mr).le_opNorm (T a)
      _ ≤ (b.nnNormProjBound : ℝ) * ‖T a‖ :=
          mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound Mr) (norm_nonneg _)
      _ ≤ (b.nnNormProjBound : ℝ) * ((5 / 4 : ℝ) * ‖a‖) :=
          mul_le_mul_of_nonneg_left (hT_bounds a).2 (NNReal.coe_nonneg _)
  change ‖w‖ ≤ ((5 / 3 : ℝ) * (b.nnNormProjBound : ℝ)) * ‖a‖
  linarith

private structure NonSchauderStage (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (ε : ℕ → ℝ) where
  K : ℕ
  x : Fin K → X
  f : Fin K → StrongDual 𝕜 X
  valid : IsValidPrefix ε x f

private structure BadBlockCertificate (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (K' : ℕ) (x' : Fin K' → X) (C : ℝ) where
  N : ℕ
  φ : Fin N ↪ Fin K'
  u : Fin N → EuclideanSpace 𝕜 (Fin N)
  uStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))
  T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X
  isBiorthogonal : NormedSpace.IsBiorthogonal u uStar
  permuted_const_ge : ∀ π : Equiv.Perm (Fin N),
    3 * C ≤ finiteBasisConstant (u ∘ π) (uStar ∘ π)
  norm_bounds : ∀ a : EuclideanSpace 𝕜 (Fin N),
    (3 / 4 : ℝ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (5 / 4 : ℝ) * ‖a‖
  apply_eq : ∀ i : Fin N, x' (φ i) = T (u i)

/-- In every infinite-dimensional separable Banach space `X` over `𝕜` (`ℝ` or `ℂ`) and for every
nonnegative sequence `ε : ℕ → ℝ` satisfying `∑ (ε n)^2 = ∞`, there exists a `(1 + ε)`-bounded
Markushevich basis `(x, f)` of `X` whose primal sequence `x` is not a Schauder basis after any
permutation of its elements. -/
theorem exists_not_isPermutedSchauderBasis_of_not_summable_sq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) :
    ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      IsOneAddBoundedMarkushevichBasis ε x f ∧ ¬ IsPermutedSchauderBasis 𝕜 x := by
  obtain ⟨u_dense, ψ_total, hu_dense, hψ_total⟩ :=
    exists_denseRange_and_isTotalDual (𝕜 := 𝕜) (X := X)
  have hdiv : ¬ Summable ε := not_summable_of_not_summable_sq hε hsq
  have hstep (m : ℕ) (S : NonSchauderStage 𝕜 X ε) :
      ∃ (S' : NonSchauderStage 𝕜 X ε)
        (_ : BadBlockCertificate 𝕜 X S'.K S'.x (m + 1 : ℝ)),
        S.K < S'.K ∧ ExtendsPrefix S.x S.f S'.x S'.f ∧
        u_dense m ∈ Submodule.span 𝕜 (Set.range S'.x) ∧
        ψ_total m ∈ Submodule.span 𝕜 (Set.range S'.f) := by
    obtain ⟨K₁, x₁, f₁, hlt₁, hext₁, hval₁, hu_mem⟩ :=
      exists_primal_vershynin_block_extension hX hε hsq S.x S.f S.valid (u_dense m)
    obtain ⟨K₂, x₂, f₂, hlt₂, hext₂, hval₂, hψ_mem⟩ :=
      exists_dual_vershynin_block_extension hX hε hsq x₁ f₁ hval₁ (ψ_total m)
    obtain ⟨K₃, N, x₃, f₃, φ, u, uStar, T, hlt₃, -, hext₃, hval₃, hbio_u, hconst_u,
      hT_bounds, hx₃_apply⟩ :=
      exists_bad_block_prefix_extension hX hε hdiv x₂ f₂ hval₂
        (show (0 : ℝ) < (m + 1 : ℝ) by positivity)
    exact ⟨⟨K₃, x₃, f₃, hval₃⟩,
      ⟨N, φ, u, uStar, T, hbio_u, hconst_u, hT_bounds, hx₃_apply⟩,
      (hlt₁.trans hlt₂).trans hlt₃, (hext₁.trans hext₂).trans hext₃,
      hext₃.span_left_le (hext₂.span_left_le hu_mem),
      hext₃.span_right_le hψ_mem⟩
  choose nextStage nextCert hnext using hstep
  let stage : ℕ → NonSchauderStage 𝕜 X ε :=
    Nat.rec ⟨0, Fin.elim0, Fin.elim0, isValidPrefix_zero ε Fin.elim0 Fin.elim0⟩ nextStage
  have hK_mono : StrictMono (fun m ↦ (stage m).K) :=
    strictMono_nat_of_lt_succ fun m ↦ (hnext m (stage m)).1
  obtain ⟨x, f, hbio_bound, hagree⟩ :=
    exists_oneAddBoundedBiorthogonal_of_validPrefix_chain hK_mono
      (fun m ↦ (stage m).x) (fun m ↦ (stage m).f)
      (fun m ↦ (stage m).valid) (fun m ↦ (hnext m (stage m)).2.1)
  have hfund : NormedSpace.IsFundamental 𝕜 x := by
    rw [NormedSpace.isFundamental_iff]
    let S_span : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
    have hu_in_C (m : ℕ) : u_dense m ∈ S_span.topologicalClosure := by
      refine Submodule.le_topologicalClosure _ ?_
      have hsub : Set.range (stage (m + 1)).x ⊆ Set.range x := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n.1, (hagree (m + 1) n).1⟩
      exact Submodule.span_mono hsub (hnext m (stage m)).2.2.1
    have hcl : closure (Set.range u_dense) ⊆ (S_span.topologicalClosure : Set X) :=
      closure_minimal (by rintro _ ⟨m, rfl⟩; exact hu_in_C m) S_span.isClosed_topologicalClosure
    rw [hu_dense.closure_eq] at hcl
    exact eq_top_iff.mpr fun v _ ↦ hcl (Set.mem_univ v)
  have htot : NormedSpace.IsTotalDual f := by
    rw [NormedSpace.isTotalDual_iff]
    intro v hv0
    refine NormedSpace.isTotalDual_iff.mp hψ_total v fun m ↦ ?_
    have hsub : Set.range (stage (m + 1)).f ⊆ Set.range f := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n.1, (hagree (m + 1) n).2⟩
    have hψ_mem : ψ_total m ∈ Submodule.span 𝕜 (Set.range f) :=
      Submodule.span_mono hsub (hnext m (stage m)).2.2.2
    let V_ker : Submodule 𝕜 (StrongDual 𝕜 X) :=
      LinearMap.ker ((ContinuousLinearMap.apply 𝕜 𝕜 v) : StrongDual 𝕜 X →ₗ[𝕜] 𝕜)
    have hle : Submodule.span 𝕜 (Set.range f) ≤ V_ker := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hv0 n
    exact hle hψ_mem
  have hM : NormedSpace.IsMarkushevichBasis x f :=
    NormedSpace.isMarkushevichBasis_iff.mpr ⟨hbio_bound.isBiorthogonal, hfund, htot⟩
  refine ⟨x, f, isOneAddBoundedMarkushevichBasis_iff.mpr ⟨hM, hbio_bound.norm_mul_le⟩, ?_⟩
  rw [isPermutedSchauderBasis_iff]
  rintro ⟨σ, b, hb⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((5 / 3 : ℝ) * (b.nnNormProjBound : ℝ))
  let cert := nextCert m (stage m)
  let φ_nat : Fin cert.N ↪ ℕ :=
    ⟨fun i ↦ (cert.φ i).1, fun i₁ i₂ hEq ↦ cert.φ.injective (Fin.ext hEq)⟩
  have hx_block (i : Fin cert.N) : x (φ_nat i) = cert.T (cert.u i) := by
    change x (cert.φ i).1 = cert.T (cert.u i)
    rw [(hagree (m + 1) (cert.φ i)).1]
    exact cert.apply_eq i
  obtain ⟨π, hconst_le⟩ :=
    finiteBasisConstant_le_of_schauderBasis_block hM σ b hb φ_nat cert.u cert.uStar cert.T
      cert.isBiorthogonal cert.norm_bounds hx_block
  have hconst_ge := cert.permuted_const_ge π
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Almost Auerbach specialization in general infinite-dimensional separable Banach spaces: if
`ε : ℕ → ℝ` is nonnegative, tends to `0`, and satisfies `∑ (ε n)^2 = ∞`, then `X` admits an almost
Auerbach `(1 + ε)`-bounded Markushevich basis that is not a Schauder basis after any permutation of
its elements. -/
theorem exists_almostAuerbach_not_isPermutedSchauderBasis_of_not_summable_sq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional 𝕜 X)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hsq : ¬ Summable (fun n : ℕ ↦ (ε n) ^ 2)) :
    ∃ (x : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x := by
  obtain ⟨x, f, hM, hnot_perm⟩ :=
    exists_not_isPermutedSchauderBasis_of_not_summable_sq hX hε hsq
  exact ⟨x, f, hM, isAlmostAuerbachMarkushevichBasis_iff.mpr ⟨ε, hε, hε_tendsto, hM⟩, hnot_perm⟩

end BanachTransfer

/-! ### Unconditional intended-domain witnesses in `ℓ²(ℕ, 𝕜)` and `ℓ¹(ℕ, 𝕜)` -/

section ConcreteWitnesses

/-- The harmonic perturbation sequence `ε n = 1 / (n + 1)` on `ℕ`, which is strictly positive,
tends to `0`, and has divergent series `∑ ε n = ∞`. -/
def harmonicPerturbation (n : ℕ) : ℝ :=
  1 / (n + 1 : ℝ)

/-- Definitional unfolding of `harmonicPerturbation`. -/
theorem harmonicPerturbation_def (n : ℕ) :
    harmonicPerturbation n = 1 / (n + 1 : ℝ) := by
  rfl

/-- Every term of `harmonicPerturbation` is strictly positive. -/
theorem harmonicPerturbation_pos (n : ℕ) :
    0 < harmonicPerturbation n := by
  rw [harmonicPerturbation_def]
  positivity

/-- Every term of `harmonicPerturbation` is nonnegative. -/
theorem harmonicPerturbation_nonneg (n : ℕ) :
    0 ≤ harmonicPerturbation n :=
  (harmonicPerturbation_pos n).le

/-- The harmonic perturbation sequence `1 / (n + 1)` converges to `0` as `n → ∞`. -/
theorem tendsto_harmonicPerturbation_zero :
    Filter.Tendsto harmonicPerturbation Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The harmonic perturbation sequence `1 / (n + 1)` is not summable. -/
theorem not_summable_harmonicPerturbation :
    ¬ Summable harmonicPerturbation := by
  intro hs
  have hs_shift : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert hs using 1
    ext n
    rw [harmonicPerturbation_def]
    push_cast
    ring
  exact Real.not_summable_natCast_inv hs_shift

/-- Unconditional Hilbert-space witness in `ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) with the harmonic
perturbation `ε n = 1 / (n + 1)`: there exists an almost Auerbach `(1 + 1 / (n + 1))`-bounded
Markushevich basis in `ℓ²(ℕ, 𝕜)` that is neither strong nor a Schauder basis after any
permutation. -/
theorem exists_harmonic_almostAuerbach_not_isStrongMarkushevichBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis harmonicPerturbation x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      ¬ IsStrongMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x :=
  exists_almostAuerbach_not_isStrongMarkushevichBasis_lp_two 𝕜
    harmonicPerturbation_nonneg tendsto_harmonicPerturbation_zero
    not_summable_harmonicPerturbation

/-- Unconditional strong Hilbert-space witness in `ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) with the harmonic
perturbation `ε n = 1 / (n + 1)`: there exists an almost Auerbach `(1 + 1 / (n + 1))`-bounded
strong Markushevich basis in `ℓ²(ℕ, 𝕜)` that is not a Schauder basis after any permutation. -/
theorem exists_harmonic_almostAuerbach_isStrong_not_isPermutedSchauderBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis harmonicPerturbation x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      IsStrongMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x :=
  exists_almostAuerbach_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two 𝕜
    harmonicPerturbation_nonneg tendsto_harmonicPerturbation_zero
    not_summable_harmonicPerturbation

/-- The inverse-square-root perturbation sequence `ε n = 1 / √(n + 1)` on `ℕ`, which is strictly
positive, tends to `0`, and satisfies `∑ (ε n)^2 = ∑ 1 / (n + 1) = ∞`. -/
def invSqrtPerturbation (n : ℕ) : ℝ :=
  1 / Real.sqrt (n + 1)

/-- Definitional unfolding of `invSqrtPerturbation`. -/
theorem invSqrtPerturbation_def (n : ℕ) :
    invSqrtPerturbation n = 1 / Real.sqrt (n + 1) := by
  rfl

/-- Every term of `invSqrtPerturbation` is strictly positive. -/
theorem invSqrtPerturbation_pos (n : ℕ) :
    0 < invSqrtPerturbation n := by
  rw [invSqrtPerturbation_def]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))

/-- Every term of `invSqrtPerturbation` is nonnegative. -/
theorem invSqrtPerturbation_nonneg (n : ℕ) :
    0 ≤ invSqrtPerturbation n :=
  (invSqrtPerturbation_pos n).le

/-- The inverse-square-root perturbation sequence `1 / √(n + 1)` converges to `0` as `n → ∞`. -/
theorem tendsto_invSqrtPerturbation_zero :
    Filter.Tendsto invSqrtPerturbation Filter.atTop (nhds 0) := by
  have heq : invSqrtPerturbation = fun n ↦ Real.sqrt (harmonicPerturbation n) := by
    ext n
    rw [invSqrtPerturbation_def, harmonicPerturbation_def, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  rw [heq, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp tendsto_harmonicPerturbation_zero

/-- The squared inverse-square-root perturbation series `∑ (1 / √(n + 1))^2` diverges. -/
theorem not_summable_sq_invSqrtPerturbation :
    ¬ Summable (fun n : ℕ ↦ (invSqrtPerturbation n) ^ 2) := by
  have hsq_eq : (fun n : ℕ ↦ (invSqrtPerturbation n) ^ 2) = harmonicPerturbation := by
    ext n
    rw [invSqrtPerturbation_def, harmonicPerturbation_def, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
  rw [hsq_eq]
  exact not_summable_harmonicPerturbation

/-- The sequence space `ℓ¹(ℕ, 𝕜)` over `𝕜` (`ℝ` or `ℂ`) is infinite-dimensional. -/
theorem not_finiteDimensional_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := by
  intro hfin
  set d := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
  let e : Fin (d + 1) → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k.1 (1 : 𝕜)
  have hli : LinearIndependent 𝕜 e := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have heval : (∑ k ∈ s, c k • e k) i.1 = 0 := by rw [hsum]; rfl
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      e, lp.single_apply] at heval
    have hterm : ∑ k ∈ s, c k * Pi.single (M := fun _ : ℕ ↦ 𝕜) k.1 (1 : 𝕜) i.1 = c i := by
      rw [Finset.sum_eq_single i
        (fun k _ hki ↦ by
          rw [Pi.single_eq_of_ne (fun hEq ↦ hki (Fin.ext hEq).symm), mul_zero])
        (fun hi_not ↦ absurd hi hi_not),
        Pi.single_eq_same, mul_one]
    exact hterm.symm.trans heval
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- The sequence space `ℓ¹(ℕ, 𝕜)` over `𝕜` (`ℝ` or `ℂ`) is separable. -/
theorem separableSpace_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 1) := by
  have : FiniteDimensional ℝ 𝕜 := inferInstance
  have : ProperSpace 𝕜 := FiniteDimensional.proper_real 𝕜
  let Φ : ∀ N : ℕ, (Fin N → 𝕜) → lp (fun _ : ℕ ↦ 𝕜) 1 :=
    fun N c ↦ ∑ i : Fin N, lp.single 1 i.1 (c i)
  have hΦ_cont (N : ℕ) : Continuous (Φ N) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (lp.isometry_single (p := 1) i.1).continuous.comp (continuous_apply i)
  let seq : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 :=
    fun p ↦ Φ p.unpair.1 (TopologicalSpace.denseSeq (Fin p.unpair.1 → 𝕜) p.unpair.2)
  refine ⟨⟨Set.range seq, Set.countable_range seq, Metric.denseRange_iff.mpr fun f r hr ↦ ?_⟩⟩
  have htend := (lp.hasSum_single ENNReal.one_ne_top f).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (r / 2) (half_pos hr)
  have hN_dist : dist (Φ N (fun i : Fin N ↦ f i.1)) f < r / 2 := by
    have hsum_eq : Φ N (fun i : Fin N ↦ f i.1) = ∑ j ∈ Finset.range N, lp.single 1 j (f j) :=
      Fin.sum_univ_eq_sum_range (fun j ↦ lp.single 1 j (f j)) N
    rw [hsum_eq]
    exact hN N le_rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hΦ_cont N).continuousAt (r / 2) (half_pos hr)
  obtain ⟨m, hm⟩ :=
    Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq (Fin N → 𝕜))
      (fun i : Fin N ↦ f i.1) δ hδ_pos
  rw [dist_comm] at hm
  have hm_dist :
      dist (Φ N (TopologicalSpace.denseSeq (Fin N → 𝕜) m)) (Φ N (fun i : Fin N ↦ f i.1)) <
        r / 2 :=
    hδ_ball hm
  refine ⟨Nat.pair N m, ?_⟩
  have hseq_eq : seq (Nat.pair N m) = Φ N (TopologicalSpace.denseSeq (Fin N → 𝕜) m) := by
    dsimp only [seq]
    rw [Nat.unpair_pair]
  rw [dist_comm, hseq_eq]
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Unconditional non-Hilbert Banach-space witness in `ℓ¹(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) with the
inverse-square-root perturbation `ε n = 1 / √(n + 1)`: there exists an almost Auerbach
`(1 + 1 / √(n + 1))`-bounded Markushevich basis in `ℓ¹(ℕ, 𝕜)` that is not a Schauder basis after any
permutation of its elements. -/
theorem exists_invSqrt_almostAuerbach_not_isPermutedSchauderBasis_lp_one
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)),
      IsOneAddBoundedMarkushevichBasis invSqrtPerturbation x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 1) := separableSpace_lp_one 𝕜
  exact exists_almostAuerbach_not_isPermutedSchauderBasis_of_not_summable_sq
    (not_finiteDimensional_lp_one 𝕜)
    invSqrtPerturbation_nonneg
    tendsto_invSqrtPerturbation_zero
    not_summable_sq_invSqrtPerturbation

end ConcreteWitnesses

end Papers.arxiv_2406_16467
