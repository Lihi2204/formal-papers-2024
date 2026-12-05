module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, Arsenii Sagdeev, Géza Tóth,
   "Canonical theorems in geometric Ramsey theory", arXiv:2404.11454,
   https://arxiv.org/abs/2404.11454, DOI: https://doi.org/10.5070/c65465673. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.CanonicalHalesJewett
public import PaperLib.Geometry.Euclidean.GeometricRamsey

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort

/-!
# Canonical Ramsey Theory in the Maximum Norm

Formalization of Section 3 (`\label{Sec3}`: Hales--Jewett theorem, Canonical Hales--Jewett theorem,
and max-norm canonical Ramsey theorem `\label{maxnorm1}`) of Panna Gehér, Arsenii Sagdeev, and
Géza Tóth, *Canonical theorems in geometric Ramsey theory* (`arXiv:2404.11454`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11454.multidimensional_halesJewett`: the multidimensional Hales--Jewett
  theorem.
* `Papers.arxiv_2404_11454.canonical_halesJewett`,
  `Papers.arxiv_2404_11454.canonical_halesJewett_isCanonical`: the Prömel--Voigt Canonical
  Hales--Jewett theorem for arbitrary palettes.
* `Papers.arxiv_2404_11454.cartesianPower`,
  `Papers.arxiv_2404_11454.hasCanonicalRamsey_mono_right`,
  `Papers.arxiv_2404_11454.exists_denseGrid_with_gap`: Cartesian powers in $\mathbb{R}_\infty^d$,
  right subset monotonicity of `Metric.HasCanonicalRamsey`, and the refined grid gap construction
  (`\eqref{eq_small}`).
* `Papers.arxiv_2404_11454.cartesianPower_maxNorm_canonical_ramsey`,
  `Papers.arxiv_2404_11454.maxNorm_canonical_ramsey`,
  `canonical_ramsey_piLp_top_univ`: the max-norm canonical Ramsey theorem for finite subsets of
  $\mathbb{R}_\infty^d$.
* `Papers.arxiv_2404_11454.exists_eq_small_figure_witness`,
  `Papers.arxiv_2404_11454.maxNorm_canonical_ramsey_triangle_witness`: concrete witnesses
  corresponding to the four-point grid construction and a three-point equilateral configuration in
  $\mathbb{R}_\infty^2$.

## Source correspondence

Corresponds to Section 3 of `arXiv:2404.11454`
(`geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex`):
* `\label{theorem_MHJ}`: `Papers.arxiv_2404_11454.multidimensional_halesJewett`.
* `\label{theorem_CHJ}`: `Papers.arxiv_2404_11454.canonical_halesJewett`,
  `Papers.arxiv_2404_11454.canonical_halesJewett_isCanonical`.
* `\eqref{eq_small}`: `Papers.arxiv_2404_11454.exists_denseGrid_with_gap`.
* `\label{maxnorm1}`: `Papers.arxiv_2404_11454.cartesianPower_maxNorm_canonical_ramsey`,
  `Papers.arxiv_2404_11454.maxNorm_canonical_ramsey`,
  `Papers.arxiv_2404_11454.canonical_ramsey_piLp_top_univ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11454

open Set

/-! ### 1. Multidimensional and Canonical Hales--Jewett Theorems -/

section HalesJewett

/-- **Multidimensional Hales--Jewett theorem**: for all `k, r, m : ℕ`,
there exists `n : ℕ` such that every `Fin r`-coloring of `Fin n → Fin k` admits a monochromatic
`m`-dimensional combinatorial subspace. -/
theorem multidimensional_halesJewett (k r m : ℕ) :
    ∃ n : ℕ, ∀ c : (Fin n → Fin k) → Fin r,
      ∃ l : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), l.IsMono c :=
  Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Fin k) (Fin r) (Fin m)

/-- **Canonical Hales--Jewett theorem** (`\label{theorem_CHJ}`, Prömel--Voigt): for all
`k, m : ℕ`, there exists `n : ℕ` (independent of the palette `κ`) such that every coloring
`c : (Fin n → Fin k) → κ` admits an `m`-dimensional subspace `W` and a setoid `s` on `Fin k`
such that `c (W x) = c (W y) ↔ equivColoring s x = equivColoring s y`. -/
theorem canonical_halesJewett (k m : ℕ) :
    ∃ n : ℕ, ∀ {κ : Type*} (c : (Fin n → Fin k) → κ),
      ∃ (W : Combinatorics.Subspace (Fin m) (Fin k) (Fin n)) (s : Setoid (Fin k)),
        ∀ x y : Fin m → Fin k,
          c (W x) = c (W y) ↔
            Combinatorics.equivColoring s x = Combinatorics.equivColoring s y :=
  Combinatorics.Subspace.exists_canonical_equivColoring_in_high_dimension (Fin k) m

/-- `IsCanonical` formulation of the **Canonical Hales--Jewett theorem**. -/
theorem canonical_halesJewett_isCanonical (k m : ℕ) :
    ∃ n : ℕ, ∀ {κ : Type*} (c : (Fin n → Fin k) → κ),
      ∃ (W : Combinatorics.Subspace (Fin m) (Fin k) (Fin n)) (s : Setoid (Fin k)),
        W.IsCanonical s.r c := by
  obtain ⟨n, hn⟩ := canonical_halesJewett k m
  refine ⟨n, fun c ↦ ?_⟩
  obtain ⟨W, s, hW⟩ := hn c
  refine ⟨W, s, ?_⟩
  rw [Combinatorics.Subspace.isCanonical_iff]
  refine ⟨s.iseqv, fun x y ↦ (hW x y).trans ?_⟩
  exact Combinatorics.equivColoring_eq_iff s x y

end HalesJewett

/-! ### 2. Metric Helpers, Cartesian Powers, and Refined Grid Construction -/

section Helpers

/-- Cartesian power `A^d ⊆ PiLp ⊤ (fun _ : Fin d ↦ ℝ)` of a set `A ⊆ ℝ`. -/
@[expose] def cartesianPower (d : ℕ) (A : Set ℝ) : Set (PiLp ⊤ (fun _ : Fin d ↦ ℝ)) :=
  {x | ∀ i : Fin d, x i ∈ A}

/-- Definitional formula for `Papers.arxiv_2404_11454.cartesianPower`. -/
theorem cartesianPower_def (d : ℕ) (A : Set ℝ) :
    cartesianPower d A = {x : PiLp ⊤ (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, x i ∈ A} := rfl

@[simp, grind =]
theorem mem_cartesianPower_iff {d : ℕ} {A : Set ℝ} {x : PiLp ⊤ (fun _ : Fin d ↦ ℝ)} :
    x ∈ cartesianPower d A ↔ ∀ i : Fin d, x i ∈ A := Iff.rfl

private lemma isIsometricCopy_of_subset {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A₀ A : Set Y} {A' : Set X} (hsub : A₀ ⊆ A) (hcopy : Metric.IsIsometricCopy A A') :
    ∃ A₀' ⊆ A', Metric.IsIsometricCopy A₀ A₀' := by
  rw [Metric.isIsometricCopy_iff_dist] at hcopy
  obtain ⟨f, hf_bij, hf_dist⟩ := hcopy
  let g : A₀ → X := fun x ↦ (f ⟨x.1, hsub x.2⟩).1
  refine ⟨Set.range g, by rintro _ ⟨x, rfl⟩; exact (f ⟨x.1, hsub x.2⟩).2, ?_⟩
  rw [Metric.isIsometricCopy_iff_dist]
  refine ⟨fun x ↦ ⟨g x, x, rfl⟩, ⟨fun x₁ x₂ h ↦ ?_, fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩, fun x₁ x₂ ↦ ?_⟩
  · have hfx : (⟨x₁.1, hsub x₁.2⟩ : A) = ⟨x₂.1, hsub x₂.2⟩ :=
      hf_bij.injective (Subtype.ext (congrArg (fun z : Set.range g ↦ (z : X)) h))
    exact Subtype.ext (congrArg (fun z : A ↦ (z : Y)) hfx)
  · exact hf_dist ⟨x₁.1, hsub x₁.2⟩ ⟨x₂.1, hsub x₂.2⟩

/-- `Metric.HasCanonicalRamsey` is downward monotone in the target configuration `A`. -/
theorem hasCanonicalRamsey_mono_right {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : Set X} {A₀ A : Set Y} (hsub : A₀ ⊆ A) (h : Metric.HasCanonicalRamsey C A) :
    Metric.HasCanonicalRamsey C A₀ := by
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff] at h ⊢
  intro κ c
  rcases h κ c with ⟨A', hAC, hcopy, col, hcol⟩ | ⟨B', hBC, hcopy, hinj⟩
  · obtain ⟨A₀', hsub', hcopy₀⟩ := isIsometricCopy_of_subset hsub hcopy
    exact Or.inl ⟨A₀', hsub'.trans hAC, hcopy₀, col, fun x hx ↦ hcol x (hsub' hx)⟩
  · obtain ⟨B₀', hsub', hcopy₀⟩ := isIsometricCopy_of_subset hsub hcopy
    exact Or.inr ⟨B₀', hsub'.trans hBC, hcopy₀,
      fun x hx y hy hxy ↦ hinj x (hsub' hx) y (hsub' hy) hxy⟩

private lemma isIsometricCopy_range_of_dist_eq {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : ι → X} {g : ι → Y} (hf : Function.Injective f)
    (hd : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    Metric.IsIsometricCopy (Set.range f) (Set.range g) := by
  have hg : Function.Injective g := fun i j hij ↦
    hf (dist_eq_zero.mp (by rw [hd, hij, dist_self]))
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  rw [Metric.isIsometricCopy_iff_dist]
  refine ⟨e, e.bijective, fun x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := x.2
  obtain ⟨j, hj⟩ := y.2
  have hxi : (Equiv.ofInjective f hf).symm x = i :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hi.symm)
  have hyj : (Equiv.ofInjective f hf).symm y = j :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hj.symm)
  simp only [e, Equiv.trans_apply, hxi, hyj, Equiv.ofInjective_apply, Subtype.dist_eq,
    ← hi, ← hj, (hd i j).symm]

private lemma hasCanonicalRamsey_subsingleton {d : ℕ} {M : Set (PiLp ⊤ (fun _ : Fin d ↦ ℝ))}
    (hM : M.Subsingleton) :
    Metric.HasCanonicalRamsey (Set.univ : Set (PiLp ⊤ (fun _ : Fin 0 ↦ ℝ))) M := by
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff]
  intro κ c
  by_cases hne : M.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine Or.inl ⟨{0}, Set.subset_univ _, ?_, c ⟨0, Set.mem_univ _⟩, fun x hx ↦ ?_⟩
    · rw [Metric.isIsometricCopy_iff_dist]
      refine ⟨fun _ ↦ ⟨0, rfl⟩, ⟨fun x₁ x₂ _ ↦ ?_, fun ⟨_, hx⟩ ↦ ⟨⟨p₀, hp₀⟩, ?_⟩⟩,
        fun x₁ x₂ ↦ ?_⟩
      · exact Subtype.ext (hM x₁.2 x₂.2)
      · subst hx; rfl
      · have hx : x₁ = x₂ := Subtype.ext (hM x₁.2 x₂.2)
        subst hx
        simp
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine Or.inr ⟨∅, Set.subset_univ _,
      ⟨fun x ↦ x.2.elim, ⟨fun x ↦ x.2.elim, fun y ↦ y.2.elim⟩, fun x ↦ x.2.elim⟩,
      fun _ hx _ _ _ ↦ hx.elim⟩

/-- Refined grid construction (`\eqref{eq_small}`): given strictly increasing points
`a : Fin s → ℝ` with `2 ≤ s`, there exist `k ≥ 1`, strictly increasing points `b : Fin k → ℝ`, a
strictly increasing embedding `iEmb : Fin s → Fin k` with `b (iEmb j) = a j`, and `δ > 0` such that
every `a`-gap is at least `δ` and every consecutive `b`-gap is at most `δ`. -/
theorem exists_denseGrid_with_gap {s : ℕ} (hs : 2 ≤ s) (a : Fin s → ℝ) (ha : StrictMono a) :
    ∃ (k : ℕ) (b : Fin k → ℝ) (iEmb : Fin s → Fin k) (δ : ℝ),
      0 < k ∧ 0 < δ ∧ StrictMono b ∧ StrictMono iEmb ∧
        (∀ j : Fin s, b (iEmb j) = a j) ∧
        (∀ {j₁ j₂ : Fin s}, j₁ < j₂ → δ ≤ a j₂ - a j₁) ∧
        (∀ t : Fin (k - 1), b ⟨t.1 + 1, by omega⟩ - b ⟨t.1, by omega⟩ ≤ δ) := by
  let h0 : (Finset.univ : Finset (Fin (s - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let gap : Fin (s - 1) → ℝ := fun j ↦ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩
  let δ : ℝ := Finset.univ.inf' h0 gap
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
    have : (⟨j.1, by omega⟩ : Fin s) < ⟨j.1 + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
    exact sub_pos.mpr (ha this)
  have hδ_le : ∀ {j₁ j₂ : Fin s}, j₁ < j₂ → δ ≤ a j₂ - a j₁ := by
    intro j₁ j₂ hj
    have hj1 : j₁.1 + 1 ≤ j₂.1 := hj
    have hinf : δ ≤ gap ⟨j₁.1, by omega⟩ := Finset.inf'_le _ (Finset.mem_univ _)
    have hmono : a ⟨j₁.1 + 1, by omega⟩ ≤ a j₂ := ha.monotone (Fin.le_def.mpr hj1)
    dsimp [gap] at hinf
    linarith
  let Q : ℕ := Nat.ceil ((a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩) / δ) + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  have hQ_real : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  let k : ℕ := (s - 1) * Q + 1
  let b : Fin k → ℝ := fun idx ↦
    if h : idx.1 < (s - 1) * Q then
      let j := idx.1 / Q
      let r := idx.1 % Q
      have hj : j + 1 < s := by
        have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h; exact h)
        omega
      a ⟨j, by omega⟩ + ((r : ℝ) / (Q : ℝ)) * (a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩)
    else a ⟨s - 1, by omega⟩
  let iEmb : Fin s → Fin k := fun j ↦
    ⟨j.1 * Q, by
      have hj : j.1 ≤ s - 1 := by omega
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right Q hj)⟩
  have hstep : ∀ t : Fin (k - 1),
      0 < b ⟨t.1 + 1, by omega⟩ - b ⟨t.1, by omega⟩ ∧
        b ⟨t.1 + 1, by omega⟩ - b ⟨t.1, by omega⟩ ≤ δ := by
    intro t
    have ht : t.1 < (s - 1) * Q := by omega
    let j := t.1 / Q
    let r := t.1 % Q
    have hj : j < s - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at ht; exact ht)
    have hr : r < Q := Nat.mod_lt t.1 hQ_pos
    have hdiv_mod : Q * j + r = t.1 := Nat.div_add_mod t.1 Q
    have hbt : b ⟨t.1, by omega⟩ =
        a ⟨j, by omega⟩ + ((r : ℝ) / (Q : ℝ)) * (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩) := by
      simp [b, ht, j, r]
    have hbt1 : b ⟨t.1 + 1, by omega⟩ =
        if hr1 : r + 1 < Q then
          a ⟨j, by omega⟩ + (((r + 1 : ℕ) : ℝ) / (Q : ℝ)) * (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩)
        else a ⟨j + 1, by omega⟩ := by
      split_ifs with hr1
      · have ht1 : t.1 + 1 < (s - 1) * Q := by
          have h1 : Q * j + (r + 1) < Q * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have h2 : Q * (j + 1) ≤ (s - 1) * Q := by
            rw [Nat.mul_comm (s - 1) Q]; exact Nat.mul_le_mul_left Q hj
          omega
        have hq : (t.1 + 1) / Q = j := by
          rw [show t.1 + 1 = (r + 1) + Q * j by omega]
          rw [Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt hr1, zero_add]
        have hm : (t.1 + 1) % Q = r + 1 := by
          rw [show t.1 + 1 = (r + 1) + Q * j by omega]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
        simp [b, ht1, hq, hm]
      · have hr_eq : r + 1 = Q := by omega
        have ht1_eq : t.1 + 1 = (j + 1) * Q := by nlinarith
        by_cases hj1 : j + 1 < s - 1
        · have ht1 : t.1 + 1 < (s - 1) * Q := by
            rw [ht1_eq]; exact Nat.mul_lt_mul_of_pos_right hj1 hQ_pos
          have hq : (t.1 + 1) / Q = j + 1 := by rw [ht1_eq, Nat.mul_div_cancel _ hQ_pos]
          have hm : (t.1 + 1) % Q = 0 := by rw [ht1_eq, Nat.mul_mod_left]
          simp [b, ht1, hq, hm]
        · have hj_last : j + 1 = s - 1 := by omega
          have ht1 : ¬ t.1 + 1 < (s - 1) * Q := by rw [ht1_eq, hj_last]; omega
          simp [b, ht1, hj_last]
    have hdiff : b ⟨t.1 + 1, by omega⟩ - b ⟨t.1, by omega⟩ =
        (a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩) / (Q : ℝ) := by
      rw [hbt, hbt1]
      split_ifs with hr1
      · push_cast; field_simp; ring
      · have hr_eq : r = Q - 1 := by omega
        have hsub : ((r : ℝ)) = (Q : ℝ) - 1 := by
          rw [hr_eq, Nat.cast_sub hQ_pos]; simp
        rw [hsub]; field_simp; ring
    rw [hdiff]
    have hgap_pos : 0 < a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩ :=
      sub_pos.mpr (ha (Fin.lt_def.mpr (by simp)))
    have hgap_le :
        a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩ ≤ a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩ := by
      have h1 : a ⟨0, by omega⟩ ≤ a ⟨j, by omega⟩ := ha.monotone (Fin.le_def.mpr (Nat.zero_le _))
      have h2 : a ⟨j + 1, by omega⟩ ≤ a ⟨s - 1, by omega⟩ :=
        ha.monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith
    have hQ_bound : (a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩) / δ ≤ (Q : ℝ) := by
      have hceil := Nat.le_ceil ((a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩) / δ)
      have hle : (Nat.ceil ((a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩) / δ) : ℝ) ≤ (Q : ℝ) := by
        dsimp [Q]; push_cast; linarith
      exact hceil.trans hle
    refine ⟨div_pos hgap_pos hQ_real, ?_⟩
    rw [div_le_iff₀ hQ_real]
    calc a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩
        ≤ a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩ := hgap_le
      _ = δ * ((a ⟨s - 1, by omega⟩ - a ⟨0, by omega⟩) / δ) := by field_simp
      _ ≤ δ * (Q : ℝ) := mul_le_mul_of_nonneg_left hQ_bound hδ_pos.le
  have hb_mono : StrictMono b := by
    have hb_succ : ∀ {n₁ n₂ : ℕ} (hn₁ : n₁ < k) (hn₂ : n₂ < k), n₁ < n₂ →
        b ⟨n₁, hn₁⟩ < b ⟨n₂, hn₂⟩ := by
      intro n₁ n₂ hn₁ hn₂ hlt
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
      induction m generalizing n₂ with
      | zero =>
        have hm1 : n₂ = n₁ + 1 := by omega
        subst hm1
        exact sub_pos.mp (hstep ⟨n₁, by omega⟩).1
      | succ m ih =>
        have hlt_mid : n₁ < n₁ + m + 1 := by omega
        have hmid_lt : n₁ + m + 1 < k := by omega
        have h1 := ih hmid_lt hlt_mid (by omega)
        have h2 : b ⟨n₁ + m + 1, hmid_lt⟩ < b ⟨n₂, hn₂⟩ := by
          have hm1 : n₂ = n₁ + m + 1 + 1 := by omega
          subst hm1
          exact sub_pos.mp (hstep ⟨n₁ + m + 1, by omega⟩).1
        exact h1.trans h2
    intro p₁ p₂ hp
    exact hb_succ p₁.2 p₂.2 hp
  refine ⟨k, b, iEmb, δ, by omega, hδ_pos, hb_mono, ?_, ?_, hδ_le, fun t ↦ (hstep t).2⟩
  · intro j₁ j₂ hj
    exact Fin.lt_def.mpr (Nat.mul_lt_mul_of_pos_right hj hQ_pos)
  · intro j
    by_cases hj : j.1 < s - 1
    · have hlt : j.1 * Q < (s - 1) * Q := Nat.mul_lt_mul_of_pos_right hj hQ_pos
      have hq : (j.1 * Q) / Q = j.1 := Nat.mul_div_cancel _ hQ_pos
      have hm : (j.1 * Q) % Q = 0 := Nat.mul_mod_left _ _
      simp [b, iEmb, hlt, hq, hm]
    · have hj_last : j.1 = s - 1 := by omega
      have hlt : ¬ j.1 * Q < (s - 1) * Q := by rw [hj_last]; omega
      simp only [b, iEmb, hlt, ↓reduceDIte]
      exact congrArg a (Fin.ext hj_last.symm)

private lemma ceil_logb_two_pow_le {d s : ℕ} (hs : 1 ≤ s) :
    s ^ d ≤ 2 ^ Nat.ceil ((d : ℝ) * Real.logb 2 (s : ℝ)) := by
  let t : ℕ := Nat.ceil ((d : ℝ) * Real.logb 2 (s : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hle : (d : ℝ) * Real.logb 2 (s : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have hpow : ((s ^ d : ℕ) : ℝ) = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (s : ℝ)) := by
    push_cast
    rw [← Real.logb_pow, Real.rpow_logb (by norm_num) (by norm_num) (pow_pos hs_pos d)]
  have hle_real : ((s ^ d : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
    rw [hpow, show ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t : ℝ) by push_cast; rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  exact Nat.cast_le.mp hle_real

private lemma exists_adj_not_rel {k : ℕ} (hk : 1 ≤ k) (s : Setoid (Fin k))
    (hnot : ¬ ∀ u v : Fin k, s.r u v) :
    ∃ i : Fin (k - 1), ¬ s.r ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  by_contra hall
  push Not at hall
  have hzero : ∀ t : ℕ, ∀ ht : t < k, s.r ⟨0, hk⟩ ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact s.refl _
    | succ t ih =>
      intro ht
      exact s.trans (ih (by omega)) (hall ⟨t, by omega⟩)
  exact hnot fun u v ↦ s.trans (s.symm (hzero u.1 u.2)) (hzero v.1 v.2)

end Helpers

/-! ### 3. Max-Norm Canonical Ramsey Theorem -/

section MainTheorem

/-- Cartesian-power formulation of `\label{maxnorm1}`: for every finite alphabet `A : Finset ℝ`
and dimension `d : ℕ`, there exists `n : ℕ` such that `PiLp ⊤ (Fin n → ℝ) →_MR A^d`. -/
theorem cartesianPower_maxNorm_canonical_ramsey (A : Finset ℝ) (d : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
      (cartesianPower d (A : Set ℝ)) := by
  by_cases hsub : (cartesianPower d (A : Set ℝ)).Subsingleton
  · exact ⟨0, hasCanonicalRamsey_subsingleton hsub⟩
  · have hd_pos : 0 < d := by
      by_contra hd0
      have hd : d = 0 := by omega
      subst hd
      exact hsub (fun x _ y _ ↦ by ext i; exact Fin.elim0 i)
    have hA_card : 2 ≤ A.card := by
      by_contra hlt
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨x, hx, y, hy, hne⟩ := hsub
      have hcard1 : A.card ≤ 1 := by omega
      have hA_sub : (A : Set ℝ).Subsingleton := Finset.card_le_one.mp hcard1
      exact hne (by ext i; exact hA_sub (hx i) (hy i))
    let s : ℕ := A.card
    let a : Fin s → ℝ := A.orderEmbOfFin rfl
    have ha_mono : StrictMono a := (A.orderEmbOfFin rfl).strictMono
    have ha_range : Set.range a = (A : Set ℝ) := A.range_orderEmbOfFin rfl
    obtain ⟨k, b, iEmb, δ, hk_pos, hδ_pos, hb_mono, hiEmb_mono, hba, hδ_a, hδ_b⟩ :=
      exists_denseGrid_with_gap hA_card a ha_mono
    let t : ℕ := Nat.ceil ((d : ℝ) * Real.logb 2 (s : ℝ))
    let m : ℕ := d + t
    have hm_pos : 0 < m := by omega
    obtain ⟨n, hn⟩ := canonical_halesJewett k m
    refine ⟨n, ?_⟩
    rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_iff]
    intro κ c
    let φ : (Fin n → Fin k) → PiLp ⊤ (fun _ : Fin n ↦ ℝ) := fun v ↦ WithLp.toLp ⊤ (fun q ↦ b (v q))
    let c_grid : (Fin n → Fin k) → κ := fun v ↦ c ⟨φ v, Set.mem_univ _⟩
    obtain ⟨W, s_rel, hW⟩ := hn c_grid
    have hn_pos : 0 < n := by
      obtain ⟨q, _⟩ := W.proper ⟨0, hm_pos⟩
      exact Fin.pos q
    have hdist_W : ∀ x y : Fin m → Fin k,
        dist (φ (W x)) (φ (W y)) = ⨆ e : Fin m, |b (x e) - b (y e)| := by
      intro x y
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      rw [PiLp.dist_eq_iSup]
      refine le_antisymm (ciSup_le fun q ↦ ?_) (ciSup_le fun e ↦ ?_)
      · rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
        cases hq : W.idxFun q with
        | inl c0 =>
          simp only [Combinatorics.Subspace.apply_inl hq, sub_self, abs_zero]
          exact le_ciSup_of_le (Finite.bddAbove_range (fun e ↦ |b (x e) - b (y e)|)) ⟨0, hm_pos⟩
            (abs_nonneg _)
        | inr e =>
          simp only [Combinatorics.Subspace.apply_inr hq]
          exact le_ciSup (Finite.bddAbove_range (fun e ↦ |b (x e) - b (y e)|)) e
      · obtain ⟨q, hq⟩ := W.proper e
        refine le_ciSup_of_le (Finite.bddAbove_range _) q ?_
        simp [φ, Real.dist_eq, Combinatorics.Subspace.apply_inr hq]
    let pt_a : (Fin d → Fin s) → PiLp ⊤ (fun _ : Fin d ↦ ℝ) :=
      fun u ↦ WithLp.toLp ⊤ (fun j ↦ a (u j))
    have hpt_a_range : Set.range pt_a = cartesianPower d (A : Set ℝ) := by
      ext v
      simp only [Set.mem_range, mem_cartesianPower_iff, ← ha_range]
      constructor
      · rintro ⟨u, rfl⟩ j; exact ⟨u j, rfl⟩
      · intro hv
        choose u hu using hv
        exact ⟨u, by ext j; exact hu j⟩
    have hpt_a_inj : Function.Injective pt_a := by
      intro u₁ u₂ hu
      funext j
      exact ha_mono.injective (by
        simpa [pt_a] using congrArg (fun v : PiLp ⊤ (fun _ : Fin d ↦ ℝ) ↦ v j) hu)
    have hpt_a_dist : ∀ u₁ u₂ : Fin d → Fin s,
        dist (pt_a u₁) (pt_a u₂) = ⨆ j : Fin d, |a (u₁ j) - a (u₂ j)| := by
      intro u₁ u₂
      have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      rw [PiLp.dist_eq_iSup]
      refine congrArg iSup (funext fun j ↦ ?_)
      simp [pt_a, Real.dist_eq]
    by_cases htriv : ∀ p q : Fin k, s_rel.r p q
    · let x₁ : (Fin d → Fin s) → (Fin m → Fin k) := fun u e ↦
        if he : e.1 < d then iEmb (u ⟨e.1, he⟩) else ⟨0, hk_pos⟩
      have hdist1 : ∀ u₁ u₂ : Fin d → Fin s,
          dist (pt_a u₁) (pt_a u₂) = dist (φ (W (x₁ u₁))) (φ (W (x₁ u₂))) := by
        intro u₁ u₂
        rw [hpt_a_dist, hdist_W]
        have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
        have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
        refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun e ↦ ?_)
        · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨j.1, by omega⟩ ?_
          simp [x₁, j.2, hba]
        · by_cases he : e.1 < d
          · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨e.1, he⟩ ?_
            simp [x₁, he, hba]
          · simp only [x₁, he, ↓reduceDIte, sub_self, abs_zero]
            exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hd_pos⟩ (abs_nonneg _)
      let A' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := Set.range (fun u ↦ φ (W (x₁ u)))
      have hcopy : Metric.IsIsometricCopy (cartesianPower d (A : Set ℝ)) A' := by
        rw [← hpt_a_range]
        exact isIsometricCopy_range_of_dist_eq hpt_a_inj hdist1
      let u₀ : Fin d → Fin s := fun _ ↦ ⟨0, by omega⟩
      refine Or.inl ⟨A', Set.subset_univ _, hcopy, c ⟨φ (W (x₁ u₀)), Set.mem_univ _⟩, ?_⟩
      rintro y ⟨u, rfl⟩
      have heq : c_grid (W (x₁ u)) = c_grid (W (x₁ u₀)) := by
        rw [hW (x₁ u) (x₁ u₀), Combinatorics.equivColoring_eq_iff]
        intro e; exact htriv _ _
      exact heq
    · obtain ⟨i', hi'⟩ := exists_adj_not_rel hk_pos s_rel htriv
      let p₀ : Fin k := ⟨i'.1, by omega⟩
      let p₁ : Fin k := ⟨i'.1 + 1, by omega⟩
      have hp_gap : |b p₁ - b p₀| ≤ δ := by
        have hpos : 0 < b p₁ - b p₀ := sub_pos.mpr (hb_mono (Fin.lt_def.mpr (by simp [p₀, p₁])))
        rw [abs_of_pos hpos]
        exact hδ_b i'
      have hpow : Fintype.card (Fin d → Fin s) ≤ Fintype.card (Fin (m - d) → Bool) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, show m - d = t by omega]
        exact ceil_logb_two_pow_le (by omega)
      let e₁ := Fintype.equivFin (Fin d → Fin s)
      let e₂ := Fintype.equivFin (Fin (m - d) → Bool)
      let σ : (Fin d → Fin s) → (Fin (m - d) → Bool) := e₂.symm ∘ Fin.castLE hpow ∘ e₁
      have hσ_inj : Function.Injective σ :=
        e₂.symm.injective.comp ((Fin.castLE_injective hpow).comp e₁.injective)
      let chooseTwo : Bool → Fin k := fun tf ↦ if tf then p₁ else p₀
      let x₂ : (Fin d → Fin s) → (Fin m → Fin k) := fun u e ↦
        if he : e.1 < d then iEmb (u ⟨e.1, he⟩) else chooseTwo (σ u ⟨e.1 - d, by omega⟩)
      have hdist2 : ∀ u₁ u₂ : Fin d → Fin s,
          dist (pt_a u₁) (pt_a u₂) = dist (φ (W (x₂ u₁))) (φ (W (x₂ u₂))) := by
        intro u₁ u₂
        rw [hpt_a_dist, hdist_W]
        have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
        have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
        refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun e ↦ ?_)
        · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨j.1, by omega⟩ ?_
          simp [x₂, j.2, hba]
        · by_cases he : e.1 < d
          · refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨e.1, he⟩ ?_
            simp [x₂, he, hba]
          · by_cases hu : u₁ = u₂
            · subst hu; simp
            · have hne : ∃ j₀ : Fin d, u₁ j₀ ≠ u₂ j₀ := by
                by_contra hall; push Not at hall; exact hu (funext hall)
              obtain ⟨j₀, hj₀⟩ := hne
              have hδ_le_pt : δ ≤ ⨆ j : Fin d, |a (u₁ j) - a (u₂ j)| := by
                refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) j₀)
                rcases lt_or_gt_of_ne hj₀ with hlt | hgt
                · have h1 := hδ_a hlt
                  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha_mono hlt))]
                  exact h1
                · have h1 := hδ_a hgt
                  rw [abs_of_pos (sub_pos.mpr (ha_mono hgt))]
                  exact h1
              refine le_trans ?_ hδ_le_pt
              simp only [x₂, he, ↓reduceDIte, chooseTwo]
              cases σ u₁ ⟨e.1 - d, by omega⟩ <;> cases σ u₂ ⟨e.1 - d, by omega⟩
              · simpa using hδ_pos.le
              · simpa [abs_sub_comm] using hp_gap
              · simpa using hp_gap
              · simpa using hδ_pos.le
      let B' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := Set.range (fun u ↦ φ (W (x₂ u)))
      have hcopy : Metric.IsIsometricCopy (cartesianPower d (A : Set ℝ)) B' := by
        rw [← hpt_a_range]
        exact isIsometricCopy_range_of_dist_eq hpt_a_inj hdist2
      refine Or.inr ⟨B', Set.subset_univ _, hcopy, ?_⟩
      rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hcol
      suffices hu : u₁ = u₂ by subst hu; rfl
      by_contra hne
      have hσ_ne : σ u₁ ≠ σ u₂ := fun h ↦ hne (hσ_inj h)
      have hcoord : ∃ l : Fin (m - d), σ u₁ l ≠ σ u₂ l := by
        by_contra hall; push Not at hall; exact hσ_ne (funext hall)
      obtain ⟨l, hl⟩ := hcoord
      have heq_grid : c_grid (W (x₂ u₁)) = c_grid (W (x₂ u₂)) := hcol
      rw [hW (x₂ u₁) (x₂ u₂), Combinatorics.equivColoring_eq_iff] at heq_grid
      have hrel := heq_grid ⟨d + l.1, by omega⟩
      have hnot_d : ¬ d + l.1 < d := by omega
      have hl_idx : (⟨d + l.1 - d, by omega⟩ : Fin (m - d)) = l := Fin.ext (by simp)
      simp only [x₂, hnot_d, ↓reduceDIte, chooseTwo, hl_idx] at hrel
      cases h1 : σ u₁ l <;> cases h2 : σ u₂ l
      · exact hl (h1.trans h2.symm)
      · simp only [h1, h2, p₀, p₁, Bool.false_eq_true, ↓reduceIte] at hrel
        exact hi' hrel
      · simp only [h1, h2, p₀, p₁, Bool.false_eq_true, ↓reduceIte] at hrel
        exact hi' (s_rel.symm hrel)
      · exact hl (h1.trans h2.symm)

/-- **Max-norm canonical Ramsey theorem**: for every finite set
`M ⊆ PiLp ⊤ (fun _ : Fin d ↦ ℝ)` (i.e., $M \subset \mathbb{R}_\infty^d$), there exists `n : ℕ`
such that $\mathbb{R}_\infty^n \to_{\mathbf{MR}} M$. -/
theorem maxNorm_canonical_ramsey {d : ℕ} {M : Set (PiLp ⊤ (fun _ : Fin d ↦ ℝ))} (hM : M.Finite) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ))) M := by
  let A : Finset ℝ := hM.toFinset.biUnion fun x ↦ Finset.univ.image fun j : Fin d ↦ x j
  have hsub : M ⊆ cartesianPower d (A : Set ℝ) := by
    intro x hx j
    simp only [A, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_image,
      Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    exact ⟨x, hx, j, rfl⟩
  obtain ⟨n, hn⟩ := cartesianPower_maxNorm_canonical_ramsey A d
  exact ⟨n, hasCanonicalRamsey_mono_right hsub hn⟩

/-- Ambient universe-polymorphic elimination of `\label{maxnorm1}`: for every finite set
`M ⊆ PiLp ⊤ (fun _ : Fin d ↦ ℝ)`, there exists `n : ℕ` such that every coloring
`c : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → κ` into an arbitrary palette `κ` admits either a monochromatic
or a rainbow isometric copy of `M`. -/
theorem canonical_ramsey_piLp_top_univ {d : ℕ} {M : Set (PiLp ⊤ (fun _ : Fin d ↦ ℝ))}
    (hM : M.Finite) :
    ∃ n : ℕ, ∀ {κ : Type*} (c : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → κ),
      (∃ M' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy M M' ∧ Metric.IsMonoSet c M') ∨
      (∃ M' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy M M' ∧ Metric.IsRainbowSet c M') := by
  obtain ⟨n, hn⟩ := maxNorm_canonical_ramsey hM
  exact ⟨n, fun c ↦ hn.univ_elim c⟩

end MainTheorem

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete grid-gap witness illustrating `\eqref{eq_small}` (`A = {0, 16, 20, 26}`,
`B = {0, 4, 8, 12, 16, 20, 23, 26}`): `a` and `b` are strictly increasing, `iEmb := ![0, 4, 5, 7]`
embeds `a` into `b`, every consecutive `b`-gap is at most `4`, and every consecutive `a`-gap is at
least `4`. -/
theorem exists_eq_small_figure_witness :
    ∃ (a : Fin 4 → ℝ) (b : Fin 8 → ℝ) (iEmb : Fin 4 → Fin 8),
      StrictMono a ∧ StrictMono b ∧ StrictMono iEmb ∧
      (∀ j : Fin 4, b (iEmb j) = a j) ∧
      (∀ j : Fin 3, 4 ≤ a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩) ∧
      (∀ t : Fin 7, b ⟨t.1 + 1, by omega⟩ - b ⟨t.1, by omega⟩ ≤ 4) := by
  let a : Fin 4 → ℝ := ![0, 16, 20, 26]
  let b : Fin 8 → ℝ := ![0, 4, 8, 12, 16, 20, 23, 26]
  let iEmb : Fin 4 → Fin 8 := ![0, 4, 5, 7]
  refine ⟨a, b, iEmb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [a]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [b]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  · intro j; fin_cases j <;> norm_num [a, b, iEmb]
  · intro j; fin_cases j <;> norm_num [a]
  · intro t; fin_cases t <;> norm_num [b]

/-- Intended-domain non-vacuity witness for `maxNorm_canonical_ramsey`: the non-degenerate
three-point equilateral set `{(0,0), (1,0), (1,1)}` in `PiLp ⊤ (Fin 2 → ℝ)` admits a canonical
Ramsey dimension `n` where every arbitrary coloring contains a monochromatic or rainbow copy. -/
theorem maxNorm_canonical_ramsey_triangle_witness :
    ∃ n : ℕ, ∀ {κ : Type*} (c : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → κ),
      (∃ M' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy
          ({WithLp.toLp ⊤ ![(0 : ℝ), 0], WithLp.toLp ⊤ ![1, 0], WithLp.toLp ⊤ ![1, 1]} :
            Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) M' ∧
        Metric.IsMonoSet c M') ∨
      (∃ M' : Set (PiLp ⊤ (fun _ : Fin n ↦ ℝ)),
        Metric.IsIsometricCopy
          ({WithLp.toLp ⊤ ![(0 : ℝ), 0], WithLp.toLp ⊤ ![1, 0], WithLp.toLp ⊤ ![1, 1]} :
            Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) M' ∧
        Metric.IsRainbowSet c M') := by
  have hfin : ({WithLp.toLp ⊤ ![(0 : ℝ), 0], WithLp.toLp ⊤ ![1, 0], WithLp.toLp ⊤ ![1, 1]} :
      Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))).Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))
  exact canonical_ramsey_piLp_top_univ hfin

end Witnesses

end Papers.arxiv_2404_11454
