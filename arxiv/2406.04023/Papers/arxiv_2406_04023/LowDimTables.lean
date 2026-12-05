module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Papers.arxiv_2406_04023.TightDesigns

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional ($n = 3, 4$) Hyperoctahedral Design Tables and Counterexamples

Formalizes the complete $n = 3$ and $n = 4$ classification tables (`main.tex` lines 1001–1018)
and the two repaired $n = 4$ table entries (`main.tex` lines 1015–1017) of Béla Bajnok, *Orbits
of the hyperoctahedral group as Euclidean designs* (`arXiv:2406.04023v1`):

1. **Subset strength predicates (`HasSubsetDesignStrength`, `IsMaxSubsetDesignStrength`)** and
   sphere-count bounds $1 \le p \le |J|$ (`card_normSpectrum_hyperoctUnion_pos_and_le`,
   `not_hasSubsetDesignStrength_of_not_mem_Icc`).
2. **Complete $n = 3$ table (`main.tex` lines 1001–1008)**:
   cardinalities for all $7$ nonempty subsets $J \subseteq \{1, 2, 3\}$ (`n3_card_table`),
   maximum achievable strengths across all feasible $p \in \{1, 2, 3\}$ (`n3_maxStrength_table`),
   constant-weight spherical $3$-designs for $J \in \{\{1\}, \{2\}, \{3\}\}$
   (`n3_singleton_spherical_three_design`), and tight designs for $(\{1, 3\}, 2)$ and
   $(\{1, 2, 3\}, 3)$.
3. **Complete $n = 4$ table (`main.tex` lines 1011–1018) and counterexamples**:
   cardinalities for all $15$ nonempty subsets $J \subseteq \{1, 2, 3, 4\}$ (`n4_card_table`),
   maximum achievable strengths across all feasible $p \in \{1, 2, 3\}$ (plus $p = 4$ for
   $\{1, 2, 3, 4\}$) (`n4_maxStrength_table`), spherical designs for
   $J \in \{\{1\}, \{2\}, \{3\}, \{4\}, \{1, 4\}, \{1, 2, 4\}\}$ (`n4_spherical_designs`),
   counterexamples and repaired theorems for $J = \{2, 3, 4\}$ at $p = 1, 2, 3$ where true
   $\tau = 3 \ne 5$ (`n4_234_table_counterexamples`, `n4_234_maxStrength`), and counterexample
   and repaired characterization for $J = \{1, 2, 3, 4\}$ at $p = 1$ where true $\tau = 7 \ne 5$
   (`n4_full_J_p1_seven_counterexample`, `n4_full_J_seven_iff_R1`, `n4_full_J_p1_maxStrength`).

## Main declarations

* `Papers.«arxiv-2406.04023».HasSubsetDesignStrength`,
  `Papers.«arxiv-2406.04023».IsMaxSubsetDesignStrength`,
  `Papers.«arxiv-2406.04023».card_normSpectrum_hyperoctUnion_pos_and_le`,
  `Papers.«arxiv-2406.04023».not_hasSubsetDesignStrength_of_not_mem_Icc`
* `Papers.«arxiv-2406.04023».n3_card_table`,
  `Papers.«arxiv-2406.04023».n3_singleton_hasMaxStrength_three`,
  `Papers.«arxiv-2406.04023».n3_singleton_spherical_three_design`,
  `Papers.«arxiv-2406.04023».n3_pair_two_three_hasMaxStrength_three`,
  `Papers.«arxiv-2406.04023».n3_maxStrength_table`
* `Papers.«arxiv-2406.04023».n4_card_table`,
  `Papers.«arxiv-2406.04023».n4_universal_three_design_families`,
  `Papers.«arxiv-2406.04023».n4_singleton_two_hasMaxStrength_five`,
  `Papers.«arxiv-2406.04023».n4_pair_one_four_constWeight_hasMaxStrength_five`,
  `Papers.«arxiv-2406.04023».n4_triple_124_constWeight_hasMaxStrength_seven`,
  `Papers.«arxiv-2406.04023».n4_spherical_designs`,
  `Papers.«arxiv-2406.04023».n4_234_table_counterexamples`,
  `Papers.«arxiv-2406.04023».n4_234_maxStrength`,
  `Papers.«arxiv-2406.04023».n4_full_J_p1_seven_counterexample`,
  `Papers.«arxiv-2406.04023».n4_full_J_seven_iff_R1`,
  `Papers.«arxiv-2406.04023».n4_full_J_exists_seven_R1`,
  `Papers.«arxiv-2406.04023».n4_full_J_p1_maxStrength`,
  `Papers.«arxiv-2406.04023».n4_maxStrength_table`

## Source correspondence

* `main.tex`:
  * Section 4 ($n = 3$ table, lines 1001–1008): `n3_card_table`,
    `n3_singleton_hasMaxStrength_three`, `n3_singleton_spherical_three_design`,
    `n3_pair_two_three_hasMaxStrength_three`, `n3_maxStrength_table`.
  * Section 4 ($n = 4$ table, lines 1011–1018, 1021–1024): `n4_card_table`,
    `n4_universal_three_design_families`, `n4_singleton_two_hasMaxStrength_five`,
    `n4_pair_one_four_constWeight_hasMaxStrength_five`,
    `n4_triple_124_constWeight_hasMaxStrength_seven`, `n4_spherical_designs`,
    `n4_234_table_counterexamples`, `n4_234_maxStrength`,
    `n4_full_J_p1_seven_counterexample`, `n4_full_J_seven_iff_R1`,
    `n4_full_J_exists_seven_R1`, `n4_full_J_p1_maxStrength`, `n4_maxStrength_table`.

## Formalization notes

* `main.tex` lines 1015–1017 ($n = 4$, $J = \{2, 3, 4\}$, $p \in \{1, 2, 3\}$): the source table
  prints maximum strength $\tau = 5$ for all $p \in \{1, 2, 3\}$, whereas $\tau = 3$ for all
  positive radii and weights (`n4_234_table_counterexamples`, `n4_234_maxStrength`).
* `main.tex` line 1015 ($n = 4$, $J = \{1, 2, 3, 4\}$, $p = 1$): the source table prints maximum
  strength $\tau = 5$ for $p = 1$, whereas $r \equiv 1$ and $w = (11/4, 7/3, 9/16, 2)$ yields a
  Euclidean $7$-design on $p = 1$ sphere, so the maximum achievable strength is $\tau = 7$
  (`n4_full_J_p1_seven_counterexample`, `n4_full_J_seven_iff_R1`, `n4_full_J_p1_maxStrength`).
* `main.tex` line 1015 ($n = 4$, $J = \{1, 2, 4\}$, $p = 1$): the source table prints `7`
  without the `S` superscript, although equal radii and constant weights $w_1 = w_2 = w_4 > 0$
  achieve strength $7$ and yield a $48$-point spherical $7$-design
  (`n4_triple_124_constWeight_hasMaxStrength_seven`, `n4_spherical_designs`).
-/

public section

namespace Papers.arxiv_2406_04023

/-! ### 1. Subset Design Strength Predicates and General Helpers -/

/-- Existence of a Euclidean $t$-design supported on $\mathcal{X}(J)$ across $p$ concentric
spheres in $\mathbb{R}^n$. -/
@[expose] def HasSubsetDesignStrength (n p : ℕ) (J : Finset ℕ) (t : ℕ) : Prop :=
  ∃ r w : ℕ → ℝ,
    (∀ k ∈ J, 0 < r k) ∧
    (∀ k ∈ J, 0 < w k) ∧
    (normSpectrum (hyperoctUnion n J r)).card = p ∧
    IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) t

/-- Definitional unfolding of `HasSubsetDesignStrength`. -/
theorem hasSubsetDesignStrength_def (n p : ℕ) (J : Finset ℕ) (t : ℕ) :
    HasSubsetDesignStrength n p J t =
      (∃ r w : ℕ → ℝ,
        (∀ k ∈ J, 0 < r k) ∧
        (∀ k ∈ J, 0 < w k) ∧
        (normSpectrum (hyperoctUnion n J r)).card = p ∧
        IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) t) := rfl

/-- Maximum achievable design strength $\tau(J, p) = t$ for $(\mathcal{X}(J), w)$ on $p$
concentric spheres in $\mathbb{R}^n$. -/
@[expose] def IsMaxSubsetDesignStrength (n p : ℕ) (J : Finset ℕ) (t : ℕ) : Prop :=
  HasSubsetDesignStrength n p J t ∧ ∀ t', HasSubsetDesignStrength n p J t' → t' ≤ t

/-- Definitional unfolding of `IsMaxSubsetDesignStrength`. -/
theorem isMaxSubsetDesignStrength_def (n p : ℕ) (J : Finset ℕ) (t : ℕ) :
    IsMaxSubsetDesignStrength n p J t =
      (HasSubsetDesignStrength n p J t ∧
        ∀ t', HasSubsetDesignStrength n p J t' → t' ≤ t) := rfl

/-- For nonempty $J \subseteq \{1, \dots, n\}$ and positive radii $r_k > 0$, the number $p$ of
concentric spheres in $\mathcal{X}(J)$ satisfies $1 \le p \le |J|$. -/
theorem card_normSpectrum_hyperoctUnion_pos_and_le {n : ℕ} {J : Finset ℕ}
    (hJne : J.Nonempty) (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ}
    (hr : ∀ k ∈ J, 0 < r k) :
    1 ≤ (normSpectrum (hyperoctUnion n J r)).card ∧
      (normSpectrum (hyperoctUnion n J r)).card ≤ J.card := by
  rw [normSpectrum_hyperoctUnion hJ hr]
  exact ⟨Finset.one_le_card.mpr (hJne.image r), Finset.card_image_le⟩

/-- When $p = 0$ or $p > |J|$, no Euclidean $t$-design on $\mathcal{X}(J)$ can have $p$
concentric spheres. -/
theorem not_hasSubsetDesignStrength_of_not_mem_Icc {n p : ℕ} {J : Finset ℕ}
    (hJne : J.Nonempty) (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) (hp : p = 0 ∨ J.card < p)
    (t : ℕ) :
    ¬ HasSubsetDesignStrength n p J t := by
  rintro ⟨r, _, hr, _, hp_eq, _⟩
  obtain ⟨h1, hle⟩ := card_normSpectrum_hyperoctUnion_pos_and_le hJne hJ hr
  omega

private lemma hasMaxStrength_three_of_not_five {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k)
    (hnot5 : ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5) :
    HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) 3 := by
  refine ⟨prop_BBBB_three_design (by omega) hJ hr hw, fun t' ht' ↦ ?_⟩
  by_contra hgt
  have h4 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 4 := ht'.mono (by omega)
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  exact hnot5 (isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h4)

private lemma hasMaxStrength_five_of_not_seven {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (h5 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5)
    (hnot7 : ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7) :
    HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) 5 := by
  refine ⟨h5, fun t' ht' ↦ ?_⟩
  by_contra hgt
  have h6 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 6 := ht'.mono (by omega)
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  exact hnot7 (isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h6)

private lemma hasMaxStrength_seven {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ} (hJne : J.Nonempty)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k)
    (h7 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7) :
    HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) 7 := by
  refine ⟨h7, fun t' ht' ↦ ?_⟩
  by_contra hgt
  have h8 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 8 := ht'.mono (by omega)
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  exact prop_BBBB_not_nine_design hn hJne hJ hr hw
    (isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h8)

private lemma isMaxSubsetDesignStrength_of_forall_hasMaxStrength {n p τ : ℕ} {J : Finset ℕ}
    (hall : ∀ r w : ℕ → ℝ, (∀ k ∈ J, 0 < r k) → (∀ k ∈ J, 0 < w k) →
      HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) τ)
    {r₀ w₀ : ℕ → ℝ} (hr₀ : ∀ k ∈ J, 0 < r₀ k) (hw₀ : ∀ k ∈ J, 0 < w₀ k)
    (hp₀ : (normSpectrum (hyperoctUnion n J r₀)).card = p) :
    IsMaxSubsetDesignStrength n p J τ :=
  ⟨⟨r₀, w₀, hr₀, hw₀, hp₀, (hall r₀ w₀ hr₀ hw₀).1⟩,
    fun t' ⟨r, w, hr, hw, _, hdes⟩ ↦ (hall r w hr hw).2 t' hdes⟩

private lemma isMaxSubsetDesignStrength_five_of_not_seven {n p : ℕ} (hn : 2 ≤ n)
    {J : Finset ℕ} (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) (hex5 : HasSubsetDesignStrength n p J 5)
    (hnot7 : ∀ r w : ℕ → ℝ, (∀ k ∈ J, 0 < r k) → (∀ k ∈ J, 0 < w k) →
      (normSpectrum (hyperoctUnion n J r)).card = p →
      ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7) :
    IsMaxSubsetDesignStrength n p J 5 := by
  refine ⟨hex5, fun t' ⟨r, w, hr, hw, hp, hdes⟩ ↦ ?_⟩
  by_contra hgt
  have h6 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 6 := hdes.mono (by omega)
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  exact hnot7 r w hr hw hp (isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h6)

private lemma isMaxSubsetDesignStrength_seven {n p : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJne : J.Nonempty) (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n)
    (hex7 : HasSubsetDesignStrength n p J 7) :
    IsMaxSubsetDesignStrength n p J 7 :=
  ⟨hex7, fun t' ⟨r, w, hr, hw, _, hdes⟩ ↦ by
    by_cases ht : t' ≤ 7
    · exact ht
    · exact (hasMaxStrength_seven hn hJne hJ hr hw (hdes.mono (by omega))).2 t' hdes⟩

private lemma card_normSpectrum_const {n : ℕ} {J : Finset ℕ} (hJne : J.Nonempty)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ} {v : ℝ} (hv : 0 < v)
    (hr : ∀ k ∈ J, r k = v) :
    (normSpectrum (hyperoctUnion n J r)).card = 1 := by
  rw [normSpectrum_hyperoctUnion hJ (fun k hk ↦ hr k hk ▸ hv)]
  have himg : J.image r = {v} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hr k hk,
      fun hxv ↦ let ⟨k, hk⟩ := hJne; ⟨k, hk, hxv ▸ hr k hk⟩⟩
  rw [himg, Finset.card_singleton]

private lemma card_normSpectrum_pair_img {n a b : ℕ}
    (hJ : ∀ k ∈ ({a, b} : Finset ℕ), 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ}
    (hr : ∀ k ∈ ({a, b} : Finset ℕ), 0 < r k) (hne : r a ≠ r b) :
    (normSpectrum (hyperoctUnion n {a, b} r)).card = 2 := by
  rw [normSpectrum_hyperoctUnion hJ hr]
  have himg : ({a, b} : Finset ℕ).image r = {r a, r b} := by
    ext x; simp [Finset.mem_insert, Finset.mem_singleton]
  rw [himg, Finset.card_pair hne]

private lemma card_normSpectrum_triple_img {n a b c : ℕ}
    (hJ : ∀ k ∈ ({a, b, c} : Finset ℕ), 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ}
    (hr : ∀ k ∈ ({a, b, c} : Finset ℕ), 0 < r k)
    (hab : r a ≠ r b) (hac : r a ≠ r c) (hbc : r b ≠ r c) :
    (normSpectrum (hyperoctUnion n {a, b, c} r)).card = 3 := by
  rw [normSpectrum_hyperoctUnion hJ hr]
  have himg : ({a, b, c} : Finset ℕ).image r = {r a, r b, r c} := by
    ext x; simp [Finset.mem_insert, Finset.mem_singleton]
  rw [himg, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_isSphericalDesign_of_hyperoctUnion_unit {d t N : ℕ}
    {J : Finset ℕ} (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ d + 1)
    (hcard : (hyperoctUnion (d + 1) J (fun _ ↦ 1)).card = N) (hN : 1 ≤ N)
    (hdes : IsEuclideanDesign (hyperoctUnion (d + 1) J (fun _ ↦ 1))
      (orbitWeight (d + 1) J (fun _ ↦ 1) (fun _ ↦ 1)) t) :
    ∃ u : Fin N → Quadrature.UnitSphere d,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) =
        hyperoctUnion (d + 1) J (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign d t u := by
  let X := hyperoctUnion (d + 1) J (fun _ ↦ 1)
  have hnorm : ∀ x ∈ X, ‖x‖ = 1 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 zero_lt_one hy
  have hw : ∀ x ∈ X, orbitWeight (d + 1) J (fun _ ↦ 1) (fun _ ↦ 1) x = 1 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact orbitWeight_apply_of_mem (fun j hj ↦ (hJ j hj).1) (fun _ _ ↦ zero_lt_one) hk hy
  let e : Fin N ≃ { x // x ∈ X } := (X.equivFinOfCardEq hcard).symm
  let u : Fin N → Quadrature.UnitSphere d :=
    fun i ↦ ⟨(e i).1, mem_sphere_zero_iff_norm.mpr (hnorm _ (e i).2)⟩
  have hu : Function.Injective u := fun i j hij ↦
    e.injective (Subtype.ext (congrArg (fun p : Quadrature.UnitSphere d ↦ p.1) hij))
  have hX : X = Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
  have hXne : X.Nonempty := Finset.card_pos.mp (hcard ▸ hN)
  exact ⟨u, hu, hX.symm,
    (isEuclideanDesign_unitSphere_iff_isSphericalDesign hu hX zero_lt_one hw).mp ⟨hXne, hdes⟩⟩

/-! ### 2. Complete $n = 3$ Classification Table (`main.tex` lines 1001–1008) -/

/-- **Section 4 ($n = 3$ table, `main.tex` line 1004)**: cardinalities $|\mathcal{X}(J)|$ for all
$7$ nonempty subsets $J \subseteq \{1, 2, 3\}$ and any positive radii $r_k > 0$:
$|\mathcal{X}(\{1\})| = 6$, $|\mathcal{X}(\{2\})| = 12$, $|\mathcal{X}(\{3\})| = 8$,
$|\mathcal{X}(\{1, 2\})| = 18$, $|\mathcal{X}(\{1, 3\})| = 14$, $|\mathcal{X}(\{2, 3\})| = 20$, and
$|\mathcal{X}(\{1, 2, 3\})| = 26$. -/
theorem n3_card_table {r : ℕ → ℝ} (hr : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k) :
    (hyperoctUnion 3 {1} r).card = 6 ∧
    (hyperoctUnion 3 {2} r).card = 12 ∧
    (hyperoctUnion 3 {3} r).card = 8 ∧
    (hyperoctUnion 3 {1, 2} r).card = 18 ∧
    (hyperoctUnion 3 {1, 3} r).card = 14 ∧
    (hyperoctUnion 3 {2, 3} r).card = 20 ∧
    (hyperoctUnion 3 {1, 2, 3} r).card = 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [card_hyperoctUnion (by decide) (fun k hk ↦ hr k (by fin_cases hk <;> decide))]
    decide

/-- **Section 4 ($n = 3$ table, `main.tex` line 1005)**: for each singleton
$J = \{k\} \subseteq \{1, 2, 3\}$ and any $r_k, w_k > 0$, $(\mathcal{X}(\{k\}), w)$ has
maximum design strength $3$. -/
theorem n3_singleton_hasMaxStrength_three {k : ℕ} (hk : k ∈ ({1, 2, 3} : Finset ℕ))
    {r w : ℕ → ℝ} (hr : 0 < r k) (hw : 0 < w k) :
    HasMaxStrength (hyperoctUnion 3 {k} r) (orbitWeight 3 {k} r w) 3 := by
  have hJ : ∀ j ∈ ({k} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by
    intro j hj; rw [Finset.mem_singleton.mp hj]; fin_cases hk <;> decide
  refine hasMaxStrength_three_of_not_five (by decide) hJ
    (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hr)
    (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hw) ?_
  have hk1 : 1 ≤ k := (hJ k (Finset.mem_singleton_self k)).1
  have hk3 : k ≤ 3 := (hJ k (Finset.mem_singleton_self k)).2
  rw [prop_L_card_one (by decide) hk1 hk3 hr hw]
  omega

/-- **Section 4 ($n = 3$ table, `main.tex` lines 1005, 1021)**: on the unit sphere $S^2$ with
constant positive weight, each singleton orbit $\mathcal{I}_1^3$ ($6$ points),
$\frac{1}{\sqrt{2}} \mathcal{I}_2^3$ ($12$ points), and $\frac{1}{\sqrt{3}} \mathcal{I}_3^3$
($8$ points) forms a spherical $3$-design (`3^S`). -/
theorem n3_singleton_spherical_three_design :
    (∃ u : Fin 6 → Quadrature.UnitSphere 2, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 3))) =
        hyperoctUnion 3 {1} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 2 3 u) ∧
    (∃ u : Fin 12 → Quadrature.UnitSphere 2, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 3))) =
        hyperoctUnion 3 {2} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 2 3 u) ∧
    (∃ u : Fin 8 → Quadrature.UnitSphere 2, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 3))) =
        hyperoctUnion 3 {3} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 2 3 u) := by
  have hcards := n3_card_table (r := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  refine ⟨?_, ?_, ?_⟩
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.1 (by decide)
      (n3_singleton_hasMaxStrength_three (by decide) zero_lt_one zero_lt_one).1
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.2.1 (by decide)
      (n3_singleton_hasMaxStrength_three (by decide) zero_lt_one zero_lt_one).1
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.2.2.1 (by decide)
      (n3_singleton_hasMaxStrength_three (by decide) zero_lt_one zero_lt_one).1

/-- **Section 4 ($n = 3$ table, `main.tex` lines 1005–1006)**: for $J = \{2, 3\}$ and any
positive radii $r_2, r_3 > 0$ and weights $w_2, w_3 > 0$, $(\mathcal{X}(\{2, 3\}), w)$ has
maximum design strength $3$. -/
theorem n3_pair_two_three_hasMaxStrength_three {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({2, 3} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({2, 3} : Finset ℕ), 0 < w k) :
    HasMaxStrength (hyperoctUnion 3 {2, 3} r) (orbitWeight 3 {2, 3} r w) 3 := by
  have hJ : ∀ k ∈ ({2, 3} : Finset ℕ), 1 ≤ k ∧ k ≤ 3 := by decide
  refine hasMaxStrength_three_of_not_five (by decide) hJ hr hw ?_
  intro h5
  obtain ⟨k₁, hk₁, _, _, hlt, _⟩ :=
    (prop_L_card_ge_two (by decide) (by decide) hJ hr).mp ⟨w, hw, h5⟩
  fin_cases hk₁ <;> norm_num at hlt

private lemma n3_pair_one_two_not_seven {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 2} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 2} : Finset ℕ), 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 3 {1, 2} r) (orbitWeight 3 {1, 2} r w) 7 := by
  intro h7
  have hG := ((prop_HHA_card_two (by decide : 3 ≤ 3) (by decide) (by decide : 1 < 2)
    (by decide) (hr 1 (by decide)) (hr 2 (by decide))).mp
    ⟨w, hw 1 (by decide), hw 2 (by decide), h7⟩).2
  rw [polyG_def] at hG
  omega

private lemma n3_pair_one_three_not_seven {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 3 {1, 3} r) (orbitWeight 3 {1, 3} r w) 7 := by
  intro h7
  have hG := ((prop_HHA_card_two (by decide : 3 ≤ 3) (by decide) (by decide : 1 < 3)
    (by decide) (hr 1 (by decide)) (hr 3 (by decide))).mp
    ⟨w, hw 1 (by decide), hw 3 (by decide), h7⟩).2
  rw [polyG_def] at hG
  omega

/-- **Section 4 ($n = 3$ table, `main.tex` lines 1001–1008)**: complete maximum-strength
classification for $(\mathcal{X}(J), w)$ across all $7$ nonempty subsets
$J \subseteq \{1, 2, 3\}$ and all sphere counts $p$:
* $J = \{1\}, \{2\}, \{3\}$: $\tau(J, 1) = 3$;
* $J = \{1, 2\}$: $\tau(\{1, 2\}, 1) = \tau(\{1, 2\}, 2) = 5$;
* $J = \{1, 3\}$: $\tau(\{1, 3\}, 1) = \tau(\{1, 3\}, 2) = 5$ (tight at $p = 2$, size $14$);
* $J = \{2, 3\}$: $\tau(\{2, 3\}, 1) = \tau(\{2, 3\}, 2) = 3$;
* $J = \{1, 2, 3\}$: $\tau(\{1, 2, 3\}, 1) = 7$, $\tau(\{1, 2, 3\}, 2) = 5$,
  $\tau(\{1, 2, 3\}, 3) = 7$ (tight at $p = 3$, size $26$);
* and no $p$-sphere design exists when $p = 0$ or $p > |J|$. -/
theorem n3_maxStrength_table :
    IsMaxSubsetDesignStrength 3 1 {1} 3 ∧
    IsMaxSubsetDesignStrength 3 1 {2} 3 ∧
    IsMaxSubsetDesignStrength 3 1 {3} 3 ∧
    IsMaxSubsetDesignStrength 3 1 {1, 2} 5 ∧
    IsMaxSubsetDesignStrength 3 2 {1, 2} 5 ∧
    IsMaxSubsetDesignStrength 3 1 {1, 3} 5 ∧
    IsMaxSubsetDesignStrength 3 2 {1, 3} 5 ∧
    (∃ r w : ℕ → ℝ, (∀ k ∈ ({1, 3} : Finset ℕ), 0 < r k) ∧
      (∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k) ∧
      (normSpectrum (hyperoctUnion 3 {1, 3} r)).card = 2 ∧
      IsTightEuclideanDesign (hyperoctUnion 3 {1, 3} r) (orbitWeight 3 {1, 3} r w) 5) ∧
    IsMaxSubsetDesignStrength 3 1 {2, 3} 3 ∧
    IsMaxSubsetDesignStrength 3 2 {2, 3} 3 ∧
    IsMaxSubsetDesignStrength 3 1 {1, 2, 3} 7 ∧
    IsMaxSubsetDesignStrength 3 2 {1, 2, 3} 5 ∧
    IsMaxSubsetDesignStrength 3 3 {1, 2, 3} 7 ∧
    (∃ r w : ℕ → ℝ, (∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k) ∧
      (∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k) ∧
      (normSpectrum (hyperoctUnion 3 {1, 2, 3} r)).card = 3 ∧
      IsTightEuclideanDesign (hyperoctUnion 3 {1, 2, 3} r) (orbitWeight 3 {1, 2, 3} r w) 7) ∧
    (∀ J ∈ ({ {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3} } : Finset (Finset ℕ)),
      ∀ p t : ℕ, p = 0 ∨ J.card < p → ¬ HasSubsetDesignStrength 3 p J t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ({1}, 1) -> 3
    refine isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun r w hr hw ↦ n3_singleton_hasMaxStrength_three (by decide)
        (hr 1 (by decide)) (hw 1 (by decide)))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({2}, 1) -> 3
    refine isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun r w hr hw ↦ n3_singleton_hasMaxStrength_three (by decide)
        (hr 2 (by decide)) (hw 2 (by decide)))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({3}, 1) -> 3
    refine isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun r w hr hw ↦ n3_singleton_hasMaxStrength_three (by decide)
        (hr 3 (by decide)) (hw 3 (by decide)))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨3, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({1, 2}, 1) -> 5
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun _ ↦ 1, fun k ↦ if k = 1 then 1 else 2, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_⟩
      (fun r w hr hw _ ↦ n3_pair_one_two_not_seven hr hw)
    · intro k hk; fin_cases hk <;> norm_num
    · exact card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl)
    · rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide)
        (fun _ _ ↦ zero_lt_one) (fun k hk ↦ by fin_cases hk <;> norm_num),
        Finset.sum_pair (by decide)]
      norm_num
  · -- ({1, 2}, 2) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 2
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 8 else 1
    have hr : ∀ k ∈ ({1, 2} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 2} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_pair_img (by decide) hr (by norm_num [r]), ?_⟩
      (fun r' w' hr' hw' _ ↦ n3_pair_one_two_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({1, 3}, 1) -> 5
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 8 else 9
    have hw : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun _ ↦ 1, w, fun _ _ ↦ zero_lt_one, hw,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), ?_⟩
      (fun r' w' hr' hw' _ ↦ n3_pair_one_three_not_seven hr' hw')
    rw [prop_L_pair_one_n (by decide) zero_lt_one zero_lt_one (hw 1 (by decide)) (hw 3 (by decide))]
    norm_num [w]
  · -- ({1, 3}, 2) -> 5
    obtain ⟨_, hspec, _, hdes, _⟩ :=
      cor_FG_1 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun k ↦ if k = 1 then 1 else 2,
        fun k ↦ if k = 1 then 1 else (9 / 8) * ((1 : ℝ) ^ 4 / (2 : ℝ) ^ 4) * 1,
        fun k hk ↦ by fin_cases hk <;> norm_num, fun k hk ↦ by fin_cases hk <;> norm_num,
        hspec, hdes⟩
      (fun r' w' hr' hw' _ ↦ n3_pair_one_three_not_seven hr' hw')
  · -- ({1, 3}, 2) tight witness
    obtain ⟨_, hspec, _, htight⟩ :=
      cor_FG_1 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    exact ⟨fun k ↦ if k = 1 then 1 else 2,
      fun k ↦ if k = 1 then 1 else (9 / 8) * ((1 : ℝ) ^ 4 / (2 : ℝ) ^ 4) * 1,
      fun k hk ↦ by fin_cases hk <;> norm_num, fun k hk ↦ by fin_cases hk <;> norm_num,
      hspec, htight⟩
  · -- ({2, 3}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun _ _ hr hw ↦ n3_pair_two_three_hasMaxStrength_three hr hw)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({2, 3}, 2) -> 3
    let r : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 2
    have hr : ∀ k ∈ ({2, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun _ _ hr' hw' ↦ n3_pair_two_three_hasMaxStrength_three hr' hw')
      hr (fun _ _ ↦ zero_lt_one) (card_normSpectrum_pair_img (by decide) hr (by norm_num [r]))
  · -- ({1, 2, 3}, 1) -> 7
    have hG12 : 0 < polyG 3 1 2 := by decide
    have hG23 : 0 < polyG 3 2 3 := by decide
    have hG13 : polyG 3 1 3 < 0 := by decide
    obtain ⟨w, hw1, hw2, hw3, hdes⟩ :=
      (prop_HHA_card_three_R1 (r := fun _ ↦ 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) zero_lt_one rfl rfl).mpr ⟨hG12, hG23, hG13⟩
    have hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k := by
      intro k hk; fin_cases hk <;> assumption
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨fun _ ↦ 1, w, fun _ _ ↦ zero_lt_one, hw,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), hdes⟩
  · -- ({1, 2, 3}, 2) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 3 then 2 else 1
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 16 else if k = 2 then 16 else 9 / 16
    have hr : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    have hspec : (normSpectrum (hyperoctUnion 3 {1, 2, 3} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 2, 3} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]
      rw [himg, Finset.card_pair (by norm_num)]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, hspec, ?_⟩ ?_
    · rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [r, w]
    · intro r' w' hr' hw' hp' h7
      have hJ : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 1 ≤ k ∧ k ≤ 3 := by decide
      rw [normSpectrum_hyperoctUnion hJ hr'] at hp'
      have hR2 : ({r' 1, r' 2, r' 3} : Finset ℝ).card = 2 := by
        have himg : ({1, 2, 3} : Finset ℕ).image r' = {r' 1, r' 2, r' 3} := by
          ext x; simp [Finset.mem_insert, Finset.mem_singleton]
        rwa [← himg]
      have hcond := (prop_HHA_card_three_R2 (n := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (hr' 1 (by decide)) (hr' 2 (by decide)) (hr' 3 (by decide)) hR2).mp
        ⟨w', hw' 1 (by decide), hw' 2 (by decide), hw' 3 (by decide), h7⟩
      have hmod : 3 % 3 = 1 := hcond.1
      omega
  · -- ({1, 2, 3}, 3) -> 7
    obtain ⟨_, hspec, _, hdes, _⟩ :=
      cor_FG_2 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    refine isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨_, _, fun k hk ↦ ?_, fun k hk ↦ ?_, hspec, hdes⟩
    · fin_cases hk <;> positivity
    · fin_cases hk <;> positivity
  · -- ({1, 2, 3}, 3) tight witness
    obtain ⟨_, hspec, _, htight⟩ :=
      cor_FG_2 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    refine ⟨_, _, fun k hk ↦ ?_, fun k hk ↦ ?_, hspec, htight⟩
    · fin_cases hk <;> positivity
    · fin_cases hk <;> positivity
  · -- Impossible sphere counts p = 0 or |J| < p
    intro J hJmem p t hp
    have hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ 3 := by
      intro k hk; fin_cases hJmem <;> fin_cases hk <;> decide
    have hJne : J.Nonempty := by fin_cases hJmem <;> decide
    exact not_hasSubsetDesignStrength_of_not_mem_Icc hJne hJ hp t

/-! ### 3. Complete $n = 4$ Classification Table (`main.tex` lines 1011–1018) and Counterexamples -/

/-- **Section 4 ($n = 4$ table, `main.tex` line 1014)**: cardinalities $|\mathcal{X}(J)|$ for all
$15$ nonempty subsets $J \subseteq \{1, 2, 3, 4\}$ and any positive radii $r_k > 0$:
$8, 24, 32, 16, 32, 40, 24, 56, 40, 48, 64, 48, 56, 72, 80$. -/
theorem n4_card_table {r : ℕ → ℝ} (hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k) :
    (hyperoctUnion 4 {1} r).card = 8 ∧
    (hyperoctUnion 4 {2} r).card = 24 ∧
    (hyperoctUnion 4 {3} r).card = 32 ∧
    (hyperoctUnion 4 {4} r).card = 16 ∧
    (hyperoctUnion 4 {1, 2} r).card = 32 ∧
    (hyperoctUnion 4 {1, 3} r).card = 40 ∧
    (hyperoctUnion 4 {1, 4} r).card = 24 ∧
    (hyperoctUnion 4 {2, 3} r).card = 56 ∧
    (hyperoctUnion 4 {2, 4} r).card = 40 ∧
    (hyperoctUnion 4 {3, 4} r).card = 48 ∧
    (hyperoctUnion 4 {1, 2, 3} r).card = 64 ∧
    (hyperoctUnion 4 {1, 2, 4} r).card = 48 ∧
    (hyperoctUnion 4 {1, 3, 4} r).card = 56 ∧
    (hyperoctUnion 4 {2, 3, 4} r).card = 72 ∧
    (hyperoctUnion 4 {1, 2, 3, 4} r).card = 80 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [card_hyperoctUnion (by decide) (fun k hk ↦ hr k (by fin_cases hk <;> decide))]
    decide

private lemma n4_not_five_of_le_or_ge_two {J : Finset ℕ} (hJcard : 2 ≤ J.card)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ 4)
    (hbound : (∀ k ∈ J, k ≤ 2) ∨ (∀ k ∈ J, 2 ≤ k))
    {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) (hw : ∀ k ∈ J, 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 J r) (orbitWeight 4 J r w) 5 := by
  intro h5
  obtain ⟨k₁, hk₁, k₂, hk₂, hlt, hgt⟩ :=
    (prop_L_card_ge_two (by decide : 3 ≤ 4) hJcard hJ hr).mp ⟨w, hw, h5⟩
  rcases hbound with hle | hge
  · have : (k₂ : ℝ) ≤ 2 := Nat.cast_le.mpr (hle k₂ hk₂)
    linarith
  · have : (2 : ℝ) ≤ k₁ := Nat.cast_le.mpr (hge k₁ hk₁)
    linarith

/-- **Section 4 ($n = 4$ table, `main.tex` lines 1015–1017)**: for every
$J \in \{\{1\}, \{3\}, \{4\}, \{1, 2\}, \{2, 3\}, \{2, 4\}, \{3, 4\}, \{2, 3, 4\}\}$ and any
positive radii $r_k > 0$ and weights $w_k > 0$, $(\mathcal{X}(J), w)$ has maximum design strength
$3$. -/
theorem n4_universal_three_design_families :
    ∀ J ∈ ({ {1}, {3}, {4}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {2, 3, 4} } : Finset (Finset ℕ)),
      ∀ r w : ℕ → ℝ, (∀ k ∈ J, 0 < r k) → (∀ k ∈ J, 0 < w k) →
        HasMaxStrength (hyperoctUnion 4 J r) (orbitWeight 4 J r w) 3 := by
  intro J hJmem r w hr hw
  have hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ 4 := by
    intro k hk; fin_cases hJmem <;> fin_cases hk <;> decide
  refine hasMaxStrength_three_of_not_five (by decide) hJ hr hw ?_
  fin_cases hJmem
  · intro h5
    have := (prop_L_card_one (by decide : 3 ≤ 4) (by decide) (by decide)
      (hr 1 (by decide)) (hw 1 (by decide))).mp h5
    omega
  · intro h5
    have := (prop_L_card_one (by decide : 3 ≤ 4) (by decide) (by decide)
      (hr 3 (by decide)) (hw 3 (by decide))).mp h5
    omega
  · intro h5
    have := (prop_L_card_one (by decide : 3 ≤ 4) (by decide) (by decide)
      (hr 4 (by decide)) (hw 4 (by decide))).mp h5
    omega
  · exact n4_not_five_of_le_or_ge_two (by decide) hJ (Or.inl (by decide)) hr hw
  · exact n4_not_five_of_le_or_ge_two (by decide) hJ (Or.inr (by decide)) hr hw
  · exact n4_not_five_of_le_or_ge_two (by decide) hJ (Or.inr (by decide)) hr hw
  · exact n4_not_five_of_le_or_ge_two (by decide) hJ (Or.inr (by decide)) hr hw
  · exact n4_not_five_of_le_or_ge_two (by decide) hJ (Or.inr (by decide)) hr hw

/-- **Section 4 ($n = 4$ table, `main.tex` line 1015)**: for $J = \{2\}$ and any $r_2, w_2 > 0$,
$(\mathcal{X}(\{2\}), w)$ has maximum design strength $5$ (`5^S`). -/
theorem n4_singleton_two_hasMaxStrength_five {r w : ℕ → ℝ} (hr : 0 < r 2) (hw : 0 < w 2) :
    HasMaxStrength (hyperoctUnion 4 {2} r) (orbitWeight 4 {2} r w) 5 := by
  have hJ : ∀ k ∈ ({2} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  refine hasMaxStrength_five_of_not_seven (by decide) hJ
    (fun k hk ↦ Finset.mem_singleton.mp hk ▸ hr) ?_ ?_
  · exact (prop_L_card_one (by decide) (by decide) (by decide) hr hw).mpr ⟨rfl, rfl⟩
  · exact prop_HHA_card_one (by decide) (by decide) (by decide) hr hw

/-- **Section 4 ($n = 4$ table, `main.tex` lines 1015, 1021)**: for $J = \{1, 4\}$, any equal
radii $r_1 = r_4 = r_0 > 0$, and any constant positive weight $w_1 = w_4 = c > 0$,
$(\mathcal{X}(\{1, 4\}), w)$ has maximum design strength $5$ (`5^S`). -/
theorem n4_pair_one_four_constWeight_hasMaxStrength_five {r₀ c : ℝ}
    (hr₀ : 0 < r₀) (hc : 0 < c) :
    HasMaxStrength (hyperoctUnion 4 {1, 4} (fun _ ↦ r₀))
      (orbitWeight 4 {1, 4} (fun _ ↦ r₀) (fun _ ↦ c)) 5 := by
  have hJ : ∀ k ∈ ({1, 4} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  refine hasMaxStrength_five_of_not_seven (by decide) hJ (fun _ _ ↦ hr₀) ?_ ?_
  · rw [prop_L_pair_one_n (by decide) hr₀ hr₀ hc hc]
    norm_num [div_self hc.ne', div_self (pow_ne_zero 4 hr₀.ne')]
  · intro h7
    have hG := ((prop_HHA_card_two (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 4)
      (by decide) hr₀ hr₀).mp ⟨fun _ ↦ c, hc, hc, h7⟩).2
    rw [polyG_def] at hG
    omega

/-- **Section 4 ($n = 4$ table, `main.tex` line 1015)**: for $J = \{1, 2, 4\}$, any equal radii
$r_1 = r_2 = r_4 = r_0 > 0$, and any constant positive weight $w_1 = w_2 = w_4 = c > 0$,
$(\mathcal{X}(\{1, 2, 4\}), w)$ has maximum design strength $7$ (`7^S`). -/
theorem n4_triple_124_constWeight_hasMaxStrength_seven {r₀ c : ℝ}
    (hr₀ : 0 < r₀) (hc : 0 < c) :
    HasMaxStrength (hyperoctUnion 4 {1, 2, 4} (fun _ ↦ r₀))
      (orbitWeight 4 {1, 2, 4} (fun _ ↦ r₀) (fun _ ↦ c)) 7 := by
  have hJ : ∀ k ∈ ({1, 2, 4} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  refine hasMaxStrength_seven (by decide) ⟨1, by decide⟩ hJ
    (fun _ _ ↦ hr₀) (fun _ _ ↦ hc) ?_
  rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ
    (fun _ _ ↦ hr₀) (fun _ _ ↦ hc)]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), orbitCoeffU_def, polyP_def, polyQ_def]
  push_cast
  norm_num
  refine ⟨by ring, by ring, by ring⟩

/-- **Section 4 ($n = 4$ table, `main.tex` lines 1015, 1021)**: on the unit sphere $S^3$ with
constant positive weight, the configurations $\mathcal{I}_1^4$ ($8$ points, $t = 3$),
$\frac{1}{\sqrt{2}} \mathcal{I}_2^4$ ($24$ points, $t = 5$),
$\frac{1}{\sqrt{3}} \mathcal{I}_3^4$ ($32$ points, $t = 3$),
$\frac{1}{2} \mathcal{I}_4^4$ ($16$ points, $t = 3$),
$\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4$ ($24$ points, $t = 5$), and
$\mathcal{I}_1^4 \cup \frac{1}{\sqrt{2}} \mathcal{I}_2^4 \cup \frac{1}{2} \mathcal{I}_4^4$
($48$ points, $t = 7$) form spherical $t$-designs (`Quadrature.IsSphericalDesign`). -/
theorem n4_spherical_designs :
    (∃ u : Fin 8 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {1} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 3 u) ∧
    (∃ u : Fin 24 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {2} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 5 u) ∧
    (∃ u : Fin 32 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {3} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 3 u) ∧
    (∃ u : Fin 16 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {4} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 3 u) ∧
    (∃ u : Fin 24 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {1, 4} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 5 u) ∧
    (∃ u : Fin 48 → Quadrature.UnitSphere 3, Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {1, 2, 4} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 7 u) := by
  have hcards := n4_card_table (r := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  refine ⟨?_, d4_minimal_isSphericalDesign, ?_, ?_, d4_dual_minimal_isSphericalDesign, ?_⟩
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.1 (by decide)
      (n4_universal_three_design_families {1} (by decide) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)).1
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.2.2.1 (by decide)
      (n4_universal_three_design_families {3} (by decide) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)).1
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide) hcards.2.2.2.1 (by decide)
      (n4_universal_three_design_families {4} (by decide) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)).1
  · exact exists_isSphericalDesign_of_hyperoctUnion_unit (by decide)
      hcards.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      (n4_triple_124_constWeight_hasMaxStrength_seven zero_lt_one zero_lt_one).1

/-- Concrete counterexamples ($n = 4, J = \{2, 3, 4\}$ across $p = 1, 2, 3$) refuting the
printed maximum strength $\tau = 5$ in `main.tex` lines 1015–1017: for any positive weight
function $w$, none of the $p = 1$, $p = 2$, or $p = 3$ configurations is a Euclidean $5$-design,
and each has exact maximum strength $3$. -/
theorem n4_234_table_counterexamples :
    (let r : ℕ → ℝ := fun _ ↦ 1
     (normSpectrum (hyperoctUnion 4 {2, 3, 4} r)).card = 1 ∧
     ∀ w : ℕ → ℝ, 0 < w 2 → 0 < w 3 → 0 < w 4 →
       ¬ IsEuclideanDesign (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 5 ∧
       HasMaxStrength (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 3) ∧
    (let r : ℕ → ℝ := fun k ↦ if k = 4 then 2 else 1
     (normSpectrum (hyperoctUnion 4 {2, 3, 4} r)).card = 2 ∧
     ∀ w : ℕ → ℝ, 0 < w 2 → 0 < w 3 → 0 < w 4 →
       ¬ IsEuclideanDesign (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 5 ∧
       HasMaxStrength (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 3) ∧
    (let r : ℕ → ℝ := fun k ↦ if k = 2 then 1 else if k = 3 then 2 else 3
     (normSpectrum (hyperoctUnion 4 {2, 3, 4} r)).card = 3 ∧
     ∀ w : ℕ → ℝ, 0 < w 2 → 0 < w 3 → 0 < w 4 →
       ¬ IsEuclideanDesign (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 5 ∧
       HasMaxStrength (hyperoctUnion 4 {2, 3, 4} r) (orbitWeight 4 {2, 3, 4} r w) 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hr : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < r k := fun _ _ ↦ zero_lt_one
    refine ⟨card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), ?_⟩
    intro w hw2 hw3 hw4
    have hw : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < w k := by
      intro k hk; fin_cases hk <;> assumption
    have hmax := n4_universal_three_design_families {2, 3, 4} (by decide) r w hr hw
    exact ⟨fun h5 ↦ by have := hmax.2 5 h5; omega, hmax⟩
  · intro r
    have hr : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < r k := by
      intro k hk; fin_cases hk <;> norm_num [r]
    have hspec : (normSpectrum (hyperoctUnion 4 {2, 3, 4} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({2, 3, 4} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]
      rw [himg, Finset.card_pair (by norm_num)]
    refine ⟨hspec, fun w hw2 hw3 hw4 ↦ ?_⟩
    have hw : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < w k := by
      intro k hk; fin_cases hk <;> assumption
    have hmax := n4_universal_three_design_families {2, 3, 4} (by decide) r w hr hw
    exact ⟨fun h5 ↦ by have := hmax.2 5 h5; omega, hmax⟩
  · intro r
    have hr : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < r k := by
      intro k hk; fin_cases hk <;> norm_num [r]
    refine ⟨card_normSpectrum_triple_img (by decide) hr
      (by norm_num [r]) (by norm_num [r]) (by norm_num [r]), fun w hw2 hw3 hw4 ↦ ?_⟩
    have hw : ∀ k ∈ ({2, 3, 4} : Finset ℕ), 0 < w k := by
      intro k hk; fin_cases hk <;> assumption
    have hmax := n4_universal_three_design_families {2, 3, 4} (by decide) r w hr hw
    exact ⟨fun h5 ↦ by have := hmax.2 5 h5; omega, hmax⟩

/-- **Section 4 ($n = 4$ table, `main.tex` lines 1015–1017, repaired $J = \{2, 3, 4\}$ entry)**:
for every $p \in \{1, 2, 3\}$, the maximum achievable strength of $(\mathcal{X}(\{2, 3, 4\}), w)$
on $p$ concentric spheres is $3$ (and not $5$). -/
theorem n4_234_maxStrength :
    ∀ p ∈ ({1, 2, 3} : Finset ℕ),
      IsMaxSubsetDesignStrength 4 p {2, 3, 4} 3 ∧
      ¬ HasSubsetDesignStrength 4 p {2, 3, 4} 5 := by
  intro p hp
  have hall := n4_universal_three_design_families {2, 3, 4} (by decide)
  have hmax : IsMaxSubsetDesignStrength 4 p {2, 3, 4} 3 := by
    fin_cases hp
    · exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength hall
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
        n4_234_table_counterexamples.1.1
    · exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength hall
        (fun k hk ↦ by fin_cases hk <;> norm_num) (fun _ _ ↦ zero_lt_one)
        n4_234_table_counterexamples.2.1.1
    · exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength hall
        (fun k hk ↦ by fin_cases hk <;> norm_num) (fun _ _ ↦ zero_lt_one)
        n4_234_table_counterexamples.2.2.1
  exact ⟨hmax, fun h5 ↦ by have := hmax.2 5 h5; omega⟩

/-- Concrete counterexample ($n = 4, J = \{1, 2, 3, 4\}, p = 1$ with $r \equiv 1$ and
$(w_1, w_2, w_3, w_4) = (11/4, 7/3, 9/16, 2)$) refuting the printed maximum strength $\tau = 5$
at `main.tex` line 1015: this $1$-sphere configuration is a Euclidean $7$-design. -/
theorem n4_full_J_p1_seven_counterexample :
    let r : ℕ → ℝ := fun _ ↦ 1
    let w : ℕ → ℝ := fun k ↦
      if k = 1 then 11 / 4
      else if k = 2 then 7 / 3
      else if k = 3 then 9 / 16
      else 2
    (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 1 ∧
    HasMaxStrength (hyperoctUnion 4 {1, 2, 3, 4} r) (orbitWeight 4 {1, 2, 3, 4} r w) 7 := by
  intro r w
  have hJ : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k := fun _ _ ↦ zero_lt_one
  have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
  refine ⟨card_normSpectrum_const ⟨1, by decide⟩ hJ zero_lt_one (fun _ _ ↦ rfl), ?_⟩
  refine hasMaxStrength_seven (by decide) ⟨1, by decide⟩ hJ hr hw ?_
  rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [orbitCoeffU_def, polyP_def, polyQ_def, r, w, Nat.reduceEqDiff, ↓reduceIte]
  push_cast
  norm_num

/-- **Section 4 ($n = 4$ table, `main.tex` line 1015, repaired $p = 1$ characterization)**:
for $J = \{1, 2, 3, 4\}$ on a single sphere $r_1 = r_2 = r_3 = r_4 > 0$ with positive weights
$w_1, w_2, w_3, w_4 > 0$, $(\mathcal{X}(J), w)$ is a Euclidean $7$-design if and only if
$3 w_1 = 4 w_3 + 3 w_4$ and $27 w_2 = 16 w_3 + 27 w_4$. -/
theorem n4_full_J_seven_iff_R1 {r w : ℕ → ℝ}
    (hr1 : 0 < r 1) (hr12 : r 1 = r 2) (hr23 : r 2 = r 3) (hr34 : r 3 = r 4)
    (hw1 : 0 < w 1) (hw2 : 0 < w 2) (hw3 : 0 < w 3) (hw4 : 0 < w 4) :
    IsEuclideanDesign (hyperoctUnion 4 {1, 2, 3, 4} r)
      (orbitWeight 4 {1, 2, 3, 4} r w) 7 ↔
    3 * w 1 = 4 * w 3 + 3 * w 4 ∧ 27 * w 2 = 16 * w 3 + 27 * w 4 := by
  have hJ : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k := by
    intro k hk; fin_cases hk <;> linarith
  have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k := by
    intro k hk; fin_cases hk <;> assumption
  have hr21 : r 2 = r 1 := hr12.symm
  have hr31 : r 3 = r 1 := hr23.symm.trans hr21
  have hr41 : r 4 = r 1 := hr34.symm.trans hr31
  rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [orbitCoeffU_def, polyP_def, polyQ_def]
  push_cast
  norm_num
  rw [hr21, hr31, hr41]
  have hr4 : r 1 ^ 4 ≠ 0 := pow_ne_zero 4 hr1.ne'
  have hr6 : r 1 ^ 6 ≠ 0 := pow_ne_zero 6 hr1.ne'
  constructor
  · rintro ⟨heq1, heq2, _⟩
    have h1 : 4 * w 1 * r 1 ^ 4 - 16 / 3 * w 3 * r 1 ^ 4 - 4 * w 4 * r 1 ^ 4 = 0 := by
      linarith
    have h1' : (4 * w 1 - 16 / 3 * w 3 - 4 * w 4) * r 1 ^ 4 = 0 := by linarith
    have hw1_eq : 3 * w 1 = 4 * w 3 + 3 * w 4 := by
      have := (mul_eq_zero.mp h1').resolve_right hr4
      linarith
    have h2 : (12 * w 1 - 36 * w 2 + 16 / 3 * w 3 + 24 * w 4) * r 1 ^ 6 = 0 := by
      linarith
    have hw2_eq : 27 * w 2 = 16 * w 3 + 27 * w 4 := by
      have := (mul_eq_zero.mp h2).resolve_right hr6
      linarith
    exact ⟨hw1_eq, hw2_eq⟩
  · rintro ⟨hw1_eq, hw2_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · have : 4 * w 1 - 16 / 3 * w 3 - 4 * w 4 = 0 := by linarith
      linear_combination r 1 ^ 4 * this
    · have : 12 * w 1 - 36 * w 2 + 16 / 3 * w 3 + 24 * w 4 = 0 := by linarith
      linear_combination r 1 ^ 6 * this
    · have : 4 * w 1 - 16 / 3 * w 3 - 4 * w 4 = 0 := by linarith
      linear_combination r 1 ^ 6 * this

/-- **Section 4 ($n = 4$ table, `main.tex` line 1015)**: for $J = \{1, 2, 3, 4\}$ and any equal
positive radii $r_1 = r_2 = r_3 = r_4 > 0$ ($p = 1$), there exist positive weights
$w_1, w_2, w_3, w_4 > 0$ making $(\mathcal{X}(J), w)$ a Euclidean $7$-design of maximum strength
$7$. -/
theorem n4_full_J_exists_seven_R1 {r : ℕ → ℝ}
    (hr1 : 0 < r 1) (hr12 : r 1 = r 2) (hr23 : r 2 = r 3) (hr34 : r 3 = r 4) :
    ∃ w : ℕ → ℝ, 0 < w 1 ∧ 0 < w 2 ∧ 0 < w 3 ∧ 0 < w 4 ∧
      HasMaxStrength (hyperoctUnion 4 {1, 2, 3, 4} r) (orbitWeight 4 {1, 2, 3, 4} r w) 7 := by
  let w : ℕ → ℝ := fun k ↦
    if k = 1 then 11 / 4
    else if k = 2 then 7 / 3
    else if k = 3 then 9 / 16
    else 2
  have hw1 : 0 < w 1 := by norm_num [w]
  have hw2 : 0 < w 2 := by norm_num [w]
  have hw3 : 0 < w 3 := by norm_num [w]
  have hw4 : 0 < w 4 := by norm_num [w]
  have hJ : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ k ∧ k ≤ 4 := by decide
  have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> linarith
  have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> assumption
  refine ⟨w, hw1, hw2, hw3, hw4, hasMaxStrength_seven (by decide) ⟨1, by decide⟩ hJ hr hw ?_⟩
  rw [n4_full_J_seven_iff_R1 hr1 hr12 hr23 hr34 hw1 hw2 hw3 hw4]
  norm_num [w]

/-- **Section 4 ($n = 4$ table, `main.tex` line 1015, repaired $J = \{1, 2, 3, 4\}, p = 1$ entry)**:
the maximum achievable strength of $(\mathcal{X}(\{1, 2, 3, 4\}), w)$ on $p = 1$ sphere is $7$. -/
theorem n4_full_J_p1_maxStrength :
    IsMaxSubsetDesignStrength 4 1 {1, 2, 3, 4} 7 :=
  isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
    ⟨fun _ ↦ 1, _, fun _ _ ↦ zero_lt_one,
      fun k hk ↦ by fin_cases hk <;> norm_num,
      n4_full_J_p1_seven_counterexample.1,
      n4_full_J_p1_seven_counterexample.2.1⟩

private lemma n4_pair_one_three_not_seven {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {1, 3} r) (orbitWeight 4 {1, 3} r w) 7 := by
  intro h7
  have hG := ((prop_HHA_card_two (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 3)
    (by decide) (hr 1 (by decide)) (hr 3 (by decide))).mp
    ⟨w, hw 1 (by decide), hw 3 (by decide), h7⟩).2
  rw [polyG_def] at hG
  omega

private lemma n4_pair_one_four_not_seven {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 4} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 4} : Finset ℕ), 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {1, 4} r) (orbitWeight 4 {1, 4} r w) 7 := by
  intro h7
  have hG := ((prop_HHA_card_two (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 4)
    (by decide) (hr 1 (by decide)) (hr 4 (by decide))).mp
    ⟨w, hw 1 (by decide), hw 4 (by decide), h7⟩).2
  rw [polyG_def] at hG
  omega

private lemma n4_triple_134_not_seven {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {1, 3, 4} r) (orbitWeight 4 {1, 3, 4} r w) 7 := by
  intro h7
  have hG := ((prop_HHA_card_three_R3 (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 3)
    (by decide : 3 < 4) (by decide) (hr 1 (by decide)) (hr 3 (by decide))
    (hr 4 (by decide))).mp
    ⟨w, hw 1 (by decide), hw 3 (by decide), hw 4 (by decide), h7⟩).1
  rw [polyG_def] at hG
  omega

private lemma n4_triple_123_not_seven_R3 {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k)
    (hp : (normSpectrum (hyperoctUnion 4 {1, 2, 3} r)).card = 3) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {1, 2, 3} r) (orbitWeight 4 {1, 2, 3} r w) 7 := by
  intro h7
  have hr1 := hr 1 (by decide)
  have hr2 := hr 2 (by decide)
  have hr3 := hr 3 (by decide)
  have hQ := ((prop_HHA_card_three_R3 (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 2)
    (by decide : 2 < 3) (by decide) hr1 hr2 hr3).mp
    ⟨w, hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), h7⟩).2.2.2
  rw [eqQ_def, polyG_def, polyG_def, polyG_def] at hQ
  norm_num at hQ
  have hsq : r 1 ^ 2 = r 3 ^ 2 := by
    field_simp [hr1.ne', hr3.ne'] at hQ
    linarith
  have hr13 : r 1 = r 3 := by nlinarith
  rw [normSpectrum_hyperoctUnion (by decide) hr] at hp
  have hsub : ({1, 2, 3} : Finset ℕ).image r ⊆ {r 1, r 2} := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨j, rfl | rfl | rfl, rfl⟩ <;> simp [hr13]
  have hle := Finset.card_le_card hsub
  have hle2 : ({r 1, r 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  omega

private lemma n4_triple_124_not_seven_R3 {r w : ℕ → ℝ}
    (hr : ∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < r k) (hw : ∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < w k)
    (hp : (normSpectrum (hyperoctUnion 4 {1, 2, 4} r)).card = 3) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {1, 2, 4} r) (orbitWeight 4 {1, 2, 4} r w) 7 := by
  intro h7
  have hr1 := hr 1 (by decide)
  have hr2 := hr 2 (by decide)
  have hr4 := hr 4 (by decide)
  have hQ := ((prop_HHA_card_three_R3 (by decide : 3 ≤ 4) (by decide) (by decide : 1 < 2)
    (by decide : 2 < 4) (by decide) hr1 hr2 hr4).mp
    ⟨w, hw 1 (by decide), hw 2 (by decide), hw 4 (by decide), h7⟩).2.2.2
  rw [eqQ_def, polyG_def, polyG_def, polyG_def] at hQ
  norm_num at hQ
  have hsq : r 1 ^ 2 = r 4 ^ 2 := by
    field_simp [hr1.ne', hr4.ne'] at hQ
    linarith
  have hr14 : r 1 = r 4 := by nlinarith
  rw [normSpectrum_hyperoctUnion (by decide) hr] at hp
  have hsub : ({1, 2, 4} : Finset ℕ).image r ⊆ {r 1, r 2} := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨j, rfl | rfl | rfl, rfl⟩ <;> simp [hr14]
  have hle := Finset.card_le_card hsub
  have hle2 : ({r 1, r 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  omega

/-- **Section 4 ($n = 4$ table, `main.tex` lines 1011–1018, repaired)**: complete maximum-strength
classification for $(\mathcal{X}(J), w)$ across all $15$ nonempty subsets
$J \subseteq \{1, 2, 3, 4\}$ and all sphere counts $p$:
* $J \in \{\{1\}, \{3\}, \{4\}\}$ ($p = 1$): $\tau = 3$;
* $J = \{2\}$ ($p = 1$): $\tau = 5$;
* $J = \{1, 2\}$ ($p = 1, 2$): $\tau = 3$;
* $J = \{1, 3\}$ ($p = 1, 2$): $\tau = 5$;
* $J = \{1, 4\}$ ($p = 1, 2$): $\tau = 5$;
* $J \in \{\{2, 3\}, \{2, 4\}, \{3, 4\}\}$ ($p = 1, 2$): $\tau = 3$;
* $J = \{1, 2, 3\}$ ($p = 1, 2, 3$): $\tau = 7, 7, 5$;
* $J = \{1, 2, 4\}$ ($p = 1, 2, 3$): $\tau = 7, 7, 5$ (tight at $p = 2$, size $48$);
* $J = \{1, 3, 4\}$ ($p = 1, 2, 3$): $\tau = 5, 5, 5$;
* $J = \{2, 3, 4\}$ ($p = 1, 2, 3$): $\tau = 3, 3, 3$ (repairing printed `5, 5, 5`);
* $J = \{1, 2, 3, 4\}$ ($p = 1, 2, 3, 4$): $\tau = 7, 7, 7, 7$ (repairing printed `5` at $p = 1$);
* and no $p$-sphere design exists when $p = 0$ or $p > |J|$. -/
theorem n4_maxStrength_table :
    IsMaxSubsetDesignStrength 4 1 {1} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {2} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {3} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {4} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 2} 3 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 2} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 3} 5 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 3} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {2, 3} 3 ∧
    IsMaxSubsetDesignStrength 4 2 {2, 3} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {2, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 2 {2, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {3, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 2 {3, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 2, 3} 7 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 2, 3} 7 ∧
    IsMaxSubsetDesignStrength 4 3 {1, 2, 3} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 2, 4} 7 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 2, 4} 7 ∧
    (∃ r w : ℕ → ℝ, (∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < r k) ∧
      (∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < w k) ∧
      (normSpectrum (hyperoctUnion 4 {1, 2, 4} r)).card = 2 ∧
      IsTightEuclideanDesign (hyperoctUnion 4 {1, 2, 4} r) (orbitWeight 4 {1, 2, 4} r w) 7) ∧
    IsMaxSubsetDesignStrength 4 3 {1, 2, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 3, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 3, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 3 {1, 3, 4} 5 ∧
    IsMaxSubsetDesignStrength 4 1 {2, 3, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 2 {2, 3, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 3 {2, 3, 4} 3 ∧
    IsMaxSubsetDesignStrength 4 1 {1, 2, 3, 4} 7 ∧
    IsMaxSubsetDesignStrength 4 2 {1, 2, 3, 4} 7 ∧
    IsMaxSubsetDesignStrength 4 3 {1, 2, 3, 4} 7 ∧
    IsMaxSubsetDesignStrength 4 4 {1, 2, 3, 4} 7 ∧
    (∀ J ∈ ({ {1}, {2}, {3}, {4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
        {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {1, 2, 3, 4} } : Finset (Finset ℕ)),
      ∀ p t : ℕ, p = 0 ∨ J.card < p → ¬ HasSubsetDesignStrength 4 p J t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ({1}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {1} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({2}, 1) -> 5
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (fun r w hr hw ↦ n4_singleton_two_hasMaxStrength_five (hr 2 (by decide)) (hw 2 (by decide)))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({3}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {3} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨3, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({4}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {4} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨4, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({1, 2}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {1, 2} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({1, 2}, 2) -> 3
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 2
    have hr : ∀ k ∈ ({1, 2} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {1, 2} (by decide))
      hr (fun _ _ ↦ zero_lt_one) (card_normSpectrum_pair_img (by decide) hr (by norm_num [r]))
  · -- ({1, 3}, 1) -> 5
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 4 else 3
    have hw : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun _ ↦ 1, w, fun _ _ ↦ zero_lt_one, hw,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_pair_one_three_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide)
      (fun _ _ ↦ zero_lt_one) hw, Finset.sum_pair (by decide)]
    norm_num [w]
  · -- ({1, 3}, 2) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 2
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 64 else 3
    have hr : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_pair_img (by decide) hr (by norm_num [r]), ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_pair_one_three_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({1, 4}, 1) -> 5
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl),
        (n4_pair_one_four_constWeight_hasMaxStrength_five zero_lt_one zero_lt_one).1⟩
      (fun r' w' hr' hw' _ ↦ n4_pair_one_four_not_seven hr' hw')
  · -- ({1, 4}, 2) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 2
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 16 else 1
    have hr : ∀ k ∈ ({1, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_pair_img (by decide) hr (by norm_num [r]), ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_pair_one_four_not_seven hr' hw')
    rw [prop_L_pair_one_n (by decide) (hr 1 (by decide)) (hr 4 (by decide))
      (hw 1 (by decide)) (hw 4 (by decide))]
    norm_num [r, w]
  · -- ({2, 3}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {2, 3} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({2, 3}, 2) -> 3
    let r : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 2
    have hr : ∀ k ∈ ({2, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {2, 3} (by decide))
      hr (fun _ _ ↦ zero_lt_one) (card_normSpectrum_pair_img (by decide) hr (by norm_num [r]))
  · -- ({2, 4}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {2, 4} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨2, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({2, 4}, 2) -> 3
    let r : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 2
    have hr : ∀ k ∈ ({2, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {2, 4} (by decide))
      hr (fun _ _ ↦ zero_lt_one) (card_normSpectrum_pair_img (by decide) hr (by norm_num [r]))
  · -- ({3, 4}, 1) -> 3
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {3, 4} (by decide))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (card_normSpectrum_const ⟨3, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl))
  · -- ({3, 4}, 2) -> 3
    let r : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 2
    have hr : ∀ k ∈ ({3, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    exact isMaxSubsetDesignStrength_of_forall_hasMaxStrength
      (n4_universal_three_design_families {3, 4} (by decide))
      hr (fun _ _ ↦ zero_lt_one) (card_normSpectrum_pair_img (by decide) hr (by norm_num [r]))
  · -- ({1, 2, 3}, 1) -> 7
    have hG12 : 0 < polyG 4 1 2 := by decide
    have hG23 : 0 < polyG 4 2 3 := by decide
    have hG13 : polyG 4 1 3 < 0 := by decide
    obtain ⟨w, hw1, hw2, hw3, hdes⟩ :=
      (prop_HHA_card_three_R1 (r := fun _ ↦ 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) zero_lt_one rfl rfl).mpr ⟨hG12, hG23, hG13⟩
    have hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> assumption
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨fun _ ↦ 1, w, fun _ _ ↦ zero_lt_one, hw,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), hdes⟩
  · -- ({1, 2, 3}, 2) -> 7
    let r : ℕ → ℝ := fun k ↦ if k = 2 then 2 else 1
    have hr : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hR2 : ({r 1, r 2, r 3} : Finset ℝ).card = 2 := by
      have : ({r 1, r 2, r 3} : Finset ℝ) = {1, 2} := by ext x; simp [r]; tauto
      rw [this, Finset.card_pair (by norm_num)]
    obtain ⟨w, hw1, hw2, hw3, hdes⟩ :=
      (prop_HHA_card_three_R2 (n := 4) (r := r) (by decide) (by decide) (by decide) (by decide)
        (by decide) (hr 1 (by decide)) (hr 2 (by decide)) (hr 3 (by decide)) hR2).mpr
        ⟨by decide, by decide, by norm_num [r], by decide⟩
    have hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> assumption
    have hspec : (normSpectrum (hyperoctUnion 4 {1, 2, 3} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 2, 3} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]; tauto
      rw [himg, Finset.card_pair (by norm_num)]
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨r, w, hr, hw, hspec, hdes⟩
  · -- ({1, 2, 3}, 3) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 3
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 1728 else if k = 2 then 1 else 16
    have hr : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_triple_img (by decide) hr
        (by norm_num [r]) (by norm_num [r]) (by norm_num [r]), ?_⟩
      (fun _ _ hr' hw' hp' ↦ n4_triple_123_not_seven_R3 hr' hw' hp')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({1, 2, 4}, 1) -> 7
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl),
        (n4_triple_124_constWeight_hasMaxStrength_seven zero_lt_one zero_lt_one).1⟩
  · -- ({1, 2, 4}, 2) -> 7
    obtain ⟨_, hspec, _, hdes, _⟩ :=
      cor_FG_3 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨fun k ↦ if k = 2 then 2 else 1,
        fun k ↦ if k = 2 then ((1 : ℝ) ^ 6 / (2 : ℝ) ^ 6) * 1 else 1,
        fun k hk ↦ by fin_cases hk <;> norm_num, fun k hk ↦ by fin_cases hk <;> norm_num,
        hspec, hdes⟩
  · -- ({1, 2, 4}, 2) tight witness
    obtain ⟨_, hspec, _, htight⟩ :=
      cor_FG_3 zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num) zero_lt_one
    exact ⟨fun k ↦ if k = 2 then 2 else 1,
      fun k ↦ if k = 2 then ((1 : ℝ) ^ 6 / (2 : ℝ) ^ 6) * 1 else 1,
      fun k hk ↦ by fin_cases hk <;> norm_num, fun k hk ↦ by fin_cases hk <;> norm_num,
      hspec, htight⟩
  · -- ({1, 2, 4}, 3) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 3
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 81 else 1
    have hr : ∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 2, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_triple_img (by decide) hr
        (by norm_num [r]) (by norm_num [r]) (by norm_num [r]), ?_⟩
      (fun _ _ hr' hw' hp' ↦ n4_triple_124_not_seven_R3 hr' hw' hp')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({1, 3, 4}, 1) -> 5
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 5 else if k = 3 then 3 else 1
    have hw : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨fun _ ↦ 1, w, fun _ _ ↦ zero_lt_one, hw,
        card_normSpectrum_const ⟨1, by decide⟩ (by decide) zero_lt_one (fun _ _ ↦ rfl), ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_triple_134_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide)
      (fun _ _ ↦ zero_lt_one) hw, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [w]
  · -- ({1, 3, 4}, 2) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 4 then 2 else 1
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 20 else if k = 3 then 3 else 1
    have hr : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    have hspec : (normSpectrum (hyperoctUnion 4 {1, 3, 4} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 3, 4} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]
      rw [himg, Finset.card_pair (by norm_num)]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, hspec, ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_triple_134_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({1, 3, 4}, 3) -> 5
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 3 then 3 else 2
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 124 else 1
    have hr : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < r k := fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> norm_num [w]
    refine isMaxSubsetDesignStrength_five_of_not_seven (by decide) (by decide)
      ⟨r, w, hr, hw, card_normSpectrum_triple_img (by decide) hr
        (by norm_num [r]) (by norm_num [r]) (by norm_num [r]), ?_⟩
      (fun r' w' hr' hw' _ ↦ n4_triple_134_not_seven hr' hw')
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) (by decide) hr hw,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [r, w]
  · -- ({2, 3, 4}, 1) -> 3
    exact (n4_234_maxStrength 1 (by decide)).1
  · -- ({2, 3, 4}, 2) -> 3
    exact (n4_234_maxStrength 2 (by decide)).1
  · -- ({2, 3, 4}, 3) -> 3
    exact (n4_234_maxStrength 3 (by decide)).1
  · -- ({1, 2, 3, 4}, 1) -> 7
    exact n4_full_J_p1_maxStrength
  · -- ({1, 2, 3, 4}, 2) -> 7
    let r : ℕ → ℝ := fun k ↦ if k = 2 then 2 else 1
    have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k :=
      fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hspec : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]; tauto
      rw [himg, Finset.card_pair (by norm_num)]
    obtain ⟨w, hw1, hw2, hw3, hw4, hdes⟩ :=
      (n4_full_J_seven_iff_R2 (hr 1 (by decide)) (hr 2 (by decide)) (hr 3 (by decide))
        (hr 4 (by decide)) hspec).mpr ⟨by norm_num [r], by norm_num [r], by norm_num [r]⟩
    have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> assumption
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨r, w, hr, hw, hspec, hdes⟩
  · -- ({1, 2, 3, 4}, 3) -> 7
    let r : ℕ → ℝ := fun k ↦ if k = 3 then 1 else if k = 4 then 3 else 2
    have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k :=
      fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hspec : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 3 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {1, 2, 3} := by ext x; simp [r]; tauto
      rw [himg, Finset.card_insert_of_notMem (by norm_num),
        Finset.card_pair (by norm_num)]
    obtain ⟨w, hw1, hw2, hw3, hw4, hdes⟩ :=
      (n4_full_J_seven_iff_R3 (hr 1 (by decide)) (hr 2 (by decide)) (hr 3 (by decide))
        (hr 4 (by decide)) hspec).mpr
        ⟨Or.inl ⟨by norm_num [r], by norm_num [r]⟩, Or.inl (by norm_num [r])⟩
    have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k := fun k hk ↦ by fin_cases hk <;> assumption
    exact isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨r, w, hr, hw, hspec, hdes⟩
  · -- ({1, 2, 3, 4}, 4) -> 7
    let r : ℕ → ℝ := fun k ↦ if k = 1 then 2 else if k = 2 then 5 else if k = 3 then 1 else 3
    let w : ℕ → ℝ := fun k ↦
      if k = 1 then 27 else if k = 2 then 56808 / 562500 else if k = 3 then 405 / 2 else 2
    have hr : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r k :=
      fun k hk ↦ by fin_cases hk <;> norm_num [r]
    have hw : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w k :=
      fun k hk ↦ by fin_cases hk <;> norm_num [w]
    have hspec : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 4 := by
      rw [normSpectrum_hyperoctUnion (by decide) hr]
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {2, 5, 1, 3} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton, r]
      rw [himg, Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
    refine isMaxSubsetDesignStrength_seven (by decide) ⟨1, by decide⟩ (by decide)
      ⟨r, w, hr, hw, hspec, ?_⟩
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) (by decide) hr hw,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [orbitCoeffU_def, polyP_def, polyQ_def, r, w, Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    norm_num
  · -- Impossible sphere counts p = 0 or |J| < p
    intro J hJmem p t hp
    have hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ 4 := by
      intro k hk; fin_cases hJmem <;> fin_cases hk <;> decide
    have hJne : J.Nonempty := by fin_cases hJmem <;> decide
    exact not_hasSubsetDesignStrength_of_not_mem_Icc hJne hJ hp t

end Papers.arxiv_2406_04023
