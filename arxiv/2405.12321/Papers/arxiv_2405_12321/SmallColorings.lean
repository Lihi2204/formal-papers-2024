module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_12321.Defs

/-!
# Small Values and Explicit Upper Bounds for the Triangular Lattice Chromatic Number

This module establishes exact values of the triangular lattice chromatic number $f(n)$ for
$1 \le n \le 8$ and explicit upper bounds for $9 \le n \le 20$:

* **Computable bounding-subtriangle verifier**: `checkBoundingColoring` checks
  by primitive recursion that an integer-grid coloring `col : ℕ → ℕ → ℕ` uses colors `< k` on $T_n$
  and avoids monochromatic triples across every upright minimal bounding subtriangle parameter
  `(i₀, j₀, m, s)`. Its soundness theorem
  `triangularChromatic_le_of_checkBoundingColoring` yields $f(n) \le k$ from a
  single kernel reduction (`rfl`).
* **Small exact values ($1 \le n \le 4$)**: $f(1) = 1$, $f(2) = 2$, $f(3) = 2$, and the
  hexagonal-neighborhood lower bound $f(4) \ge 3$ yielding $f(4) = 3$.
* **Verified bitpacked colorings ($5 \le n \le 20$)**: explicit per-row bitpacked colorings for
  $T_8$ ($3$-coloring), $T_{11}$ ($4$-coloring), $T_{15}$ ($5$-coloring), $T_{17}$ ($6$-coloring),
  and $T_{20}$ ($7$-coloring), establishing $f(n) = 3$ for all $4 \le n \le 8$ and the twelve table
  upper bounds for $9 \le n \le 20$.

## Main declarations

* `Papers.arxiv_2405_12321.allUpTo`, `Papers.arxiv_2405_12321.checkBoundingColoring`,
  `Papers.arxiv_2405_12321.checkBoundingColoring_eq_true_iff`,
  `Papers.arxiv_2405_12321.triangularChromatic_le_of_checkBoundingColoring`
* `one_le_triangularChromatic`, `two_le_triangularChromatic`,
  `triangularChromatic_one`, `triangularChromatic_two`,
  `Papers.arxiv_2405_12321.triangularChromatic_three`
* `Papers.arxiv_2405_12321.three_le_triangularChromatic_four`,
  `three_le_triangularChromatic`, `triangularChromatic_four`
* `Papers.arxiv_2405_12321.triangularChromatic_eight_le_three`,
  `triangularChromatic_five`, `triangularChromatic_six`,
  `triangularChromatic_seven`, `triangularChromatic_eight`,
  `Papers.arxiv_2405_12321.triangularChromatic_eq_three_of_four_le_of_le_eight`
* `Papers.arxiv_2405_12321.triangularChromatic_le_four_of_le_eleven`,
  `Papers.arxiv_2405_12321.triangularChromatic_nine_le_four`,
  `Papers.arxiv_2405_12321.triangularChromatic_ten_le_four`,
  `Papers.arxiv_2405_12321.triangularChromatic_eleven_le_four`
* `Papers.arxiv_2405_12321.triangularChromatic_le_five_of_le_fifteen`,
  `Papers.arxiv_2405_12321.triangularChromatic_twelve_le_five`,
  `Papers.arxiv_2405_12321.triangularChromatic_thirteen_le_five`,
  `Papers.arxiv_2405_12321.triangularChromatic_fourteen_le_five`,
  `Papers.arxiv_2405_12321.triangularChromatic_fifteen_le_five`
* `Papers.arxiv_2405_12321.triangularChromatic_le_six_of_le_seventeen`,
  `Papers.arxiv_2405_12321.triangularChromatic_sixteen_le_six`,
  `Papers.arxiv_2405_12321.triangularChromatic_seventeen_le_six`
* `Papers.arxiv_2405_12321.triangularChromatic_le_seven_of_le_twenty`,
  `Papers.arxiv_2405_12321.triangularChromatic_eighteen_le_seven`,
  `Papers.arxiv_2405_12321.triangularChromatic_nineteen_le_seven`,
  `Papers.arxiv_2405_12321.triangularChromatic_twenty_le_seven`

## Source correspondence

* Source paper: Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble, *Problems on the
  Triangular Lattice*, `arXiv:2405.12321v1`, Section 2 (`lines 98–160`):
  - Exact values $f(1) = 1$ and $f(2) = f(3) = 2$ (`line 98`):
    `triangularChromatic_one`, `triangularChromatic_two`,
    `Papers.arxiv_2405_12321.triangularChromatic_three`.
  - Theorem 2.1 ($f(4) = 3$, `lines 100–114`):
    `Papers.arxiv_2405_12321.three_le_triangularChromatic_four`,
    `Papers.arxiv_2405_12321.triangularChromatic_four`.
  - Exact values $f(5) = f(6) = f(7) = f(8) = 3$ (`lines 116–124`):
    `triangularChromatic_five`, `triangularChromatic_six`,
    `triangularChromatic_seven`, `triangularChromatic_eight`,
    `Papers.arxiv_2405_12321.triangularChromatic_eq_three_of_four_le_of_le_eight`.
  - Upper-bound table for $9 \le n \le 20$ (`lines 151–156`):
    `Papers.arxiv_2405_12321.triangularChromatic_nine_le_four` through
    `Papers.arxiv_2405_12321.triangularChromatic_twenty_le_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2405_12321

/-! ### Computable bounding-subtriangle coloring verifier -/

/-- Bounded Boolean universal quantifier checking `p i = true` for all `i < n`. -/
def allUpTo (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => allUpTo m p && p m

/-- Base equation `allUpTo 0 p = true`. -/
theorem allUpTo_zero (p : ℕ → Bool) : allUpTo 0 p = true := rfl

/-- Step equation `allUpTo (m + 1) p = (allUpTo m p && p m)`. -/
theorem allUpTo_succ (m : ℕ) (p : ℕ → Bool) :
    allUpTo (m + 1) p = (allUpTo m p && p m) := rfl

/-- Definitional unfolding of `Combinatorics.Grid.allUpTo`. -/
theorem allUpTo_def (n : ℕ) (p : ℕ → Bool) :
    allUpTo n p = match n with
      | 0 => true
      | m + 1 => allUpTo m p && p m := by
  cases n <;> rfl

/-- Characterization of `Combinatorics.Grid.allUpTo n p = true` as universal quantification
over `i < n`. -/
@[simp, grind =] theorem allUpTo_eq_true {n : ℕ} {p : ℕ → Bool} :
    allUpTo n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero =>
    simp only [allUpTo_zero, true_iff]
    intro i hi
    omega
  | succ m ih =>
    simp only [allUpTo_succ, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hm, hpm⟩ i hi ↦ ?_, fun hall ↦ ⟨fun i hi ↦ hall i (by omega), hall m (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hm i hlt
    · exact hpm

/-- Computable Boolean verifier checking that `col : ℕ → ℕ → ℕ` uses colors strictly below `k`
on $T_n$ and assigns non-constant colors to every upright minimal bounding subtriangle triple
`{(i₀ + s, j₀), (i₀ + m - 1 - s, j₀ + s), (i₀, j₀ + m - 1 - s)}` inside $T_n$. -/
def checkBoundingColoring (n k : ℕ) (col : ℕ → ℕ → ℕ) : Bool :=
  allUpTo n (fun i ↦ allUpTo (n - i) (fun j ↦ Nat.ble (col i j + 1) k)) &&
    allUpTo n (fun i₀ ↦
      allUpTo (n - i₀) (fun j₀ ↦
        allUpTo (n - i₀ - j₀ - 1) (fun d ↦
          let m := d + 2
          allUpTo (m - 1) (fun s ↦
            let c₁ := col (i₀ + s) j₀
            let c₂ := col (i₀ + m - 1 - s) (j₀ + s)
            let c₃ := col i₀ (j₀ + m - 1 - s)
            !(c₁ == c₂ && c₂ == c₃)))))

/-- Definitional unfolding of `Combinatorics.Grid.checkBoundingColoring`. -/
theorem checkBoundingColoring_def (n k : ℕ) (col : ℕ → ℕ → ℕ) :
    checkBoundingColoring n k col =
      (allUpTo n (fun i ↦ allUpTo (n - i) (fun j ↦ Nat.ble (col i j + 1) k)) &&
        allUpTo n (fun i₀ ↦
          allUpTo (n - i₀) (fun j₀ ↦
            allUpTo (n - i₀ - j₀ - 1) (fun d ↦
              let m := d + 2
              allUpTo (m - 1) (fun s ↦
                let c₁ := col (i₀ + s) j₀
                let c₂ := col (i₀ + m - 1 - s) (j₀ + s)
                let c₃ := col i₀ (j₀ + m - 1 - s)
                !(c₁ == c₂ && c₂ == c₃)))))) := rfl

/-- Characterization of `Combinatorics.Grid.checkBoundingColoring n k col = true` as universal
bounded statements over integer coordinates and bounding parameters. -/
theorem checkBoundingColoring_eq_true_iff {n k : ℕ} {col : ℕ → ℕ → ℕ} :
    checkBoundingColoring n k col = true ↔
      (∀ i < n, ∀ j < n - i, col i j < k) ∧
      (∀ i₀ < n, ∀ j₀ < n - i₀, ∀ m, 2 ≤ m → m ≤ n - i₀ - j₀ → ∀ s < m - 1,
        ¬ (col (i₀ + s) j₀ = col (i₀ + m - 1 - s) (j₀ + s) ∧
           col (i₀ + m - 1 - s) (j₀ + s) = col i₀ (j₀ + m - 1 - s))) := by
  rw [checkBoundingColoring_def, Bool.and_eq_true, allUpTo_eq_true, allUpTo_eq_true]
  simp only [allUpTo_eq_true, Nat.ble_eq, Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨hbnd, htri⟩
    refine ⟨fun i hi j hj ↦ ?_, fun i₀ hi₀ j₀ hj₀ m hm2 hmm s hs ⟨h12, h23⟩ ↦ ?_⟩
    · have := hbnd i hi j hj
      omega
    · have hspec := htri i₀ hi₀ j₀ hj₀ (m - 2) (by omega) s (by omega)
      have hm_eq : m - 2 + 2 = m := by omega
      rw [hm_eq] at hspec
      rcases hspec with hne | hne
      · exact hne h12
      · exact hne h23
  · rintro ⟨hbnd, htri⟩
    refine ⟨fun i hi j hj ↦ ?_, fun i₀ hi₀ j₀ hj₀ d hd s hs ↦ ?_⟩
    · have := hbnd i hi j hj
      omega
    · by_cases h12 : col (i₀ + s) j₀ = col (i₀ + (d + 2) - 1 - s) (j₀ + s)
      · right
        intro h23
        exact htri i₀ hi₀ j₀ hj₀ (d + 2) (by omega) (by omega) s hs ⟨h12, h23⟩
      · left
        exact h12

/-- Soundness of `Combinatorics.Grid.checkBoundingColoring`: any coloring accepted by
`checkBoundingColoring n k col` witnesses `triangularChromatic n ≤ k`. -/
theorem triangularChromatic_le_of_checkBoundingColoring {n k : ℕ} {col : ℕ → ℕ → ℕ}
    (h : checkBoundingColoring n k col = true) : triangularChromatic n ≤ k := by
  rcases checkBoundingColoring_eq_true_iff.mp h with ⟨hbnd, htri⟩
  rw [triangularChromatic_le_iff]
  let c : EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun x ↦ let p := invTriangularPoint x; col p.1.toNat p.2.toNat
  refine ⟨c, fun x hx ↦ ?_, fun E hE ⟨v, hv⟩ ↦ ?_⟩
  · rcases mem_triangularRowLattice.mp hx with ⟨p, hp, rfl⟩
    rw [mem_triangularRowCoords] at hp
    change col (invTriangularPoint (triangularPoint p)).1.toNat
      (invTriangularPoint (triangularPoint p)).2.toNat < k
    rw [invTriangularPoint_triangularPoint]
    exact hbnd p.1.toNat (by omega) p.2.toNat (by omega)
  · rw [equilateralHyperedges_def, Finset.mem_map] at hE
    rcases hE with ⟨S, hS, rfl⟩
    obtain ⟨⟨m, s, i₀_int, j₀_int⟩, ⟨hx_bnd, hbx⟩, _⟩ :=
      mem_equilateralCoordsHyperedges_iff_existsUnique_bounding.mp hS
    dsimp only at hx_bnd hbx
    let i₀ : ℕ := i₀_int.toNat
    let j₀ : ℕ := j₀_int.toNat
    have hi₀_cast : (i₀ : ℤ) = i₀_int := by omega
    have hj₀_cast : (j₀ : ℤ) = j₀_int := by omega
    let p₁ : ℤ × ℤ := ((i₀ + s : ℕ), (j₀ : ℕ))
    let p₂ : ℤ × ℤ := ((i₀ + m - 1 - s : ℕ), (j₀ + s : ℕ))
    let p₃ : ℤ × ℤ := ((i₀ : ℕ), (j₀ + m - 1 - s : ℕ))
    have hp₁ : p₁ ∈ S := by
      rw [← hbx, boundingEquilateralCoords_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp only [p₁]
      exact Or.inl (Prod.ext (by omega) (by omega))
    have hp₂ : p₂ ∈ S := by
      rw [← hbx, boundingEquilateralCoords_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp only [p₂]
      exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
    have hp₃ : p₃ ∈ S := by
      rw [← hbx, boundingEquilateralCoords_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp only [p₃]
      exact Or.inr (Or.inr (Prod.ext (by omega) (by omega)))
    have hc₁ : col (i₀ + s) j₀ = v := by
      have hv1 := hv (triangularPoint p₁) (Finset.mem_map_of_mem _ hp₁)
      simpa only [c, p₁, invTriangularPoint_triangularPoint, Int.toNat_natCast] using hv1
    have hc₂ : col (i₀ + m - 1 - s) (j₀ + s) = v := by
      have hv2 := hv (triangularPoint p₂) (Finset.mem_map_of_mem _ hp₂)
      simpa only [c, p₂, invTriangularPoint_triangularPoint, Int.toNat_natCast] using hv2
    have hc₃ : col i₀ (j₀ + m - 1 - s) = v := by
      have hv3 := hv (triangularPoint p₃) (Finset.mem_map_of_mem _ hp₃)
      simpa only [c, p₃, invTriangularPoint_triangularPoint, Int.toNat_natCast] using hv3
    exact htri i₀ (by omega) j₀ (by omega) m (by omega) (by omega) s (by omega)
      ⟨hc₁.trans hc₂.symm, hc₂.trans hc₃.symm⟩

/-! ### Exact values for $1 \le n \le 4$ -/

/-- For every $n \ge 1$, the $n$-row triangular lattice $T_n$ is nonempty, so $f(n) \ge 1$. -/
theorem one_le_triangularChromatic {n : ℕ} (hn : 1 ≤ n) : 1 ≤ triangularChromatic n := by
  by_contra hlt
  have hle : triangularChromatic n ≤ 0 := by omega
  rcases triangularChromatic_le_iff.mp hle with ⟨c, hlt0, _⟩
  have hmem : triangularPoint (0, 0) ∈ triangularRowLattice n :=
    mem_triangularRowLattice.mpr ⟨(0, 0), mem_triangularRowCoords.mpr (by omega), rfl⟩
  have h0 := hlt0 _ hmem
  omega

/-- For every $n \ge 2$, $T_n$ contains the equilateral triple $\{(0,0), (1,0), (0,1)\}$, so
$f(n) \ge 2$. -/
theorem two_le_triangularChromatic {n : ℕ} (hn : 2 ≤ n) : 2 ≤ triangularChromatic n := by
  by_contra hlt
  have hle : triangularChromatic n ≤ 1 := by omega
  rcases triangularChromatic_le_iff.mp hle with ⟨c, hlt1, hc⟩
  have hcol := isProperCoordsColoring_comp_triangularPoint.mpr hc
  have h00 : (0, 0) ∈ triangularRowCoords n := mem_triangularRowCoords.mpr (by omega)
  have h10 : (1, 0) ∈ triangularRowCoords n := mem_triangularRowCoords.mpr (by omega)
  have h01 : (0, 1) ∈ triangularRowCoords n := mem_triangularRowCoords.mpr (by omega)
  have hrot : latticeRotCCW (0, 0) (1, 0) = (0, 1) := Prod.ext (by simp) (by simp)
  have c00 : c (triangularPoint (0, 0)) < 1 :=
    hlt1 _ (mem_triangularRowLattice.mpr ⟨(0, 0), h00, rfl⟩)
  have c10 : c (triangularPoint (1, 0)) < 1 :=
    hlt1 _ (mem_triangularRowLattice.mpr ⟨(1, 0), h10, rfl⟩)
  have c01 : c (triangularPoint (0, 1)) < 1 :=
    hlt1 _ (mem_triangularRowLattice.mpr ⟨(0, 1), h01, rfl⟩)
  exact hcol (0, 0) h00 (1, 0) h10 (by decide) (hrot ▸ h01)
    ⟨by change c (triangularPoint (0, 0)) = c (triangularPoint (1, 0)); omega,
     by change c (triangularPoint (1, 0)) = c (triangularPoint (latticeRotCCW (0, 0) (1, 0)))
        rw [hrot]; omega⟩

/-- Exact chromatic number $f(1) = 1$ for $T_1$. -/
theorem triangularChromatic_one : triangularChromatic 1 = 1 :=
  le_antisymm (triangularChromatic_le_self 1) (one_le_triangularChromatic (le_refl 1))

/-- Exact chromatic number $f(2) = 2$ for $T_2$. -/
theorem triangularChromatic_two : triangularChromatic 2 = 2 :=
  le_antisymm (triangularChromatic_le_self 2) (two_le_triangularChromatic (le_refl 2))

/-- Exact chromatic number $f(3) = 2$ for $T_3$. -/
theorem triangularChromatic_three : triangularChromatic 3 = 2 := by
  have hle : triangularChromatic 3 ≤ 2 :=
    triangularChromatic_le_of_checkBoundingColoring
      (col := fun i j ↦ if (i + 2 * j) % 3 = 2 then 1 else 0) rfl
  exact le_antisymm hle (two_le_triangularChromatic (by omega))

private lemma two_color_triple_contra {col : ℤ × ℤ → ℕ} (hcol : IsProperCoordsColoring 4 col)
    {p q r : ℤ × ℤ} (hp : p ∈ triangularRowCoords 4) (hq : q ∈ triangularRowCoords 4)
    (hpq : p ≠ q) (hrot : latticeRotCCW p q = r) (hr : r ∈ triangularRowCoords 4)
    (h1 : col p = col q) (h2 : col q = col r) : False :=
  hcol p hp q hq hpq (hrot ▸ hr) ⟨h1, hrot ▸ h2⟩

private lemma not_both_same_color_four {col : ℤ × ℤ → ℕ} (hcol : IsProperCoordsColoring 4 col)
    {x p q : ℤ × ℤ} (hx : x ∈ triangularRowCoords 4) (hp : p ∈ triangularRowCoords 4)
    (hxp : x ≠ p) (hrot : latticeRotCCW x p = q) (hq : q ∈ triangularRowCoords 4) :
    ¬ (col p = col x ∧ col q = col x) :=
  fun ⟨hp_eq, hq_eq⟩ ↦ two_color_triple_contra hcol hx hp hxp hrot hq hp_eq.symm
    (hp_eq.trans hq_eq.symm)

private lemma exists_same_color_of_triple_four {col : ℤ × ℤ → ℕ}
    (hcol : IsProperCoordsColoring 4 col)
    (hbnd : ∀ z, z ∈ triangularRowCoords 4 → col z < 2)
    {x p q r : ℤ × ℤ} (hx : x ∈ triangularRowCoords 4) (hp : p ∈ triangularRowCoords 4)
    (hq : q ∈ triangularRowCoords 4) (hpq : p ≠ q) (hrot : latticeRotCCW p q = r)
    (hr : r ∈ triangularRowCoords 4) :
    col p = col x ∨ col q = col x ∨ col r = col x := by
  by_contra hnone
  have hx2 := hbnd x hx
  have hp2 := hbnd p hp
  have hq2 := hbnd q hq
  have hr2 := hbnd r hr
  have h1 : col p = col q := by omega
  have h2 : col q = col r := by omega
  exact two_color_triple_contra hcol hp hq hpq hrot hr h1 h2

private lemma apex_contra_four {col : ℤ × ℤ → ℕ} (hcol : IsProperCoordsColoring 4 col)
    (hbnd : ∀ z, z ∈ triangularRowCoords 4 → col z < 2)
    {x a₁ a₂ b₁ b₂ y : ℤ × ℤ} (hx : x ∈ triangularRowCoords 4)
    (ha₁ : a₁ ∈ triangularRowCoords 4) (ha₂ : a₂ ∈ triangularRowCoords 4)
    (ha_ne : a₁ ≠ a₂) (hrot_a : latticeRotCCW a₁ a₂ = y)
    (hb₁ : b₁ ∈ triangularRowCoords 4) (hb₂ : b₂ ∈ triangularRowCoords 4)
    (hb_ne : b₁ ≠ b₂) (hrot_b : latticeRotCCW b₁ b₂ = y)
    (hy : y ∈ triangularRowCoords 4)
    (hca₁ : col a₁ = col x) (hca₂ : col a₂ = col x)
    (hcb₁ : col b₁ ≠ col x) (hcb₂ : col b₂ ≠ col x) : False := by
  have hy_ne : col y ≠ col x := fun hy_eq ↦
    two_color_triple_contra hcol ha₁ ha₂ ha_ne hrot_a hy
      (hca₁.trans hca₂.symm) (hca₂.trans hy_eq.symm)
  have hx2 := hbnd x hx
  have hb12 := hbnd b₁ hb₁
  have hb22 := hbnd b₂ hb₂
  have hy2 := hbnd y hy
  exact two_color_triple_contra hcol hb₁ hb₂ hb_ne hrot_b hy (by omega) (by omega)

/-- Lower bound $3 \le f(4)$ proved from the central-hexagon and corner-apex obstruction in
$T_4$. -/
theorem three_le_triangularChromatic_four : 3 ≤ triangularChromatic 4 := by
  by_contra hlt
  have hle : triangularChromatic 4 ≤ 2 := by omega
  rcases triangularChromatic_le_iff.mp hle with ⟨c, hlt2, hc⟩
  let col : ℤ × ℤ → ℕ := c ∘ triangularPoint
  have hcol : IsProperCoordsColoring 4 col := isProperCoordsColoring_comp_triangularPoint.mpr hc
  have hbnd : ∀ z, z ∈ triangularRowCoords 4 → col z < 2 := fun z hz ↦
    hlt2 _ (mem_triangularRowLattice.mpr ⟨z, hz, rfl⟩)
  let x : ℤ × ℤ := (1, 1)
  let v₀ : ℤ × ℤ := (1, 0)
  let v₁ : ℤ × ℤ := (2, 0)
  let v₂ : ℤ × ℤ := (2, 1)
  let v₃ : ℤ × ℤ := (1, 2)
  let v₄ : ℤ × ℤ := (0, 2)
  let v₅ : ℤ × ℤ := (0, 1)
  let y₀ : ℤ × ℤ := (3, 0)
  let y₁ : ℤ × ℤ := (0, 0)
  let y₂ : ℤ × ℤ := (0, 3)
  have hx : x ∈ triangularRowCoords 4 := by simp [x]
  have hv₀ : v₀ ∈ triangularRowCoords 4 := by simp [v₀]
  have hv₁ : v₁ ∈ triangularRowCoords 4 := by simp [v₁]
  have hv₂ : v₂ ∈ triangularRowCoords 4 := by simp [v₂]
  have hv₃ : v₃ ∈ triangularRowCoords 4 := by simp [v₃]
  have hv₄ : v₄ ∈ triangularRowCoords 4 := by simp [v₄]
  have hv₅ : v₅ ∈ triangularRowCoords 4 := by simp [v₅]
  have hy₀ : y₀ ∈ triangularRowCoords 4 := by simp [y₀]
  have hy₁ : y₁ ∈ triangularRowCoords 4 := by simp [y₁]
  have hy₂ : y₂ ∈ triangularRowCoords 4 := by simp [y₂]
  have h01 := not_both_same_color_four hcol hx hv₀ (by decide) (by decide) hv₁
  have h12 := not_both_same_color_four hcol hx hv₁ (by decide) (by decide) hv₂
  have h23 := not_both_same_color_four hcol hx hv₂ (by decide) (by decide) hv₃
  have h34 := not_both_same_color_four hcol hx hv₃ (by decide) (by decide) hv₄
  have h45 := not_both_same_color_four hcol hx hv₄ (by decide) (by decide) hv₅
  have h50 := not_both_same_color_four hcol hx hv₅ (by decide) (by decide) hv₀
  have heven := exists_same_color_of_triple_four hcol hbnd hx hv₀ hv₂ (by decide) (by decide) hv₄
  have hodd := exists_same_color_of_triple_four hcol hbnd hx hv₁ hv₃ (by decide) (by decide) hv₅
  rcases heven with h0 | h2 | h4 <;> rcases hodd with h1 | h3 | h5
  · exact h01 ⟨h0, h1⟩
  · exact apex_contra_four hcol hbnd hx hv₃ hv₀ (by decide) (by decide) hv₂ hv₁
      (by decide) (by decide) hy₀ h3 h0 (fun h ↦ h23 ⟨h, h3⟩) (fun h ↦ h01 ⟨h0, h⟩)
  · exact h50 ⟨h5, h0⟩
  · exact h12 ⟨h1, h2⟩
  · exact h23 ⟨h2, h3⟩
  · exact apex_contra_four hcol hbnd hx hv₅ hv₂ (by decide) (by decide) hv₄ hv₃
      (by decide) (by decide) hy₂ h5 h2 (fun h ↦ h45 ⟨h, h5⟩) (fun h ↦ h23 ⟨h2, h⟩)
  · exact apex_contra_four hcol hbnd hx hv₁ hv₄ (by decide) (by decide) hv₀ hv₅
      (by decide) (by decide) hy₁ h1 h4 (fun h ↦ h01 ⟨h, h1⟩) (fun h ↦ h45 ⟨h4, h⟩)
  · exact h34 ⟨h3, h4⟩
  · exact h45 ⟨h4, h5⟩

/-- Lower bound $3 \le f(n)$ for every $n \ge 4$. -/
theorem three_le_triangularChromatic {n : ℕ} (hn : 4 ≤ n) : 3 ≤ triangularChromatic n :=
  three_le_triangularChromatic_four.trans (triangularChromatic_mono hn)

/-! ### Verified bitpacked colorings for $n \le 20$ -/

private def packedRowColor (masks : List ℕ) (i j : ℕ) : ℕ :=
  match masks.drop i with
  | [] => 0
  | m :: _ => (m >>> (3 * j)) &&& 7

private def coloringEight (i j : ℕ) : ℕ :=
  packedRowColor [0x11248, 0x91481, 0x1410, 0x242, 0x2, 0x4a, 0x12, 0x1] i j

private def coloringEleven (i j : ℕ) : ℕ :=
  packedRowColor
    [0x190114d8, 0x32824d0, 0x34412d0, 0x68165b, 0xd20c0, 0x1b0c1, 0x26c9, 0x48a, 0x8, 0x1, 0x1]
    i j

private def coloringFifteen (i j : ℕ) : ℕ :=
  packedRowColor
    [0x236ca4094e0, 0x190848cc8c4, 0x11120c0111, 0x85b6e1611, 0x8a1218c2,
     0xc892711, 0x12082c2, 0x51298, 0x12341a, 0x1381a, 0x3819, 0x809, 0xc, 0x14, 0x3]
    i j

private def coloringSeventeen (i j : ℕ) : ℕ :=
  packedRowColor
    [0x832d69d8e1, 0x4ea16ca686e0, 0xcd0cc4ea091, 0x12721721325, 0x50152e9408,
     0xa504d3aa9, 0x518a44c1, 0x180c04c1, 0x23126e8, 0xe1201, 0x16182a, 0x1b815,
     0x535a, 0x94a, 0xa4, 0x15, 0x0]
    i j

private def coloringTwenty (i j : ℕ) : ℕ :=
  packedRowColor
    [0x803cb189a05d503, 0xa3c31bb5634a64, 0x4a44700298b05, 0x2ca2942da8a75, 0x9954db565712,
     0x3336832e8de, 0x359352118b1, 0x5895cf1982, 0x4cd0b1ce1, 0x1280a32ca, 0xb8b041a,
     0x126c281, 0xb20c98, 0xee080, 0x2bc5b, 0x3ab6, 0xa31, 0x4b, 0x15, 0x3]
    i j

/-- Upper bound $f(8) \le 3$ witnessed by a verified $3$-coloring of $T_8$. -/
theorem triangularChromatic_eight_le_three : triangularChromatic 8 ≤ 3 :=
  triangularChromatic_le_of_checkBoundingColoring (col := coloringEight) rfl

/-- Exact chromatic number $f(n) = 3$ for every $4 \le n \le 8$. -/
theorem triangularChromatic_eq_three_of_four_le_of_le_eight {n : ℕ} (h4 : 4 ≤ n) (h8 : n ≤ 8) :
    triangularChromatic n = 3 :=
  le_antisymm ((triangularChromatic_mono h8).trans triangularChromatic_eight_le_three)
    (three_le_triangularChromatic h4)

/-- Exact chromatic number $f(4) = 3$ for $T_4$. -/
theorem triangularChromatic_four : triangularChromatic 4 = 3 :=
  triangularChromatic_eq_three_of_four_le_of_le_eight (by omega) (by omega)

/-- Exact chromatic number $f(5) = 3$ for $T_5$. -/
theorem triangularChromatic_five : triangularChromatic 5 = 3 :=
  triangularChromatic_eq_three_of_four_le_of_le_eight (by omega) (by omega)

/-- Exact chromatic number $f(6) = 3$ for $T_6$. -/
theorem triangularChromatic_six : triangularChromatic 6 = 3 :=
  triangularChromatic_eq_three_of_four_le_of_le_eight (by omega) (by omega)

/-- Exact chromatic number $f(7) = 3$ for $T_7$. -/
theorem triangularChromatic_seven : triangularChromatic 7 = 3 :=
  triangularChromatic_eq_three_of_four_le_of_le_eight (by omega) (by omega)

/-- Exact chromatic number $f(8) = 3$ for $T_8$. -/
theorem triangularChromatic_eight : triangularChromatic 8 = 3 :=
  triangularChromatic_eq_three_of_four_le_of_le_eight (by omega) (by omega)

/-- Upper bound $f(n) \le 4$ for every $n \le 11$. -/
theorem triangularChromatic_le_four_of_le_eleven {n : ℕ} (hn : n ≤ 11) :
    triangularChromatic n ≤ 4 :=
  (triangularChromatic_mono hn).trans
    (triangularChromatic_le_of_checkBoundingColoring (col := coloringEleven) rfl)

/-- Upper bound $f(9) \le 4$ for $T_9$. -/
theorem triangularChromatic_nine_le_four : triangularChromatic 9 ≤ 4 :=
  triangularChromatic_le_four_of_le_eleven (by omega)

/-- Upper bound $f(10) \le 4$ for $T_{10}$. -/
theorem triangularChromatic_ten_le_four : triangularChromatic 10 ≤ 4 :=
  triangularChromatic_le_four_of_le_eleven (by omega)

/-- Upper bound $f(11) \le 4$ for $T_{11}$. -/
theorem triangularChromatic_eleven_le_four : triangularChromatic 11 ≤ 4 :=
  triangularChromatic_le_four_of_le_eleven (by omega)

/-- Upper bound $f(n) \le 5$ for every $n \le 15$. -/
theorem triangularChromatic_le_five_of_le_fifteen {n : ℕ} (hn : n ≤ 15) :
    triangularChromatic n ≤ 5 :=
  (triangularChromatic_mono hn).trans
    (triangularChromatic_le_of_checkBoundingColoring (col := coloringFifteen) rfl)

/-- Upper bound $f(12) \le 5$ for $T_{12}$. -/
theorem triangularChromatic_twelve_le_five : triangularChromatic 12 ≤ 5 :=
  triangularChromatic_le_five_of_le_fifteen (by omega)

/-- Upper bound $f(13) \le 5$ for $T_{13}$. -/
theorem triangularChromatic_thirteen_le_five : triangularChromatic 13 ≤ 5 :=
  triangularChromatic_le_five_of_le_fifteen (by omega)

/-- Upper bound $f(14) \le 5$ for $T_{14}$. -/
theorem triangularChromatic_fourteen_le_five : triangularChromatic 14 ≤ 5 :=
  triangularChromatic_le_five_of_le_fifteen (by omega)

/-- Upper bound $f(15) \le 5$ for $T_{15}$. -/
theorem triangularChromatic_fifteen_le_five : triangularChromatic 15 ≤ 5 :=
  triangularChromatic_le_five_of_le_fifteen (by omega)

/-- Upper bound $f(n) \le 6$ for every $n \le 17$. -/
theorem triangularChromatic_le_six_of_le_seventeen {n : ℕ} (hn : n ≤ 17) :
    triangularChromatic n ≤ 6 :=
  (triangularChromatic_mono hn).trans
    (triangularChromatic_le_of_checkBoundingColoring (col := coloringSeventeen) rfl)

/-- Upper bound $f(16) \le 6$ for $T_{16}$. -/
theorem triangularChromatic_sixteen_le_six : triangularChromatic 16 ≤ 6 :=
  triangularChromatic_le_six_of_le_seventeen (by omega)

/-- Upper bound $f(17) \le 6$ for $T_{17}$. -/
theorem triangularChromatic_seventeen_le_six : triangularChromatic 17 ≤ 6 :=
  triangularChromatic_le_six_of_le_seventeen (by omega)

/-- Upper bound $f(n) \le 7$ for every $n \le 20$. -/
theorem triangularChromatic_le_seven_of_le_twenty {n : ℕ} (hn : n ≤ 20) :
    triangularChromatic n ≤ 7 :=
  (triangularChromatic_mono hn).trans
    (triangularChromatic_le_of_checkBoundingColoring (col := coloringTwenty) rfl)

/-- Upper bound $f(18) \le 7$ for $T_{18}$. -/
theorem triangularChromatic_eighteen_le_seven : triangularChromatic 18 ≤ 7 :=
  triangularChromatic_le_seven_of_le_twenty (by omega)

/-- Upper bound $f(19) \le 7$ for $T_{19}$. -/
theorem triangularChromatic_nineteen_le_seven : triangularChromatic 19 ≤ 7 :=
  triangularChromatic_le_seven_of_le_twenty (by omega)

/-- Upper bound $f(20) \le 7$ for $T_{20}$. -/
theorem triangularChromatic_twenty_le_seven : triangularChromatic 20 ≤ 7 :=
  triangularChromatic_le_seven_of_le_twenty (by omega)

end Papers.arxiv_2405_12321
