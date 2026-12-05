module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Papers.arxiv_2405_12321.Defs

import Papers.arxiv_2405_12321.SeparationRegions

/-!
# Asymptotic Bounds for Equilateral-Triangle-Free Colorings of Triangular Lattices

This module formalizes the asymptotic analysis of the chromatic number $f(n)$ of the $n$-row
triangular lattice $T_n$ and the chromatic number $g(n)$ of the infinite $n$-row horizontal stripe
$S_n$, following Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble,
*Problems on the Triangular Lattice* (`arXiv:2405.12321v1`, Section 2):

* **Unboundedness of $f(n)$ via van der Waerden's theorem**: applying `Nat.vanDerWaerden` to the
  bottom row of $T_N$ forces a monochromatic arithmetic progression of length $n_0 + 1$, whose
  upper triangular shadow embeds $T_{n_0}$ and yields $f(W(r, n_0 + 1)) \ge r + 1$ whenever
  $f(n_0) \ge r$, implying $\lim_{n \to \infty} f(n) = \infty$.
* **Middle-column and $60^\circ$ line-pair bound**: partitioning $T_n$ across its middle vertical
  line $2i + j = n - 1$ and pairing $60^\circ$ lines gives $f(n) \le \lfloor n / 2 \rfloor + 1$.
* **Stripe-to-triangle bound $g(n) \le 2 f(n)$ and $g(6) \le 4$**: alternating upright and inverted
  copies of $T_n$ inside $S_n$ give $g(n) \le 2 f(n)$, while an explicit period-$4$ coloring on
  $S_6$ yields $g(6) \le 4$.
* **General stripe gluing and exact asymptotic limit $\lim_{n \to \infty} f(n) / n \le 1 / 3$**:
  combining $8k + 1$ middle columns with $k$-row stripe bands separated by the planar stripe
  separation theorem gives $f(n) \le (8k + 1) + (\lfloor n / (2k) \rfloor + 1)\, g(k)$, proving
  that $f(n) / n$ converges to $\inf_{k \ge 1} f(k) / k \le g(k) / (2k) \le 1 / 3$.

## Main declarations

* `Papers.arxiv_2405_12321.one_le_triangularChromatic_of_pos`,
  `Papers.arxiv_2405_12321.one_le_stripeChromatic_of_pos`: positivity for nonempty $T_n$ and $S_n$.
* `Papers.arxiv_2405_12321.succ_le_triangularChromatic_vanDerWaerden`,
  `Papers.arxiv_2405_12321.exists_le_triangularChromatic`,
  `Papers.arxiv_2405_12321.tendsto_triangularChromatic_atTop`,
  `tendsto_coe_triangularChromatic_atTop`: Ramsey step and divergence of $f(n)$
  to $\infty$.
* `Papers.arxiv_2405_12321.triangularChromatic_le_div_two_add_one`: upper bound
  $f(n) \le \lfloor n / 2 \rfloor + 1$.
* `Papers.arxiv_2405_12321.stripeChromatic_le_two_mul_triangularChromatic`,
  `Papers.arxiv_2405_12321.stripeChromatic_six_le_four`: stripe bounds $g(n) \le 2 f(n)$ and
  $g(6) \le 4$.
* `Papers.arxiv_2405_12321.triangularChromatic_le_stripeGluing`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_def`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_triangularChromatic_div`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_stripeChromatic_div`,
  `Papers.arxiv_2405_12321.tendsto_triangularChromatic_div`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_one_third`,
  `exists_tendsto_triangularChromatic_div_le_one_third`: stripe-gluing bound,
  convergence of $f(n) / n$, and the asymptotic upper bound $1 / 3$.

## Source correspondence

* Section 2 (`\label{lowerbound}`, lines 163–171):
  `Papers.arxiv_2405_12321.succ_le_triangularChromatic_vanDerWaerden`,
  `Papers.arxiv_2405_12321.tendsto_triangularChromatic_atTop`,
  `Papers.arxiv_2405_12321.tendsto_coe_triangularChromatic_atTop`.
* Section 2 (line 173): `Papers.arxiv_2405_12321.triangularChromatic_le_div_two_add_one`.
* Section 2 (lines 185–223): `stripeChromatic_le_two_mul_triangularChromatic`,
  `Papers.arxiv_2405_12321.stripeChromatic_six_le_four`.
* Section 2 (`\label{existenceofd}`, lines 226–301):
  `Papers.arxiv_2405_12321.triangularChromatic_le_stripeGluing`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_stripeChromatic_div`,
  `Papers.arxiv_2405_12321.tendsto_triangularChromatic_div`,
  `Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_one_third`,
  `Papers.arxiv_2405_12321.exists_tendsto_triangularChromatic_div_le_one_third`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2405_12321

/-! ### Positivity and van der Waerden divergence of $f(n)$ -/

/-- For every $n \ge 1$, $T_n$ is nonempty and therefore requires at least one color:
$1 \le f(n)$. -/
theorem one_le_triangularChromatic_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ triangularChromatic n := by
  by_contra! hlt
  have hzero : triangularChromatic n ≤ 0 := (Nat.lt_one_iff.mp hlt).le
  obtain ⟨c, hlt0, _⟩ := triangularChromatic_le_iff.mp hzero
  have hmem : triangularPoint (0, 0) ∈ triangularRowLattice n :=
    mem_triangularRowLattice.mpr
      ⟨(0, 0), mem_triangularRowCoords.mpr ⟨le_rfl, le_rfl, by omega⟩, rfl⟩
  exact Nat.not_lt_zero _ (hlt0 _ hmem)

/-- For every $n \ge 1$, $S_n$ is nonempty and therefore requires at least one color:
$1 \le g(n)$. -/
theorem one_le_stripeChromatic_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ stripeChromatic n := by
  by_contra! hlt
  have hzero : stripeChromatic n ≤ 0 := (Nat.lt_one_iff.mp hlt).le
  obtain ⟨c, hlt0, _⟩ := stripeChromatic_le_iff.mp hzero
  have hmem : triangularPoint (0, 0) ∈ triangularStripe n :=
    triangularPoint_mem_triangularStripe.mpr ⟨le_rfl, by omega⟩
  exact Nat.not_lt_zero _ (hlt0 _ hmem)

/-- Van der Waerden Ramsey step for $f(n)$: whenever $r \ge 1$, $n_0 \ge 1$, and $f(n_0) \ge r$,
coloring $T_{W(r, n_0 + 1)}$ with $r$ colors yields a monochromatic arithmetic progression of length
$n_0 + 1$ in the bottom row whose upper shadow embeds $T_{n_0}$ in at most $r - 1$ colors, forcing
$f(W(r, n_0 + 1)) \ge r + 1$. -/
theorem succ_le_triangularChromatic_vanDerWaerden {r n₀ : ℕ} (hr : 1 ≤ r) (hn₀ : 1 ≤ n₀)
    (h : r ≤ triangularChromatic n₀) :
    r + 1 ≤ triangularChromatic (Nat.vanDerWaerden r (n₀ + 1)) := by
  set N : ℕ := Nat.vanDerWaerden r (n₀ + 1)
  by_contra! hlt
  have hle : triangularChromatic N ≤ r := Nat.lt_succ_iff.mp hlt
  obtain ⟨cR, hcR⟩ := (triangularChromatic_le_iff_fin (Or.inr hr)).mp hle
  let c : ℤ × ℤ → Fin r := cR ∘ triangularPoint
  have hc : IsProperCoordsColoring N c := isProperCoordsColoring_comp_triangularPoint.mpr hcR
  let cBottom : Fin N → Fin r := fun u ↦ c ((u.1 : ℤ), 0)
  obtain ⟨col, a, d, hd, hltN, hprog⟩ := Nat.hasMonoArithProg_iff_forall_lt.mp
    (Nat.isArithProgRamsey_vanDerWaerden r (n₀ + 1) cBottom)
  let φ : ℤ × ℤ → ℤ × ℤ := fun q ↦ ((a : ℤ) + q.1 * (d : ℤ), (q.2 + 1) * (d : ℤ))
  have hφ_mem : ∀ q ∈ triangularRowCoords n₀, φ q ∈ triangularRowCoords N := by
    intro q hq
    rw [mem_triangularRowCoords] at hq ⊢
    have hu : (q.1 + q.2 + 1).toNat < n₀ + 1 := by omega
    have hN : a + (q.1 + q.2 + 1).toNat * d < N := hltN _ hu
    have hcast : (((q.1 + q.2 + 1).toNat : ℕ) : ℤ) = q.1 + q.2 + 1 := by omega
    refine ⟨add_nonneg (Nat.cast_nonneg _) (mul_nonneg hq.1 (Nat.cast_nonneg _)),
      mul_nonneg (by omega) (Nat.cast_nonneg _), ?_⟩
    dsimp only [φ]
    have hsum : ((a : ℤ) + q.1 * (d : ℤ)) + (q.2 + 1) * (d : ℤ) =
        (a : ℤ) + ((q.1 + q.2 + 1).toNat : ℤ) * (d : ℤ) := by
      rw [hcast]; ring
    rw [hsum]
    exact_mod_cast hN
  have hφ_ne_col : ∀ q ∈ triangularRowCoords n₀, c (φ q) ≠ col := by
    intro q hq
    rw [mem_triangularRowCoords] at hq
    let u₁ : ℕ := q.1.toNat
    let u₂ : ℕ := (q.1 + q.2 + 1).toNat
    have hu₁ : u₁ < n₀ + 1 := by omega
    have hu₂ : u₂ < n₀ + 1 := by omega
    let p₁ : ℤ × ℤ := (((a + u₁ * d : ℕ) : ℤ), 0)
    let p₂ : ℤ × ℤ := (((a + u₂ * d : ℕ) : ℤ), 0)
    have hp₁_mem : p₁ ∈ triangularRowCoords N := by
      rw [mem_triangularRowCoords]
      refine ⟨Nat.cast_nonneg _, le_rfl, ?_⟩
      dsimp only [p₁]; rw [add_zero]; exact_mod_cast hltN u₁ hu₁
    have hp₂_mem : p₂ ∈ triangularRowCoords N := by
      rw [mem_triangularRowCoords]
      refine ⟨Nat.cast_nonneg _, le_rfl, ?_⟩
      dsimp only [p₂]; rw [add_zero]; exact_mod_cast hltN u₂ hu₂
    have hp₁₂ : p₁ ≠ p₂ := by
      intro heq
      have hfst := congrArg Prod.fst heq
      dsimp only [p₁, p₂] at hfst
      have hmul : u₁ * d = u₂ * d := by omega
      have hlt_u : u₁ < u₂ := by omega
      exact (Nat.mul_lt_mul_of_pos_right hlt_u hd).ne hmul
    have hrot : latticeRotCCW p₁ p₂ = φ q := by
      ext
      · simp only [latticeRotCCW_fst, p₁, p₂, φ]
        push_cast
        rw [show (u₁ : ℤ) = q.1 by omega]
        ring
      · simp only [latticeRotCCW_snd, p₁, p₂, φ]
        push_cast
        rw [show (u₁ : ℤ) = q.1 by omega, show (u₂ : ℤ) = q.1 + q.2 + 1 by omega]
        ring
    have hc₁ : c p₁ = col := by simpa [cBottom, p₁] using hprog u₁ hu₁
    have hc₂ : c p₂ = col := by simpa [cBottom, p₂] using hprog u₂ hu₂
    have hnot := hc p₁ hp₁_mem p₂ hp₂_mem hp₁₂ (hrot ▸ hφ_mem q (mem_triangularRowCoords.mpr hq))
    intro hcol
    exact hnot ⟨hc₁.trans hc₂.symm, hc₂.trans (hrot ▸ hcol).symm⟩
  have hφ_rot : ∀ q₁ q₂, φ (latticeRotCCW q₁ q₂) = latticeRotCCW (φ q₁) (φ q₂) := by
    intro q₁ q₂
    ext
    · simp only [φ, latticeRotCCW_fst]; ring
    · simp only [φ, latticeRotCCW_snd]; ring
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [φ] at h1 h2
    have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    have hfst : q₁.1 = q₂.1 := mul_right_cancel₀ hdZ (by omega)
    have hsnd : q₁.2 + 1 = q₂.2 + 1 := mul_right_cancel₀ hdZ (by omega)
    exact Prod.ext hfst (by omega)
  let c' : ℤ × ℤ → ℕ := fun q ↦
    if (c (φ q)).1 < col.1 then (c (φ q)).1 else (c (φ q)).1 - 1
  have hc'_lt : ∀ x ∈ triangularRowLattice n₀, (c' ∘ invTriangularPoint) x < r - 1 := by
    intro x hx
    rcases mem_triangularRowLattice.mp hx with ⟨q, hq, rfl⟩
    simp only [Function.comp_apply, invTriangularPoint_triangularPoint, c']
    have hne : (c (φ q)).1 ≠ col.1 := fun heq ↦ hφ_ne_col q hq (Fin.ext heq)
    have hlt1 := (c (φ q)).2
    have hlt2 := col.2
    split_ifs <;> omega
  have hc'_prop : IsProperCoordsColoring n₀ c' := by
    intro q₁ hq₁ q₂ hq₂ hq₁₂ hrot_mem ⟨hc1, hc2⟩
    have hne1 : (c (φ q₁)).1 ≠ col.1 := fun heq ↦ hφ_ne_col q₁ hq₁ (Fin.ext heq)
    have hne2 : (c (φ q₂)).1 ≠ col.1 := fun heq ↦ hφ_ne_col q₂ hq₂ (Fin.ext heq)
    have hne3 : (c (φ (latticeRotCCW q₁ q₂))).1 ≠ col.1 :=
      fun heq ↦ hφ_ne_col (latticeRotCCW q₁ q₂) hrot_mem (Fin.ext heq)
    have heq12 : c (φ q₁) = c (φ q₂) :=
      Fin.ext (by dsimp only [c'] at hc1; split_ifs at hc1 <;> omega)
    have heq23 : c (φ q₂) = c (latticeRotCCW (φ q₁) (φ q₂)) := by
      rw [← hφ_rot]
      exact Fin.ext (by dsimp only [c'] at hc2; split_ifs at hc2 <;> omega)
    exact hc (φ q₁) (hφ_mem q₁ hq₁) (φ q₂) (hφ_mem q₂ hq₂) (hφ_inj.ne hq₁₂)
      (hφ_rot q₁ q₂ ▸ hφ_mem (latticeRotCCW q₁ q₂) hrot_mem) ⟨heq12, heq23⟩
  have hn₀_le : triangularChromatic n₀ ≤ r - 1 :=
    triangularChromatic_le_iff.mpr
      ⟨c' ∘ invTriangularPoint, hc'_lt, isProperTriangularColoring_comp_invTriangularPoint hc'_prop⟩
  have h1 : 1 ≤ triangularChromatic n₀ := one_le_triangularChromatic_of_pos hn₀
  omega

/-- For every target color count $r \in \mathbb{N}$, there exists $N \in \mathbb{N}$ such that
$r \le f(N)$. -/
theorem exists_le_triangularChromatic (r : ℕ) : ∃ N : ℕ, r ≤ triangularChromatic N := by
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨1, one_le_triangularChromatic_of_pos le_rfl⟩
    · obtain ⟨n₀, hn₀⟩ := ih
      have hn₀_pos : 1 ≤ n₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0
        rw [triangularChromatic_zero] at hn₀
        omega
      exact ⟨Nat.vanDerWaerden r (n₀ + 1),
        succ_le_triangularChromatic_vanDerWaerden hr hn₀_pos hn₀⟩

/-- Divergence of the chromatic number $f(n)$ to $+\infty$ as $n \to \infty$ in $\mathbb{N}$. -/
theorem tendsto_triangularChromatic_atTop :
    Filter.Tendsto triangularChromatic Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_le_triangularChromatic b
  exact ⟨N, fun n hn ↦ hN.trans (triangularChromatic_mono hn)⟩

/-- Real-valued divergence $\lim_{n \to \infty} (f(n) : \mathbb{R}) = +\infty$. -/
theorem tendsto_coe_triangularChromatic_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (triangularChromatic n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_triangularChromatic_atTop

/-! ### Middle-column and $60^\circ$ line-pair upper bound -/

/-- Upper bound $f(n) \le \lfloor n / 2 \rfloor + 1$ obtained by giving color $0$ to the middle
column $2i + j = n - 1$ and pairing $60^\circ$ lines symmetric across it. -/
theorem triangularChromatic_le_div_two_add_one (n : ℕ) : triangularChromatic n ≤ n / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let c : ℤ × ℤ → ℕ := fun p ↦
    if 2 * p.1 + p.2 = (n : ℤ) - 1 then 0
    else if 2 * p.1 + p.2 < (n : ℤ) - 1 then 1 + p.1.toNat
    else 1 + ((n : ℤ) - 1 - (p.1 + p.2)).toNat
  have hlt : ∀ x ∈ triangularRowLattice n, (c ∘ invTriangularPoint) x < n / 2 + 1 := by
    intro x hx
    rcases mem_triangularRowLattice.mp hx with ⟨p, hp, rfl⟩
    rw [mem_triangularRowCoords] at hp
    simp only [Function.comp_apply, invTriangularPoint_triangularPoint, c]
    split_ifs <;> omega
  have hprop : IsProperCoordsColoring n c := by
    intro p hp q hq hpq hrot ⟨hc1, hc2⟩
    rw [mem_triangularRowCoords] at hp hq hrot
    have hf := latticeRotCCW_fst p q
    have hs := latticeRotCCW_snd p q
    dsimp only [c] at hc1 hc2
    have hpq_ne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h0
      exact hpq (Prod.ext (by omega) (by omega))
    split_ifs at hc1 hc2 <;> omega
  exact triangularChromatic_le_iff.mpr
    ⟨c ∘ invTriangularPoint, hlt, isProperTriangularColoring_comp_invTriangularPoint hprop⟩

/-! ### Stripe chromatic bounds $g(n) \le 2 f(n)$ and $g(6) \le 4$ -/

private lemma stripe_block_quot_le_upright {n : ℕ} (hn : 1 ≤ n) {a b : ℤ × ℤ}
    (hb0 : 0 ≤ b.2) (hra : a.1 % ((n : ℤ) + 1) + a.2 < (n : ℤ)) :
    (latticeRotCCW a b).1 / ((n : ℤ) + 1) ≤ a.1 / ((n : ℤ) + 1) := by
  set P : ℤ := (n : ℤ) + 1
  have hP : 0 < P := by omega
  have ha_eq : P * (a.1 / P) + a.1 % P = a.1 := Int.mul_ediv_add_emod a.1 P
  have hx_eq : P * ((latticeRotCCW a b).1 / P) + (latticeRotCCW a b).1 % P =
      (latticeRotCCW a b).1 := Int.mul_ediv_add_emod _ P
  have hrx0 : 0 ≤ (latticeRotCCW a b).1 % P := Int.emod_nonneg _ hP.ne'
  have hdiff : (latticeRotCCW a b).1 - a.1 = a.2 - b.2 := by rw [latticeRotCCW_fst]; omega
  have hmul : P * ((latticeRotCCW a b).1 / P - a.1 / P) < P * 1 := by nlinarith
  have hlt : (latticeRotCCW a b).1 / P - a.1 / P < 1 := (mul_lt_mul_iff_right₀ hP).mp hmul
  omega

private lemma stripe_block_quot_le_inverted {n : ℕ} (hn : 1 ≤ n) {a b : ℤ × ℤ}
    (hbn : b.2 < (n : ℤ)) (hra : (n : ℤ) ≤ a.1 % ((n : ℤ) + 1) + a.2) :
    a.1 / ((n : ℤ) + 1) ≤ (latticeRotCCW a b).1 / ((n : ℤ) + 1) := by
  set P : ℤ := (n : ℤ) + 1
  have hP : 0 < P := by omega
  have ha_eq : P * (a.1 / P) + a.1 % P = a.1 := Int.mul_ediv_add_emod a.1 P
  have hx_eq : P * ((latticeRotCCW a b).1 / P) + (latticeRotCCW a b).1 % P =
      (latticeRotCCW a b).1 := Int.mul_ediv_add_emod _ P
  have hrx_lt : (latticeRotCCW a b).1 % P < P := Int.emod_lt_of_pos _ hP
  have hdiff : (latticeRotCCW a b).1 - a.1 = a.2 - b.2 := by rw [latticeRotCCW_fst]; omega
  have hmul : P * (-1) < P * ((latticeRotCCW a b).1 / P - a.1 / P) := by nlinarith
  have hlt : -1 < (latticeRotCCW a b).1 / P - a.1 / P := (mul_lt_mul_iff_right₀ hP).mp hmul
  omega

private lemma stripe_two_mul_same_block_upright {n : ℕ} (hn : 1 ≤ n)
    {c₀ : ℤ × ℤ → ℕ} (hc₀ : IsProperCoordsColoring n c₀) {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hp0 : 0 ≤ p.2) (hq0 : 0 ≤ q.2) (hs0 : 0 ≤ (latticeRotCCW p q).2)
    (hup_p : p.1 % ((n : ℤ) + 1) + p.2 < (n : ℤ))
    (hup_q : q.1 % ((n : ℤ) + 1) + q.2 < (n : ℤ))
    (hup_s : (latticeRotCCW p q).1 % ((n : ℤ) + 1) + (latticeRotCCW p q).2 < (n : ℤ))
    (hc1 : c₀ (p.1 % ((n : ℤ) + 1), p.2) = c₀ (q.1 % ((n : ℤ) + 1), q.2))
    (hc2 : c₀ (q.1 % ((n : ℤ) + 1), q.2) =
      c₀ ((latticeRotCCW p q).1 % ((n : ℤ) + 1), (latticeRotCCW p q).2)) :
    False := by
  set P : ℤ := (n : ℤ) + 1
  set s := latticeRotCCW p q
  have hP : 0 < P := by omega
  have hp_cyc : p = latticeRotCCW q s := (latticeRotCCW_cycle p q).symm
  have hq_cyc : q = latticeRotCCW s p := by
    have hqs := latticeRotCCW_cycle q s
    rw [← hp_cyc] at hqs
    exact hqs.symm
  have hm_sp : s.1 / P ≤ p.1 / P := stripe_block_quot_le_upright hn hq0 hup_p
  have hm_pq : p.1 / P ≤ q.1 / P := by
    rw [hp_cyc]; exact stripe_block_quot_le_upright hn hs0 hup_q
  have hm_qs : q.1 / P ≤ s.1 / P := by
    rw [hq_cyc]; exact stripe_block_quot_le_upright hn hp0 hup_s
  have hm_pq_eq : p.1 / P = q.1 / P := le_antisymm hm_pq (hm_qs.trans hm_sp)
  have hm_ps_eq : p.1 / P = s.1 / P := le_antisymm (hm_pq.trans hm_qs) hm_sp
  let p' : ℤ × ℤ := (p.1 % P, p.2)
  let q' : ℤ × ℤ := (q.1 % P, q.2)
  let s' : ℤ × ℤ := (s.1 % P, s.2)
  have hp'_mem : p' ∈ triangularRowCoords n :=
    mem_triangularRowCoords.mpr ⟨Int.emod_nonneg _ hP.ne', hp0, hup_p⟩
  have hq'_mem : q' ∈ triangularRowCoords n :=
    mem_triangularRowCoords.mpr ⟨Int.emod_nonneg _ hP.ne', hq0, hup_q⟩
  have hs'_mem : s' ∈ triangularRowCoords n :=
    mem_triangularRowCoords.mpr ⟨Int.emod_nonneg _ hP.ne', hs0, hup_s⟩
  have hp_div : P * (p.1 / P) + p.1 % P = p.1 := Int.mul_ediv_add_emod p.1 P
  have hq_div : P * (p.1 / P) + q.1 % P = q.1 := by
    rw [hm_pq_eq]; exact Int.mul_ediv_add_emod q.1 P
  have hs_div : P * (p.1 / P) + s.1 % P = s.1 := by
    rw [hm_ps_eq]; exact Int.mul_ediv_add_emod s.1 P
  have hpq' : p' ≠ q' := by
    intro heq; apply hpq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    exact Prod.ext (by linarith) h2
  have hrot' : latticeRotCCW p' q' = s' := by
    ext
    · simp only [latticeRotCCW_fst, p', q', s']
      have hs1 : s.1 = p.1 - (q.2 - p.2) := latticeRotCCW_fst p q
      linarith
    · simp only [latticeRotCCW_snd, p', q', s']
      have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
      linarith
  exact hc₀ p' hp'_mem q' hq'_mem hpq' (hrot' ▸ hs'_mem) ⟨hc1, hrot' ▸ hc2⟩

private lemma stripe_two_mul_same_block_inverted {n : ℕ} (hn : 1 ≤ n)
    {c₀ : ℤ × ℤ → ℕ} (hc₀ : IsProperCoordsColoring n c₀) {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hpn : p.2 < (n : ℤ)) (hqn : q.2 < (n : ℤ)) (hsn : (latticeRotCCW p q).2 < (n : ℤ))
    (hdn_p : (n : ℤ) ≤ p.1 % ((n : ℤ) + 1) + p.2)
    (hdn_q : (n : ℤ) ≤ q.1 % ((n : ℤ) + 1) + q.2)
    (hdn_s : (n : ℤ) ≤ (latticeRotCCW p q).1 % ((n : ℤ) + 1) + (latticeRotCCW p q).2)
    (hc1 : c₀ ((n : ℤ) - p.1 % ((n : ℤ) + 1), (n : ℤ) - 1 - p.2) =
      c₀ ((n : ℤ) - q.1 % ((n : ℤ) + 1), (n : ℤ) - 1 - q.2))
    (hc2 : c₀ ((n : ℤ) - q.1 % ((n : ℤ) + 1), (n : ℤ) - 1 - q.2) =
      c₀ ((n : ℤ) - (latticeRotCCW p q).1 % ((n : ℤ) + 1),
        (n : ℤ) - 1 - (latticeRotCCW p q).2)) :
    False := by
  set P : ℤ := (n : ℤ) + 1
  set s := latticeRotCCW p q
  have hP : 0 < P := by omega
  have hp_cyc : p = latticeRotCCW q s := (latticeRotCCW_cycle p q).symm
  have hq_cyc : q = latticeRotCCW s p := by
    have hqs := latticeRotCCW_cycle q s
    rw [← hp_cyc] at hqs
    exact hqs.symm
  have hm_ps : p.1 / P ≤ s.1 / P := stripe_block_quot_le_inverted hn hqn hdn_p
  have hm_qp : q.1 / P ≤ p.1 / P := by
    rw [hp_cyc]; exact stripe_block_quot_le_inverted hn hsn hdn_q
  have hm_sq : s.1 / P ≤ q.1 / P := by
    rw [hq_cyc]; exact stripe_block_quot_le_inverted hn hpn hdn_s
  have hm_pq_eq : p.1 / P = q.1 / P := le_antisymm (hm_ps.trans hm_sq) hm_qp
  have hm_ps_eq : p.1 / P = s.1 / P := le_antisymm hm_ps (hm_sq.trans hm_qp)
  let p' : ℤ × ℤ := ((n : ℤ) - p.1 % P, (n : ℤ) - 1 - p.2)
  let q' : ℤ × ℤ := ((n : ℤ) - q.1 % P, (n : ℤ) - 1 - q.2)
  let s' : ℤ × ℤ := ((n : ℤ) - s.1 % P, (n : ℤ) - 1 - s.2)
  have hp_lt : p.1 % P < P := Int.emod_lt_of_pos p.1 hP
  have hq_lt : q.1 % P < P := Int.emod_lt_of_pos q.1 hP
  have hs_lt : s.1 % P < P := Int.emod_lt_of_pos s.1 hP
  have hp'_mem : p' ∈ triangularRowCoords n := by
    rw [mem_triangularRowCoords]; dsimp only [p', P] at *; omega
  have hq'_mem : q' ∈ triangularRowCoords n := by
    rw [mem_triangularRowCoords]; dsimp only [q', P] at *; omega
  have hs'_mem : s' ∈ triangularRowCoords n := by
    rw [mem_triangularRowCoords]; dsimp only [s', P] at *; omega
  have hp_div : P * (p.1 / P) + p.1 % P = p.1 := Int.mul_ediv_add_emod p.1 P
  have hq_div : P * (p.1 / P) + q.1 % P = q.1 := by
    rw [hm_pq_eq]; exact Int.mul_ediv_add_emod q.1 P
  have hs_div : P * (p.1 / P) + s.1 % P = s.1 := by
    rw [hm_ps_eq]; exact Int.mul_ediv_add_emod s.1 P
  have hpq' : p' ≠ q' := by
    intro heq; apply hpq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp only [p', q'] at h1 h2
    exact Prod.ext (by linarith) (by omega)
  have hrot' : latticeRotCCW p' q' = s' := by
    ext
    · simp only [latticeRotCCW_fst, p', q', s']
      have hs1 : s.1 = p.1 - (q.2 - p.2) := latticeRotCCW_fst p q
      linarith
    · simp only [latticeRotCCW_snd, p', q', s']
      have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
      linarith
  exact hc₀ p' hp'_mem q' hq'_mem hpq' (hrot' ▸ hs'_mem) ⟨hc1, hrot' ▸ hc2⟩

/-- Stripe chromatic bound $g(n) \le 2 f(n)$ obtained by partitioning $S_n$ into alternating
upright and inverted copies of $T_n$. -/
theorem stripeChromatic_le_two_mul_triangularChromatic (n : ℕ) :
    stripeChromatic n ≤ 2 * triangularChromatic n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨cR, hltR, hcR⟩ := exists_isProperTriangularColoring_triangularChromatic n
  let c₀ : ℤ × ℤ → ℕ := cR ∘ triangularPoint
  have hc₀ : IsProperCoordsColoring n c₀ := isProperCoordsColoring_comp_triangularPoint.mpr hcR
  have hc₀_lt : ∀ p ∈ triangularRowCoords n, c₀ p < triangularChromatic n := fun p hp ↦
    hltR _ (mem_triangularRowLattice.mpr ⟨p, hp, rfl⟩)
  set P : ℤ := (n : ℤ) + 1
  have hP : 0 < P := by omega
  let c : ℤ × ℤ → ℕ := fun p ↦
    let r := p.1 % P
    if r + p.2 < (n : ℤ) then c₀ (r, p.2)
    else triangularChromatic n + c₀ ((n : ℤ) - r, (n : ℤ) - 1 - p.2)
  have hc_lt : ∀ z : ℤ × ℤ, 0 ≤ z.2 → z.2 < (n : ℤ) → c z < 2 * triangularChromatic n := by
    intro z hz0 hzn
    have hr0 : 0 ≤ z.1 % P := Int.emod_nonneg _ hP.ne'
    have hrlt : z.1 % P < P := Int.emod_lt_of_pos _ hP
    dsimp only [c]
    split_ifs with hup
    · have hmem : (z.1 % P, z.2) ∈ triangularRowCoords n := by
        rw [mem_triangularRowCoords]; exact ⟨hr0, hz0, hup⟩
      have := hc₀_lt _ hmem
      omega
    · have hmem : ((n : ℤ) - z.1 % P, (n : ℤ) - 1 - z.2) ∈ triangularRowCoords n := by
        rw [mem_triangularRowCoords]; dsimp only [P] at *; omega
      have := hc₀_lt _ hmem
      omega
  have hc_branch : ∀ z : ℤ × ℤ, 0 ≤ z.2 → z.2 < (n : ℤ) →
      (z.1 % P + z.2 < (n : ℤ) → c z < triangularChromatic n) ∧
      (¬ z.1 % P + z.2 < (n : ℤ) → triangularChromatic n ≤ c z) := by
    intro z hz0 hzn
    have hr0 : 0 ≤ z.1 % P := Int.emod_nonneg _ hP.ne'
    dsimp only [c]
    split_ifs with hup
    · have hmem : (z.1 % P, z.2) ∈ triangularRowCoords n := by
        rw [mem_triangularRowCoords]; exact ⟨hr0, hz0, hup⟩
      exact ⟨fun _ ↦ hc₀_lt _ hmem, fun h ↦ absurd hup h⟩
    · exact ⟨fun h ↦ absurd h hup, fun _ ↦ Nat.le_add_right _ _⟩
  have hlt : ∀ x ∈ triangularStripe n, (c ∘ invTriangularPoint) x < 2 * triangularChromatic n := by
    rintro x ⟨i, j, hj, rfl⟩
    simp only [Function.comp_apply, invTriangularPoint_triangularPoint]
    exact hc_lt (i, (j : ℤ)) (Nat.cast_nonneg _) (by dsimp; exact_mod_cast hj)
  have hprop : IsProperStripeCoordsColoring n c := by
    intro p q hpq hp0 hpn hq0 hqn hs0 hsn ⟨hc1, hc2⟩
    set s := latticeRotCCW p q
    change c p = c q at hc1
    change c q = c s at hc2
    by_cases hup_p : p.1 % P + p.2 < (n : ℤ)
    · have hcp : c p < triangularChromatic n := (hc_branch p hp0 hpn).1 hup_p
      have hup_q : q.1 % P + q.2 < (n : ℤ) := by
        by_contra hdn
        have := (hc_branch q hq0 hqn).2 hdn
        omega
      have hup_s : s.1 % P + s.2 < (n : ℤ) := by
        by_contra hdn
        have := (hc_branch s hs0 hsn).2 hdn
        omega
      dsimp only [c] at hc1 hc2
      split_ifs at hc1 hc2
      exact stripe_two_mul_same_block_upright hn hc₀ hpq hp0 hq0 hs0 hup_p hup_q hup_s hc1 hc2
    · have hcp : triangularChromatic n ≤ c p := (hc_branch p hp0 hpn).2 hup_p
      have hdn_q : ¬ q.1 % P + q.2 < (n : ℤ) := by
        intro hup
        have := (hc_branch q hq0 hqn).1 hup
        omega
      have hdn_s : ¬ s.1 % P + s.2 < (n : ℤ) := by
        intro hup
        have := (hc_branch s hs0 hsn).1 hup
        omega
      dsimp only [c, P, s] at hc1 hc2 hup_p hdn_q hdn_s hsn
      split_ifs at hc1 hc2
      exact stripe_two_mul_same_block_inverted hn hc₀ hpq hpn hqn hsn
        (by omega) (by omega) (by omega) (by omega) (by omega)
  exact stripeChromatic_le_iff.mpr
    ⟨c ∘ invTriangularPoint, hlt, isProperStripeColoring_comp_invTriangularPoint hprop⟩

private def s6Table (r : Fin 4) (j : Fin 6) : Fin 4 :=
  match j with
  | 0 => ![0, 2, 1, 0] r
  | 1 => ![0, 1, 0, 2] r
  | 2 => ![0, 0, 2, 3] r
  | 3 => ![1, 2, 3, 1] r
  | 4 => ![1, 3, 2, 2] r
  | 5 => ![1, 3, 3, 3] r

private lemma s6Table_prop (r : Fin 4) :
    ∀ a₁ a₂ a₃ : Fin 6, ¬ (a₁ = a₂ ∧ a₂ = a₃) →
      ¬ (s6Table r a₁ = s6Table ⟨(r.1 + a₃.1 + 8 - a₂.1) % 4, Nat.mod_lt _ (by decide)⟩ a₂ ∧
         s6Table ⟨(r.1 + a₃.1 + 8 - a₂.1) % 4, Nat.mod_lt _ (by decide)⟩ a₂ =
         s6Table ⟨(r.1 + a₁.1 + 8 - a₂.1) % 4, Nat.mod_lt _ (by decide)⟩ a₃) := by
  fin_cases r <;> decide

private lemma mod_four_toNat_eq {x y : ℤ} {a b c : ℕ} (ha : a < 4) (hb : b < 6) (hc : c < 6)
    (h : x % 4 = (a : ℤ)) (hxy : y = x + (b : ℤ) - (c : ℤ)) :
    (y % 4).toNat = (a + b + 8 - c) % 4 := by
  have hx : 4 * (x / 4) + (a : ℤ) = x := by rw [← h]; exact Int.mul_ediv_add_emod x 4
  have hy_eq : y = 4 * (x / 4 - 2) + ((a + b + 8 - c : ℕ) : ℤ) := by
    have hcast : ((a + b + 8 - c : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) + 8 - (c : ℤ) := by omega
    linarith
  have hmod : y % 4 = ((a + b + 8 - c : ℕ) : ℤ) % 4 := by
    rw [hy_eq, Int.mul_add_emod_self_left]
  have hnat : ((a + b + 8 - c : ℕ) : ℤ) % 4 = (((a + b + 8 - c) % 4 : ℕ) : ℤ) := by
    exact_mod_cast rfl
  rw [hmod, hnat, Int.toNat_natCast]

/-- Explicit $4$-periodic proper $4$-coloring of the $6$-row stripe $S_6$, establishing
$g(6) \le 4$. -/
theorem stripeChromatic_six_le_four : stripeChromatic 6 ≤ 4 := by
  let s6Color : ℤ × ℤ → Fin 4 := fun p ↦
    s6Table ⟨(p.1 % 4).toNat, by omega⟩ ⟨p.2.toNat % 6, Nat.mod_lt _ (by decide)⟩
  refine stripeChromatic_le_of_isProperStripeCoordsColoring (c := s6Color) ?_
  intro p q hpq hp0 hp6 hq0 hq6 hs0 hs6 ⟨hc1, hc2⟩
  set s := latticeRotCCW p q
  have hs1 : s.1 = p.1 + p.2 - q.2 := by rw [latticeRotCCW_fst]; omega
  have hq1 : q.1 = p.1 + s.2 - q.2 := by
    have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
    omega
  let r : Fin 4 := ⟨(p.1 % 4).toNat, by omega⟩
  let a₁ : Fin 6 := ⟨p.2.toNat, by omega⟩
  let a₂ : Fin 6 := ⟨q.2.toNat, by omega⟩
  let a₃ : Fin 6 := ⟨s.2.toNat, by omega⟩
  have hne : ¬ (a₁ = a₂ ∧ a₂ = a₃) := by
    rintro ⟨h12, h23⟩
    have hpq2 : p.2 = q.2 := by
      have := congrArg Fin.val h12
      dsimp only [a₁, a₂] at this
      omega
    have hqs2 : q.2 = s.2 := by
      have := congrArg Fin.val h23
      dsimp only [a₂, a₃] at this
      omega
    have hq1_eq : q.1 = p.1 := by omega
    exact hpq (Prod.ext hq1_eq.symm hpq2)
  have hr_mod : p.1 % 4 = (r.1 : ℤ) := by dsimp only [r]; omega
  have hmod_q : (q.1 % 4).toNat = (r.1 + a₃.1 + 8 - a₂.1) % 4 :=
    mod_four_toNat_eq (x := p.1) (y := q.1) r.2 a₃.2 a₂.2 hr_mod
      (by dsimp only [a₂, a₃]; rw [Int.toNat_of_nonneg hs0, Int.toNat_of_nonneg hq0]; exact hq1)
  have hmod_s : (s.1 % 4).toNat = (r.1 + a₁.1 + 8 - a₂.1) % 4 :=
    mod_four_toNat_eq (x := p.1) (y := s.1) r.2 a₁.2 a₂.2 hr_mod
      (by dsimp only [a₁, a₂]; rw [Int.toNat_of_nonneg hp0, Int.toNat_of_nonneg hq0]; exact hs1)
  have ha₁ : (⟨p.2.toNat % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a₁ := by
    ext; dsimp only [a₁]; exact Nat.mod_eq_of_lt (by omega)
  have ha₂ : (⟨q.2.toNat % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a₂ := by
    ext; dsimp only [a₂]; exact Nat.mod_eq_of_lt (by omega)
  have ha₃ : (⟨s.2.toNat % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = a₃ := by
    ext; dsimp only [a₃]; exact Nat.mod_eq_of_lt (by omega)
  have hr_q : (⟨(q.1 % 4).toNat, by omega⟩ : Fin 4) =
      ⟨(r.1 + a₃.1 + 8 - a₂.1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod_q
  have hr_s : (⟨(s.1 % 4).toNat, by omega⟩ : Fin 4) =
      ⟨(r.1 + a₁.1 + 8 - a₂.1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod_s
  dsimp only [s6Color] at hc1 hc2
  change s6Table r _ = s6Table _ _ at hc1
  change s6Table _ _ = s6Table _ _ at hc2
  rw [ha₁, ha₂, hr_q] at hc1
  rw [ha₂, ha₃, hr_q, hr_s] at hc2
  exact s6Table_prop r a₁ a₂ a₃ hne ⟨hc1, hc2⟩

/-! ### General stripe-gluing bound and $\lim_{n \to \infty} f(n) / n \le 1 / 3$ -/

private lemma band_index_lt_of_two_mul_lt {k n : ℕ} (hk : 1 ≤ k) {i : ℤ}
    (hi0 : 0 ≤ i) (hi_lt : 2 * i < (n : ℤ)) :
    (i / (k : ℤ)).toNat < n / (2 * k) + 1 := by
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  have hdiv : (k : ℤ) * (i / (k : ℤ)) + i % (k : ℤ) = i := Int.mul_ediv_add_emod i k
  have hmod0 : 0 ≤ i % (k : ℤ) := Int.emod_nonneg i hkZ.ne'
  have hquot0 : 0 ≤ i / (k : ℤ) := Int.ediv_nonneg hi0 hkZ.le
  have hnat : (i / (k : ℤ)).toNat * (2 * k) < n := by
    zify
    rw [Int.toNat_of_nonneg hquot0]
    nlinarith
  have hle : (i / (k : ℤ)).toNat ≤ n / (2 * k) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hnat.le
  omega

private noncomputable def stripeGlueShift (k n t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((n : ℝ) - 1 - 4 * (k : ℝ) - 1) / 2,
    Real.sqrt 3 / 2 * ((n : ℝ) - 1 - 4 * (k : ℝ) - 1 - 2 * (t : ℝ) * (k : ℝ))]

private lemma stripeGlueShift_apply_zero (k n t : ℕ) :
    stripeGlueShift k n t 0 = ((n : ℝ) - 1 - 4 * (k : ℝ) - 1) / 2 := rfl

private lemma stripeGlueShift_apply_one (k n t : ℕ) :
    stripeGlueShift k n t 1 =
      Real.sqrt 3 / 2 * ((n : ℝ) - 1 - 4 * (k : ℝ) - 1 - 2 * (t : ℝ) * (k : ℝ)) := rfl

private lemma leftBand_point_mem_vadd_leftStripeRegion {k n t : ℕ} (hk : 1 ≤ k) {p : ℤ × ℤ}
    (hp0 : 0 ≤ p.1) (hp_left : 2 * p.1 + p.2 < (n : ℤ) - 1 - 4 * (k : ℤ))
    (hpt : (p.1 / (k : ℤ)).toNat = t) :
    triangularPoint p ∈
      stripeGlueShift k n t +ᵥ leftStripeRegion (Real.sqrt 3 * (k : ℝ)) := by
  let v₀ := stripeGlueShift k n t
  refine ⟨triangularPoint p - v₀, ?_, add_sub_cancel v₀ (triangularPoint p)⟩
  rw [mem_leftStripeRegion]
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  have hquot0 : 0 ≤ p.1 / (k : ℤ) := Int.ediv_nonneg hp0 hkZ.le
  have hdiv : (k : ℤ) * (p.1 / (k : ℤ)) + p.1 % (k : ℤ) = p.1 := Int.mul_ediv_add_emod p.1 k
  have hmod0 : 0 ≤ p.1 % (k : ℤ) := Int.emod_nonneg p.1 hkZ.ne'
  have hmodk : p.1 % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos p.1 hkZ
  have hdiff0 : (0 : ℝ) ≤ (p.1 : ℝ) - (t : ℝ) * (k : ℝ) := by
    have : (0 : ℤ) ≤ p.1 - (t : ℤ) * (k : ℤ) := by
      have : p.1 / (k : ℤ) = (t : ℤ) := by omega
      nlinarith
    exact_mod_cast this
  have hdiffk : (p.1 : ℝ) - (t : ℝ) * (k : ℝ) ≤ (k : ℝ) := by
    have : p.1 - (t : ℤ) * (k : ℤ) ≤ (k : ℤ) := by
      have : p.1 / (k : ℤ) = (t : ℤ) := by omega
      nlinarith
    exact_mod_cast this
  have hle_x : 2 * (p.1 : ℝ) + (p.2 : ℝ) ≤ (n : ℝ) - 1 - 4 * (k : ℝ) - 1 := by
    have : 2 * p.1 + p.2 ≤ (n : ℤ) - 1 - 4 * (k : ℤ) - 1 := by omega
    exact_mod_cast this
  have hv0 : (triangularPoint p - v₀) 0 =
      (p.1 : ℝ) + (p.2 : ℝ) / 2 - ((n : ℝ) - 1 - 4 * (k : ℝ) - 1) / 2 := by
    rw [PiLp.sub_apply, triangularPoint_apply_zero, stripeGlueShift_apply_zero]
  have hv1 : (triangularPoint p - v₀) 1 =
      Real.sqrt 3 / 2 * (p.2 : ℝ) -
        Real.sqrt 3 / 2 * ((n : ℝ) - 1 - 4 * (k : ℝ) - 1 - 2 * (t : ℝ) * (k : ℝ)) := by
    rw [PiLp.sub_apply, triangularPoint_apply_one, stripeGlueShift_apply_one]
  have hid : Real.sqrt 3 * (triangularPoint p - v₀) 0 - (triangularPoint p - v₀) 1 =
      Real.sqrt 3 * ((p.1 : ℝ) - (t : ℝ) * (k : ℝ)) := by
    rw [hv0, hv1]; ring
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : 0 ≤ Real.sqrt 3 * ((p.1 : ℝ) - (t : ℝ) * (k : ℝ)) := mul_nonneg hs3 hdiff0
  have hhi : Real.sqrt 3 * ((p.1 : ℝ) - (t : ℝ) * (k : ℝ)) ≤ Real.sqrt 3 * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hdiffk hs3
  exact ⟨by rw [hv0]; linarith, by linarith, by linarith⟩

private lemma rightBand_point_mem_vadd_rightStripeRegion {k n t : ℕ} (hk : 1 ≤ k) {p : ℤ × ℤ}
    (hp_sum : p.1 + p.2 ≤ (n : ℤ) - 1)
    (hp_right : (n : ℤ) - 1 + 4 * (k : ℤ) < 2 * p.1 + p.2)
    (hpt : (((n : ℤ) - 1 - p.1 - p.2) / (k : ℤ)).toNat = t) :
    triangularPoint p ∈
      stripeGlueShift k n t +ᵥ rightStripeRegion
        (2 * (4 * (k : ℝ) + 1) / Real.sqrt 3) (Real.sqrt 3 * (k : ℝ)) := by
  let v₀ := stripeGlueShift k n t
  let m_lem : ℝ := 2 * (4 * (k : ℝ) + 1) / Real.sqrt 3
  refine ⟨triangularPoint p - v₀, ?_, add_sub_cancel v₀ (triangularPoint p)⟩
  rw [mem_rightStripeRegion]
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  set r' : ℤ := (n : ℤ) - 1 - p.1 - p.2
  have hr'0 : 0 ≤ r' := by omega
  have hquot0 : 0 ≤ r' / (k : ℤ) := Int.ediv_nonneg hr'0 hkZ.le
  have hdiv : (k : ℤ) * (r' / (k : ℤ)) + r' % (k : ℤ) = r' := Int.mul_ediv_add_emod r' k
  have hmod0 : 0 ≤ r' % (k : ℤ) := Int.emod_nonneg r' hkZ.ne'
  have hmodk : r' % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos r' hkZ
  have hdiff0 : (0 : ℝ) ≤ ((n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)) - (t : ℝ) * (k : ℝ) := by
    have : (0 : ℤ) ≤ r' - (t : ℤ) * (k : ℤ) := by
      have : r' / (k : ℤ) = (t : ℤ) := by omega
      nlinarith
    exact_mod_cast this
  have hdiffk : ((n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)) - (t : ℝ) * (k : ℝ) ≤ (k : ℝ) := by
    have : r' - (t : ℤ) * (k : ℤ) ≤ (k : ℤ) := by
      have : r' / (k : ℤ) = (t : ℤ) := by omega
      nlinarith
    exact_mod_cast this
  have hge_x : (n : ℝ) - 1 + 4 * (k : ℝ) + 1 ≤ 2 * (p.1 : ℝ) + (p.2 : ℝ) := by
    have : (n : ℤ) - 1 + 4 * (k : ℤ) + 1 ≤ 2 * p.1 + p.2 := by omega
    exact_mod_cast this
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hm_mul : Real.sqrt 3 / 2 * m_lem = 4 * (k : ℝ) + 1 := by
    dsimp only [m_lem]; field_simp [hs3_ne]
  have hv0 : (triangularPoint p - v₀) 0 =
      (p.1 : ℝ) + (p.2 : ℝ) / 2 - ((n : ℝ) - 1 - 4 * (k : ℝ) - 1) / 2 := by
    rw [PiLp.sub_apply, triangularPoint_apply_zero, stripeGlueShift_apply_zero]
  have hv1 : (triangularPoint p - v₀) 1 =
      Real.sqrt 3 / 2 * (p.2 : ℝ) -
        Real.sqrt 3 / 2 * ((n : ℝ) - 1 - 4 * (k : ℝ) - 1 - 2 * (t : ℝ) * (k : ℝ)) := by
    rw [PiLp.sub_apply, triangularPoint_apply_one, stripeGlueShift_apply_one]
  have hid : -Real.sqrt 3 * ((triangularPoint p - v₀) 0 - Real.sqrt 3 / 2 * m_lem) -
      (triangularPoint p - v₀) 1 =
      Real.sqrt 3 * (((n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)) - (t : ℝ) * (k : ℝ)) := by
    rw [hm_mul, hv0, hv1]; ring
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : 0 ≤ Real.sqrt 3 * (((n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)) - (t : ℝ) * (k : ℝ)) :=
    mul_nonneg hs3 hdiff0
  have hhi : Real.sqrt 3 * (((n : ℝ) - 1 - (p.1 : ℝ) - (p.2 : ℝ)) - (t : ℝ) * (k : ℝ)) ≤
      Real.sqrt 3 * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hdiffk hs3
  exact ⟨by rw [hm_mul, hv0]; linarith, by linarith, by linarith⟩

private lemma vadd_leftStripeRegion_imp_lt {k n t : ℕ} {z : ℤ × ℤ}
    (hz : triangularPoint z ∈
      stripeGlueShift k n t +ᵥ leftStripeRegion (Real.sqrt 3 * (k : ℝ))) :
    2 * z.1 + z.2 < (n : ℤ) - 1 - 4 * (k : ℤ) := by
  rcases hz with ⟨w, hw, hzw⟩
  rw [mem_leftStripeRegion] at hw
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzw
  dsimp only at hx0
  rw [vadd_eq_add, PiLp.add_apply, stripeGlueShift_apply_zero, triangularPoint_apply_zero] at hx0
  have hint : 2 * z.1 + z.2 ≤ (n : ℤ) - 1 - 4 * (k : ℤ) - 1 := by
    have hreal : 2 * (z.1 : ℝ) + (z.2 : ℝ) ≤ (n : ℝ) - 1 - 4 * (k : ℝ) - 1 := by linarith [hw.1]
    exact_mod_cast hreal
  omega

private lemma vadd_rightStripeRegion_imp_gt {k n t : ℕ} {z : ℤ × ℤ}
    (hz : triangularPoint z ∈
      stripeGlueShift k n t +ᵥ rightStripeRegion
        (2 * (4 * (k : ℝ) + 1) / Real.sqrt 3) (Real.sqrt 3 * (k : ℝ))) :
    (n : ℤ) - 1 + 4 * (k : ℤ) < 2 * z.1 + z.2 := by
  rcases hz with ⟨w, hw, hzw⟩
  rw [mem_rightStripeRegion] at hw
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hm_mul : Real.sqrt 3 / 2 * (2 * (4 * (k : ℝ) + 1) / Real.sqrt 3) = 4 * (k : ℝ) + 1 := by
    field_simp [hs3_ne]
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzw
  dsimp only at hx0
  rw [vadd_eq_add, PiLp.add_apply, stripeGlueShift_apply_zero, triangularPoint_apply_zero] at hx0
  have hint : (n : ℤ) - 1 + 4 * (k : ℤ) + 1 ≤ 2 * z.1 + z.2 := by
    have hreal : (n : ℝ) - 1 + 4 * (k : ℝ) + 1 ≤ 2 * (z.1 : ℝ) + (z.2 : ℝ) := by
      linarith [hw.1, hm_mul]
    exact_mod_cast hreal
  omega

private lemma stripeBand_no_mono_same_side {k : ℕ} (hk : 1 ≤ k)
    {c₀ : ℤ × ℤ → ℕ} (hc₀ : IsProperStripeCoordsColoring k c₀)
    {p₁ p₂ p₃ : ℤ × ℤ} (hp₁₂ : p₁ ≠ p₂) (hp₃ : p₃ = latticeRotCCW p₁ p₂)
    (hq₁₂ : p₁.1 / (k : ℤ) = p₂.1 / (k : ℤ))
    (hq₁₃ : p₁.1 / (k : ℤ) = p₃.1 / (k : ℤ))
    (hc1 : c₀ (p₁.2, p₁.1 % (k : ℤ)) = c₀ (p₂.2, p₂.1 % (k : ℤ)))
    (hc2 : c₀ (p₂.2, p₂.1 % (k : ℤ)) = c₀ (p₃.2, p₃.1 % (k : ℤ))) :
    False := by
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  have hp1_div : (k : ℤ) * (p₁.1 / (k : ℤ)) + p₁.1 % (k : ℤ) = p₁.1 :=
    Int.mul_ediv_add_emod p₁.1 k
  have hp2_div : (k : ℤ) * (p₁.1 / (k : ℤ)) + p₂.1 % (k : ℤ) = p₂.1 := by
    rw [hq₁₂]; exact Int.mul_ediv_add_emod p₂.1 k
  have hp3_div : (k : ℤ) * (p₁.1 / (k : ℤ)) + p₃.1 % (k : ℤ) = p₃.1 := by
    rw [hq₁₃]; exact Int.mul_ediv_add_emod p₃.1 k
  let u : ℤ × ℤ := (p₂.2, p₂.1 % (k : ℤ))
  let v : ℤ × ℤ := (p₁.2, p₁.1 % (k : ℤ))
  let w : ℤ × ℤ := (p₃.2, p₃.1 % (k : ℤ))
  have huv : u ≠ v := by
    intro heq; apply hp₁₂
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    exact Prod.ext (by linarith) h1.symm
  have hrot : latticeRotCCW u v = w := by
    ext
    · simp only [latticeRotCCW_fst, u, v, w]
      have hs2 : p₃.2 = p₁.2 + (p₂.1 - p₁.1) + (p₂.2 - p₁.2) := by
        rw [hp₃]; exact latticeRotCCW_snd p₁ p₂
      linarith
    · simp only [latticeRotCCW_snd, u, v, w]
      have hs1 : p₃.1 = p₁.1 - (p₂.2 - p₁.2) := by
        rw [hp₃]; exact latticeRotCCW_fst p₁ p₂
      linarith
  have hu0 : 0 ≤ u.2 := Int.emod_nonneg _ hkZ.ne'
  have huk : u.2 < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
  have hv0 : 0 ≤ v.2 := Int.emod_nonneg _ hkZ.ne'
  have hvk : v.2 < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
  have hw0 : 0 ≤ w.2 := Int.emod_nonneg _ hkZ.ne'
  have hwk : w.2 < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
  exact hc₀ u v huv hu0 huk hv0 hvk (hrot ▸ hw0) (hrot ▸ hwk)
    ⟨hc1.symm, hc1.trans (hc2.trans (hrot ▸ rfl))⟩

private lemma band_dichotomy_vadd {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hmn : 4 / 3 * n < m)
    (v₀ : EuclideanSpace ℝ (Fin 2)) {x y z : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hxz : dist x z = dist x y) (hyz : dist y z = dist x y)
    (hx : x ∈ v₀ +ᵥ leftStripeRegion n ∨
      x ∈ v₀ +ᵥ rightStripeRegion m n)
    (hy : y ∈ v₀ +ᵥ leftStripeRegion n ∨
      y ∈ v₀ +ᵥ rightStripeRegion m n)
    (hz : z ∈ v₀ +ᵥ leftStripeRegion n ∨
      z ∈ v₀ +ᵥ rightStripeRegion m n) :
    (x ∈ v₀ +ᵥ leftStripeRegion n ∧
      y ∈ v₀ +ᵥ leftStripeRegion n ∧
      z ∈ v₀ +ᵥ leftStripeRegion n) ∨
    (x ∈ v₀ +ᵥ rightStripeRegion m n ∧
      y ∈ v₀ +ᵥ rightStripeRegion m n ∧
      z ∈ v₀ +ᵥ rightStripeRegion m n) := by
  have hxz_ne : x ≠ z := fun h ↦ hxy (by rw [← dist_eq_zero, ← hxz, h, dist_self])
  have hyz_ne : y ≠ z := fun h ↦ hxy (by rw [← dist_eq_zero, ← hyz, h, dist_self])
  have dyx : dist y x = dist x y := dist_comm y x
  have dzy : dist z y = dist y z := dist_comm z y
  have dzx : dist z x = dist x z := dist_comm z x
  rcases hx with hxL | hxR <;> rcases hy with hyL | hyR <;> rcases hz with hzL | hzR
  · exact Or.inl ⟨hxL, hyL, hzL⟩
  · exact absurd hzR (not_mem_vadd_rightStripeRegion_of_equilateral_points
      hm hn hmn v₀ hxy hxz hyz hxL hyL)
  · exact absurd hyR (not_mem_vadd_rightStripeRegion_of_equilateral_points
      hm hn hmn v₀ hxz_ne hxz.symm (dzy.trans (hyz.trans hxz.symm)) hxL hzL)
  · exact absurd hxL (not_mem_vadd_leftStripeRegion_of_equilateral_points
      hm hn hmn v₀ hyz_ne (dyx.trans hyz.symm) (dzx.trans (hxz.trans hyz.symm)) hyR hzR)
  · exact absurd hxR (not_mem_vadd_rightStripeRegion_of_equilateral_points
      hm hn hmn v₀ hyz_ne (dyx.trans hyz.symm) (dzx.trans (hxz.trans hyz.symm)) hyL hzL)
  · exact absurd hyL (not_mem_vadd_leftStripeRegion_of_equilateral_points
      hm hn hmn v₀ hxz_ne hxz.symm (dzy.trans (hyz.trans hxz.symm)) hxR hzR)
  · exact absurd hzL (not_mem_vadd_leftStripeRegion_of_equilateral_points
      hm hn hmn v₀ hxy hxz hyz hxR hyR)
  · exact Or.inr ⟨hxR, hyR, hzR⟩

private def stripeGlueRefl (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((n : ℤ) - 1 - p.1 - p.2, p.2)

private def stripeGlueColor (k n g : ℕ) (c₀ : ℤ × ℤ → ℕ) (p : ℤ × ℤ) : ℕ :=
  let D : ℤ := 4 * (k : ℤ)
  let M : ℤ := (n : ℤ) - 1
  let K : ℕ := 8 * k + 1
  if 2 * p.1 + p.2 < M - D then
    K + (p.1 / (k : ℤ)).toNat * g + c₀ (p.2, p.1 % (k : ℤ))
  else if 2 * p.1 + p.2 ≤ M + D then (2 * p.1 + p.2 - (M - D)).toNat
  else
    let rp := stripeGlueRefl n p
    K + (rp.1 / (k : ℤ)).toNat * g + c₀ (rp.2, rp.1 % (k : ℤ))

private lemma nat_band_eq_of_add_eq {g t₁ t₂ a₁ a₂ : ℕ} (ha₁ : a₁ < g) (ha₂ : a₂ < g)
    (heq : t₁ * g + a₁ = t₂ * g + a₂) : t₁ = t₂ ∧ a₁ = a₂ := by
  by_contra hne
  have ht : t₁ ≠ t₂ := fun ht ↦ hne ⟨ht, by subst ht; omega⟩
  rcases lt_or_gt_of_ne ht with hlt | hlt
  · have hmul : (t₁ + 1) * g ≤ t₂ * g := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at hmul; omega
  · have hmul : (t₂ + 1) * g ≤ t₁ * g := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at hmul; omega

private lemma stripeGluing_isProper {k n : ℕ} (hk : 1 ≤ k)
    {c₀ : ℤ × ℤ → ℕ} (hc₀ : IsProperStripeCoordsColoring k c₀)
    (hc₀_lt : ∀ p : ℤ × ℤ, 0 ≤ p.2 → p.2 < (k : ℤ) → c₀ p < stripeChromatic k) :
    IsProperCoordsColoring n (stripeGlueColor k n (stripeChromatic k) c₀) := by
  intro p hp q hq hpq hrot ⟨hc1, hc2⟩
  set D : ℤ := 4 * (k : ℤ)
  set M : ℤ := (n : ℤ) - 1
  set K : ℕ := 8 * k + 1
  set s := latticeRotCCW p q
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  rw [mem_triangularRowCoords] at hp hq
  have hs_mem := mem_triangularRowCoords.mp hrot
  by_cases hmid_p : M - D ≤ 2 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ M + D
  · dsimp only [stripeGlueColor] at hc1 hc2
    split_ifs at hc1 hc2 <;> try omega
    have hs1 : s.1 = p.1 - (q.2 - p.2) := latticeRotCCW_fst p q
    have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
    exact hpq (Prod.ext (by omega) (by omega))
  · let bandIdx : ℤ × ℤ → ℕ := fun z ↦
      if 2 * z.1 + z.2 < M - D then (z.1 / (k : ℤ)).toNat
      else ((stripeGlueRefl n z).1 / (k : ℤ)).toNat
    let bandCol : ℤ × ℤ → ℕ := fun z ↦
      if 2 * z.1 + z.2 < M - D then c₀ (z.2, z.1 % (k : ℤ))
      else c₀ ((stripeGlueRefl n z).2, (stripeGlueRefl n z).1 % (k : ℤ))
    have hnot_mid : ∀ z : ℤ × ℤ,
        stripeGlueColor k n (stripeChromatic k) c₀ z =
          stripeGlueColor k n (stripeChromatic k) c₀ p →
        ¬ (M - D ≤ 2 * z.1 + z.2 ∧ 2 * z.1 + z.2 ≤ M + D) := by
      intro z hz_eq hzm
      dsimp only [stripeGlueColor] at hz_eq
      split_ifs at hz_eq <;> omega
    have hmid_q : ¬ (M - D ≤ 2 * q.1 + q.2 ∧ 2 * q.1 + q.2 ≤ M + D) :=
      hnot_mid q hc1.symm
    have hmid_s : ¬ (M - D ≤ 2 * s.1 + s.2 ∧ 2 * s.1 + s.2 ≤ M + D) :=
      hnot_mid s (hc1.trans hc2).symm
    have hband_eq : ∀ z : ℤ × ℤ, ¬ (M - D ≤ 2 * z.1 + z.2 ∧ 2 * z.1 + z.2 ≤ M + D) →
        stripeGlueColor k n (stripeChromatic k) c₀ z =
          K + bandIdx z * stripeChromatic k + bandCol z ∧ bandCol z < stripeChromatic k := by
      intro z hnz
      dsimp only [stripeGlueColor, bandIdx, bandCol]
      split_ifs with hL hM
      · exact ⟨rfl, hc₀_lt _ (Int.emod_nonneg _ hkZ.ne') (Int.emod_lt_of_pos _ hkZ)⟩
      · exfalso; exact hnz ⟨by omega, hM⟩
      · exact ⟨rfl, hc₀_lt _ (Int.emod_nonneg _ hkZ.ne') (Int.emod_lt_of_pos _ hkZ)⟩
    obtain ⟨hcp_eq, hcp_b⟩ := hband_eq p hmid_p
    obtain ⟨hcq_eq, hcq_b⟩ := hband_eq q hmid_q
    obtain ⟨hcs_eq, hcs_b⟩ := hband_eq s hmid_s
    rw [hcp_eq, hcq_eq] at hc1
    rw [hcq_eq, hcs_eq] at hc2
    have hval_pq : bandIdx p * stripeChromatic k + bandCol p =
        bandIdx q * stripeChromatic k + bandCol q := by omega
    have hval_qs : bandIdx q * stripeChromatic k + bandCol q =
        bandIdx s * stripeChromatic k + bandCol s := by omega
    obtain ⟨ht_pq, hcol_pq⟩ := nat_band_eq_of_add_eq hcp_b hcq_b hval_pq
    obtain ⟨ht_qs, hcol_qs⟩ := nat_band_eq_of_add_eq hcq_b hcs_b hval_qs
    let t : ℕ := bandIdx p
    let n_lem : ℝ := Real.sqrt 3 * (k : ℝ)
    let m_lem : ℝ := 2 * (4 * (k : ℝ) + 1) / Real.sqrt 3
    have hm_pos : 0 < m_lem := by positivity
    have hn_pos : 0 < n_lem := by positivity
    have hmn : 4 / 3 * n_lem < m_lem := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
      have hs3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
      refine lt_of_mul_lt_mul_right ?_ hs3_pos.le
      have hlhs : (4 / 3 * n_lem) * Real.sqrt 3 = 4 * (k : ℝ) := by
        dsimp only [n_lem]; linear_combination (4 / 3 * (k : ℝ)) * hsq3
      have hrhs : m_lem * Real.sqrt 3 = 8 * (k : ℝ) + 2 := by
        dsimp only [m_lem]; field_simp [hs3_pos.ne']; ring
      rw [hlhs, hrhs]; linarith
    have hmem_geom : ∀ z : ℤ × ℤ, 0 ≤ z.1 → z.1 + z.2 < (n : ℤ) →
        ¬ (M - D ≤ 2 * z.1 + z.2 ∧ 2 * z.1 + z.2 ≤ M + D) → bandIdx z = t →
        triangularPoint z ∈ stripeGlueShift k n t +ᵥ leftStripeRegion n_lem ∨
        triangularPoint z ∈
          stripeGlueShift k n t +ᵥ rightStripeRegion m_lem n_lem := by
      intro z hz1 hzsum hnz hbt
      dsimp only [bandIdx, stripeGlueRefl] at hbt
      split_ifs at hbt with hzL
      · exact Or.inl (leftBand_point_mem_vadd_leftStripeRegion hk hz1 hzL hbt)
      · exact Or.inr (rightBand_point_mem_vadd_rightStripeRegion hk (by omega) (by omega) hbt)
    have hxp := hmem_geom p hp.1 hp.2.2 hmid_p rfl
    have hyq := hmem_geom q hq.1 hq.2.2 hmid_q ht_pq.symm
    have hzs := hmem_geom s hs_mem.1 hs_mem.2.2 hmid_s (ht_pq.trans ht_qs).symm
    have hd := (dist_triangularPoint_eq_iff_latticeRot hpq).mpr (Or.inl rfl)
    rcases band_dichotomy_vadd hm_pos hn_pos hmn (stripeGlueShift k n t)
        (triangularPoint_injective.ne hpq) hd.1 hd.2 hxp hyq hzs with
        ⟨hpL, hqL, hsL⟩ | ⟨hpR, hqR, hsR⟩
    · have hpL' : 2 * p.1 + p.2 < M - D := vadd_leftStripeRegion_imp_lt hpL
      have hqL' : 2 * q.1 + q.2 < M - D := vadd_leftStripeRegion_imp_lt hqL
      have hsL' : 2 * s.1 + s.2 < M - D := vadd_leftStripeRegion_imp_lt hsL
      simp only [bandIdx, hpL', hqL', hsL', ↓reduceIte] at ht_pq ht_qs
      simp only [bandCol, hpL', hqL', hsL', ↓reduceIte] at hcol_pq hcol_qs
      have hqp : p.1 / (k : ℤ) = q.1 / (k : ℤ) := by
        have := Int.ediv_nonneg hp.1 hkZ.le; have := Int.ediv_nonneg hq.1 hkZ.le; omega
      have hsp : p.1 / (k : ℤ) = s.1 / (k : ℤ) := by
        have := Int.ediv_nonneg hp.1 hkZ.le; have := Int.ediv_nonneg hs_mem.1 hkZ.le; omega
      exact stripeBand_no_mono_same_side hk hc₀ hpq rfl hqp hsp hcol_pq hcol_qs
    · have hpR' : M + D < 2 * p.1 + p.2 := vadd_rightStripeRegion_imp_gt hpR
      have hqR' : M + D < 2 * q.1 + q.2 := vadd_rightStripeRegion_imp_gt hqR
      have hsR' : M + D < 2 * s.1 + s.2 := vadd_rightStripeRegion_imp_gt hsR
      have hnpL : ¬ 2 * p.1 + p.2 < M - D := by omega
      have hnqL : ¬ 2 * q.1 + q.2 < M - D := by omega
      have hnsL : ¬ 2 * s.1 + s.2 < M - D := by omega
      simp only [bandIdx, hnpL, hnqL, hnsL, ↓reduceIte] at ht_pq ht_qs
      simp only [bandCol, hnpL, hnqL, hnsL, ↓reduceIte] at hcol_pq hcol_qs
      have hqp : (stripeGlueRefl n q).1 / (k : ℤ) = (stripeGlueRefl n p).1 / (k : ℤ) := by
        have h1 : 0 ≤ (stripeGlueRefl n p).1 / (k : ℤ) :=
          Int.ediv_nonneg (by dsimp only [stripeGlueRefl]; omega) hkZ.le
        have h2 : 0 ≤ (stripeGlueRefl n q).1 / (k : ℤ) :=
          Int.ediv_nonneg (by dsimp only [stripeGlueRefl]; omega) hkZ.le
        omega
      have hsp : (stripeGlueRefl n q).1 / (k : ℤ) = (stripeGlueRefl n s).1 / (k : ℤ) := by
        have h1 : 0 ≤ (stripeGlueRefl n q).1 / (k : ℤ) :=
          Int.ediv_nonneg (by dsimp only [stripeGlueRefl]; omega) hkZ.le
        have h2 : 0 ≤ (stripeGlueRefl n s).1 / (k : ℤ) :=
          Int.ediv_nonneg (by dsimp only [stripeGlueRefl]; omega) hkZ.le
        omega
      have hrefl_ne : stripeGlueRefl n q ≠ stripeGlueRefl n p := by
        intro heq; apply hpq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only [stripeGlueRefl] at h1 h2
        exact Prod.ext (by omega) (by omega)
      have hrefl_rot :
          stripeGlueRefl n s = latticeRotCCW (stripeGlueRefl n q) (stripeGlueRefl n p) := by
        ext
        · simp only [latticeRotCCW_fst, stripeGlueRefl]
          have hs1 : s.1 = p.1 - (q.2 - p.2) := latticeRotCCW_fst p q
          have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
          omega
        · simp only [latticeRotCCW_snd, stripeGlueRefl]
          have hs1 : s.1 = p.1 - (q.2 - p.2) := latticeRotCCW_fst p q
          have hs2 : s.2 = p.2 + (q.1 - p.1) + (q.2 - p.2) := latticeRotCCW_snd p q
          omega
      exact stripeBand_no_mono_same_side hk hc₀ hrefl_ne hrefl_rot hqp hsp
        hcol_pq.symm (hcol_pq.trans hcol_qs)

/-- General stripe-gluing upper bound: for every $k \ge 1$ and $n \in \mathbb{N}$,
$f(n) \le (8k + 1) + (\lfloor n / (2k) \rfloor + 1)\, g(k)$. -/
theorem triangularChromatic_le_stripeGluing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    triangularChromatic n ≤ (8 * k + 1) + (n / (2 * k) + 1) * stripeChromatic k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨cS, hcS_lt, hcS⟩ := exists_isProperStripeColoring_stripeChromatic k
  let c₀ : ℤ × ℤ → ℕ := cS ∘ triangularPoint
  have hc₀ : IsProperStripeCoordsColoring k c₀ :=
    isProperStripeCoordsColoring_comp_triangularPoint.mpr hcS
  have hc₀_lt : ∀ p : ℤ × ℤ, 0 ≤ p.2 → p.2 < (k : ℤ) → c₀ p < stripeChromatic k := fun p h0 hk' ↦
    hcS_lt _ (triangularPoint_mem_triangularStripe.mpr ⟨h0, hk'⟩)
  let c : ℤ × ℤ → ℕ := stripeGlueColor k n (stripeChromatic k) c₀
  have hkZ : (0 : ℤ) < (k : ℤ) := by omega
  have hlt_left : ∀ z : ℤ × ℤ, 0 ≤ z.1 → 2 * z.1 < (n : ℤ) →
      (8 * k + 1) + (z.1 / (k : ℤ)).toNat * stripeChromatic k + c₀ (z.2, z.1 % (k : ℤ)) <
        (8 * k + 1) + (n / (2 * k) + 1) * stripeChromatic k := by
    intro z hz0 hz_lt
    have ht_lt : (z.1 / (k : ℤ)).toNat < n / (2 * k) + 1 :=
      band_index_lt_of_two_mul_lt hk hz0 hz_lt
    have hc₀z : c₀ (z.2, z.1 % (k : ℤ)) < stripeChromatic k :=
      hc₀_lt _ (Int.emod_nonneg _ hkZ.ne') (Int.emod_lt_of_pos _ hkZ)
    have hmul : (z.1 / (k : ℤ)).toNat * stripeChromatic k + stripeChromatic k ≤
        (n / (2 * k) + 1) * stripeChromatic k := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ ht_lt
    omega
  have hlt : ∀ x ∈ triangularRowLattice n,
      (c ∘ invTriangularPoint) x < (8 * k + 1) + (n / (2 * k) + 1) * stripeChromatic k := by
    intro x hx
    rcases mem_triangularRowLattice.mp hx with ⟨p, hp, rfl⟩
    rw [mem_triangularRowCoords] at hp
    simp only [Function.comp_apply, invTriangularPoint_triangularPoint, c, stripeGlueColor,
      stripeGlueRefl]
    split_ifs with hL hM
    · exact hlt_left p hp.1 (by omega)
    · have hmid : (2 * p.1 + p.2 - ((n : ℤ) - 1 - 4 * (k : ℤ))).toNat < 8 * k + 1 := by omega
      omega
    · exact hlt_left ((n : ℤ) - 1 - p.1 - p.2, p.2) (by omega) (by omega)
  exact triangularChromatic_le_iff.mpr ⟨c ∘ invTriangularPoint, hlt,
    isProperTriangularColoring_comp_invTriangularPoint (stripeGluing_isProper hk hc₀ hc₀_lt)⟩

/-- Asymptotic chromatic ratio $\inf_{k \ge 1} f(k) / k$ of the $n$-row triangular lattice. -/
noncomputable def asymptoticChromaticRatio : ℝ :=
  ⨅ k : ℕ+, (triangularChromatic k : ℝ) / (k : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2405_12321.asymptoticChromaticRatio`. -/
theorem asymptoticChromaticRatio_def :
    asymptoticChromaticRatio = ⨅ k : ℕ+, (triangularChromatic k : ℝ) / (k : ℝ) := rfl

private lemma bddBelow_range_triangularChromatic_div :
    BddBelow (Set.range fun k : ℕ+ ↦ (triangularChromatic k : ℝ) / (k : ℝ)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩

/-- For every $k \ge 1$, the asymptotic chromatic ratio satisfies
`asymptoticChromaticRatio` $\le f(k) / k$. -/
theorem asymptoticChromaticRatio_le_triangularChromatic_div {k : ℕ} (hk : 1 ≤ k) :
    asymptoticChromaticRatio ≤ (triangularChromatic k : ℝ) / (k : ℝ) := by
  let k' : ℕ+ := ⟨k, hk⟩
  exact asymptoticChromaticRatio_def ▸ ciInf_le bddBelow_range_triangularChromatic_div k'

private lemma triangularChromatic_div_le_stripeChromatic_div_add {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (triangularChromatic n : ℝ) / (n : ℝ) ≤
      (stripeChromatic k : ℝ) / (2 * (k : ℝ)) +
        (8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)) / (n : ℝ) := by
  have hle : (triangularChromatic n : ℝ) ≤
      (8 * (k : ℝ) + 1) + ((n / (2 * k) : ℕ) + 1) * (stripeChromatic k : ℝ) := by
    exact_mod_cast triangularChromatic_le_stripeGluing hk n
  have hdiv : ((n / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [le_div_iff₀ hk_pos]
    have hnat : (n / (2 * k)) * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hprod : ((n / (2 * k) : ℕ) : ℝ) * (stripeChromatic k : ℝ) ≤
      ((n : ℝ) / (2 * (k : ℝ))) * (stripeChromatic k : ℝ) :=
    mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  have hmul_div : ((n : ℝ) / (2 * (k : ℝ))) * (stripeChromatic k : ℝ) =
      (n : ℝ) * ((stripeChromatic k : ℝ) / (2 * (k : ℝ))) := by ring
  have hcomb : (triangularChromatic n : ℝ) ≤
      (n : ℝ) * ((stripeChromatic k : ℝ) / (2 * (k : ℝ))) +
        (8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)) := by
    linarith
  rw [div_le_iff₀ hn_pos]
  calc
    (triangularChromatic n : ℝ) ≤
        (n : ℝ) * ((stripeChromatic k : ℝ) / (2 * (k : ℝ))) +
          (8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)) := hcomb
    _ = ((stripeChromatic k : ℝ) / (2 * (k : ℝ)) +
          (8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)) / (n : ℝ)) * (n : ℝ) := by
      field_simp [hn_pos.ne']

/-- For every $k \ge 1$, the asymptotic chromatic ratio satisfies
`asymptoticChromaticRatio` $\le g(k) / (2k)$. -/
theorem asymptoticChromaticRatio_le_stripeChromatic_div {k : ℕ} (hk : 1 ≤ k) :
    asymptoticChromaticRatio ≤ (stripeChromatic k : ℝ) / (2 * (k : ℝ)) := by
  by_contra! hlt
  let C : ℝ := 8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)
  let δ : ℝ := asymptoticChromaticRatio - (stripeChromatic k : ℝ) / (2 * (k : ℝ))
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hC : 0 < C := by positivity
  let n : ℕ := Nat.ceil (C / δ) + 1
  have hn : 1 ≤ n := by omega
  have hceil : C / δ ≤ (Nat.ceil (C / δ) : ℝ) := Nat.le_ceil _
  have hn_gt : C / δ < (n : ℝ) := by
    have : (n : ℝ) = (Nat.ceil (C / δ) : ℝ) + 1 := by push_cast [n]; ring
    linarith
  have hCn : C / (n : ℝ) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr
    (by have := (div_lt_iff₀ hδ).mp hn_gt; linarith)
  have h1 := asymptoticChromaticRatio_le_triangularChromatic_div hn
  have h2 := triangularChromatic_div_le_stripeChromatic_div_add hk hn
  dsimp only [C, δ] at hCn
  linarith

/-- Convergence of the chromatic density $f(n) / n$ to `asymptoticChromaticRatio` as
$n \to \infty$. -/
theorem tendsto_triangularChromatic_div :
    Filter.Tendsto (fun n : ℕ ↦ (triangularChromatic n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds asymptoticChromaticRatio) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinf_lt : asymptoticChromaticRatio < asymptoticChromaticRatio + ε / 2 := by linarith
  obtain ⟨k, hk_lt⟩ := exists_lt_of_ciInf_lt (asymptoticChromaticRatio_def ▸ hinf_lt)
  rw [← asymptoticChromaticRatio_def] at hk_lt
  let C : ℝ := 8 * (k : ℝ) + 1 + 2 * (triangularChromatic k : ℝ)
  have hC : 0 < C := by positivity
  let N : ℕ := Nat.ceil (2 * C / ε) + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_gt : 2 * C / ε < (n : ℝ) := by
    have hceil : 2 * C / ε ≤ (Nat.ceil (2 * C / ε) : ℝ) := Nat.le_ceil _
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN_eq : (N : ℝ) = (Nat.ceil (2 * C / ε) : ℝ) + 1 := by push_cast [N]; ring
    linarith
  have hCn : C / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hlow : asymptoticChromaticRatio ≤ (triangularChromatic n : ℝ) / (n : ℝ) :=
    asymptoticChromaticRatio_le_triangularChromatic_div hn1
  have hsg : (stripeChromatic k : ℝ) ≤ 2 * (triangularChromatic k : ℝ) := by
    exact_mod_cast stripeChromatic_le_two_mul_triangularChromatic (k : ℕ)
  have hup_gluing := triangularChromatic_div_le_stripeChromatic_div_add k.pos hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsg_div :
      (stripeChromatic k : ℝ) / (2 * (k : ℝ)) ≤ (triangularChromatic k : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith
  have hC_ge : (8 * (k : ℝ) + 1 + (stripeChromatic k : ℝ)) / (n : ℝ) ≤ C / (n : ℝ) :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hn_pos.le
  have hup : (triangularChromatic n : ℝ) / (n : ℝ) < asymptoticChromaticRatio + ε := by
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic upper bound $\lim_{n \to \infty} f(n) / n \le 1 / 3$, derived from $g(6) \le 4$. -/
theorem asymptoticChromaticRatio_le_one_third : asymptoticChromaticRatio ≤ 1 / 3 := by
  have h1 : asymptoticChromaticRatio ≤ (stripeChromatic 6 : ℝ) / (2 * (6 : ℝ)) :=
    asymptoticChromaticRatio_le_stripeChromatic_div (by decide : 1 ≤ 6)
  have h2 : (stripeChromatic 6 : ℝ) ≤ 4 := by exact_mod_cast stripeChromatic_six_le_four
  linarith

/-- Existence form of the asymptotic chromatic upper bound: there exists $L \le 1 / 3$ such that
$\lim_{n \to \infty} f(n) / n = L$. -/
theorem exists_tendsto_triangularChromatic_div_le_one_third :
    ∃ L : ℝ, L ≤ 1 / 3 ∧
      Filter.Tendsto (fun n : ℕ ↦ (triangularChromatic n : ℝ) / (n : ℝ)) Filter.atTop (nhds L) :=
  ⟨asymptoticChromaticRatio, asymptoticChromaticRatio_le_one_third, tendsto_triangularChromatic_div⟩

end Papers.arxiv_2405_12321
