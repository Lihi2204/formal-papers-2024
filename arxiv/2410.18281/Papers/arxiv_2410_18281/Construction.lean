module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Emma Hogan, Freddie
   Illingworth, Lukas Michel, Julien Portier, Jun Yan, "Exponential odd-distance sets under the
   Manhattan metric", arXiv:2410.18281 (v1), https://arxiv.org/abs/2410.18281. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18281.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exponential Lower Bound Construction for Manhattan Odd-Distance Sets

Inductive half-integer lattice construction of $\ell_1$-odd-distance sets of cardinality $2^n$ in
$\mathbb{R}^n$, establishing $\mathrm{odd}_1(n) \ge 2^n$, following Section 2 of
Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth, Lukas Michel, Julien Portier, and Jun Yan,
*Exponential Odd-Distance Sets under the Manhattan Metric*
(`main.tex`).

## Main declarations

* **Section 1 — Planar half-integer splitting (`PiLp`)**:
  - `PiLp.exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet`: every half-integer
    $x \in \frac{1}{2} \cdot \mathbb{Z}$ splits as the coordinate sum of a two-point Manhattan
    odd-distance set $P \subseteq (\frac{1}{2} \cdot \mathbb{Z})^2$ whose coordinates lie in
    $[\frac{x}{2} - \frac{1}{2}, \frac{x}{2} + \frac{1}{2}]$.
* **Section 2 — Inductive coordinate-spacing and dimension-splitting step (`PiLp`)**:
  - `PiLp.exists_halfIntGrid_succ_isOddDistanceSet_two_mul_ncard`: for $n > 0$, any Manhattan
    odd-distance set $P \subseteq (\frac{1}{2} \cdot \mathbb{Z})^n$ lifts to a Manhattan
    odd-distance set $Q \subseteq (\frac{1}{2} \cdot \mathbb{Z})^{n + 1}$ with
    $|Q| = 2 |P|$.
* **Section 3 — Exponential lower bounds on $\mathrm{odd}_1(n)$ (`PiLp`)**:
  - `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos`,
    `PiLp.two_pow_le_manhattanOddDistanceNumber_of_pos`,
    `PiLp.two_pow_le_oddDistanceNumber_one_of_pos`,
    `PiLp.two_pow_le_oddDistanceNumber_and_exists_halfIntGrid`: for every positive integer $n$,
    $(\frac{1}{2} \cdot \mathbb{Z})^n$ contains a Manhattan odd-distance set of size $2^n$, so
    $\mathrm{odd}_1(n) \ge 2^n$.
  - `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow`,
    `PiLp.two_pow_le_manhattanOddDistanceNumber`,
    `PiLp.two_pow_le_oddDistanceNumber_one`: unrestricted generalizations valid for all
    $n \in \mathbb{N}$ (including $n = 0$).
* **Section 4 — Explicit non-equilateral planar benchmark witness (`PiLp`)**:
  - `PiLp.planarHalfIntFour`, `PiLp.planarHalfIntFour_def`, `PiLp.mem_planarHalfIntFour`,
    `PiLp.planarHalfIntFour_spec`: the explicit four-point set
    $\{(\frac{1}{2}, -\frac{1}{2}), (0, 0), (2, 1), (\frac{3}{2}, \frac{3}{2})\} \subseteq
    (\frac{1}{2} \cdot \mathbb{Z})^2$, which is a non-equilateral Manhattan odd-distance set of
    cardinality $4$.

## Source correspondence

* `main.tex`:
  - Lemma 4 (`lem:dim2`, lines 437–451):
    `PiLp.exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet`.
  - Theorem 1 (`thm:main`, lines 411–414, 457–498):
    `PiLp.exists_halfIntGrid_succ_isOddDistanceSet_two_mul_ncard`,
    `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos`,
    `PiLp.two_pow_le_manhattanOddDistanceNumber_of_pos`,
    `PiLp.two_pow_le_oddDistanceNumber_one_of_pos`,
    `PiLp.two_pow_le_oddDistanceNumber_and_exists_halfIntGrid`,
    `PiLp.exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow`,
    `PiLp.two_pow_le_manhattanOddDistanceNumber`,
    `PiLp.two_pow_le_oddDistanceNumber_one`,
    `PiLp.planarHalfIntFour`, `PiLp.planarHalfIntFour_spec`.
-/

public section

namespace Papers.arxiv_2410_18281

namespace PiLp

/-! ### Section 1: Planar Half-Integer Splitting -/

/-- Construct a two-point subset of $(\frac{1}{2} \cdot \mathbb{Z})^2$ from four half-integer
coordinates whose two pairs sum to `x`, sit inside `[x / 2 - 1 / 2, x / 2 + 1 / 2]`, and lie at
Manhattan distance `1`. -/
private lemma exists_pair_halfIntGrid_two_of_coords {x a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : a₀ ∈ Real.halfIntSet) (ha₁ : a₁ ∈ Real.halfIntSet)
    (hb₀ : b₀ ∈ Real.halfIntSet) (hb₁ : b₁ ∈ Real.halfIntSet)
    (hsum_a : a₀ + a₁ = x) (hsum_b : b₀ + b₁ = x)
    (hdist : |a₀ - b₀| + |a₁ - b₁| = 1)
    (ha₀_lo : x / 2 - 1 / 2 ≤ a₀) (ha₀_hi : a₀ ≤ x / 2 + 1 / 2)
    (ha₁_lo : x / 2 - 1 / 2 ≤ a₁) (ha₁_hi : a₁ ≤ x / 2 + 1 / 2)
    (hb₀_lo : x / 2 - 1 / 2 ≤ b₀) (hb₀_hi : b₀ ≤ x / 2 + 1 / 2)
    (hb₁_lo : x / 2 - 1 / 2 ≤ b₁) (hb₁_hi : b₁ ≤ x / 2 + 1 / 2) :
    ∃ P : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ),
      P ⊆ halfIntGrid 2 ∧
      Set.IsOddDistanceSet P ∧
      P.ncard = 2 ∧
      ∀ p ∈ P, p 0 + p 1 = x ∧ ∀ i : Fin 2, x / 2 - 1 / 2 ≤ p i ∧ p i ≤ x / 2 + 1 / 2 := by
  let p₀ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![a₀, a₁]
  let p₁ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![b₀, b₁]
  have hp_dist : dist p₀ p₁ = 1 := by
    rw [manhattan_dist_eq_sum, Fin.sum_univ_two]
    exact hdist
  have hp_ne : p₀ ≠ p₁ := by
    intro heq
    rw [heq, dist_self] at hp_dist
    norm_num at hp_dist
  refine ⟨{p₀, p₁}, ?_, ?_, Set.ncard_pair hp_ne, ?_⟩
  · intro p hp
    rw [mem_halfIntGrid, Fin.forall_fin_two]
    rcases hp with rfl | rfl
    · exact ⟨ha₀, ha₁⟩
    · exact ⟨hb₀, hb₁⟩
  · exact Set.isOddDistanceSet_pair_iff.mpr (Or.inr ⟨1, odd_one, by simpa using hp_dist⟩)
  · intro p hp
    rcases hp with rfl | rfl
    · exact ⟨hsum_a, Fin.forall_fin_two.mpr ⟨⟨ha₀_lo, ha₀_hi⟩, ⟨ha₁_lo, ha₁_hi⟩⟩⟩
    · exact ⟨hsum_b, Fin.forall_fin_two.mpr ⟨⟨hb₀_lo, hb₀_hi⟩, ⟨hb₁_lo, hb₁_hi⟩⟩⟩

/-- For every half-integer $x \in \frac{1}{2} \cdot \mathbb{Z}$, there exists a two-point Manhattan
odd-distance set $P \subseteq (\frac{1}{2} \cdot \mathbb{Z})^2$ such that the two coordinates of
each point in $P$ sum to $x$ and every coordinate lies in $[\frac{x}{2} - \frac{1}{2},
\frac{x}{2} + \frac{1}{2}]$. -/
theorem exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet {x : ℝ}
    (hx : x ∈ Real.halfIntSet) :
    ∃ P : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ),
      P ⊆ halfIntGrid 2 ∧
      Set.IsOddDistanceSet P ∧
      P.ncard = 2 ∧
      ∀ p ∈ P, p 0 + p 1 = x ∧ ∀ i : Fin 2, x / 2 - 1 / 2 ≤ p i ∧ p i ≤ x / 2 + 1 / 2 := by
  rcases Real.mem_halfIntSet_iff_exists_int_or_add_half.mp hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h₁ : (k : ℝ) / 2 + 1 / 2 ∈ Real.halfIntSet := by
      convert Real.div_two_mem_halfIntSet (k + 1) using 1
      push_cast
      ring
    have h₂ : (k : ℝ) / 2 - 1 / 2 ∈ Real.halfIntSet := by
      convert Real.div_two_mem_halfIntSet (k - 1) using 1
      push_cast
      ring
    have h₃ : (k : ℝ) / 2 ∈ Real.halfIntSet := Real.div_two_mem_halfIntSet k
    refine exists_pair_halfIntGrid_two_of_coords h₁ h₂ h₃ h₃ (by ring) (by ring) ?_
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hsub₁ : ((k : ℝ) / 2 + 1 / 2) - (k : ℝ) / 2 = 1 / 2 := by ring
    have hsub₂ : ((k : ℝ) / 2 - 1 / 2) - (k : ℝ) / 2 = -(1 / 2) := by ring
    rw [hsub₁, hsub₂]
    norm_num
  · set x : ℝ := (k : ℝ) + 1 / 2
    have h₁ : x / 2 + 1 / 4 ∈ Real.halfIntSet := by
      convert Real.div_two_mem_halfIntSet (k + 1) using 1
      push_cast
      ring
    have h₂ : x / 2 - 1 / 4 ∈ Real.halfIntSet := by
      convert Real.div_two_mem_halfIntSet k using 1
      ring
    refine exists_pair_halfIntGrid_two_of_coords h₁ h₂ h₂ h₁ (by ring) (by ring) ?_
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hsub₁ : (x / 2 + 1 / 4) - (x / 2 - 1 / 4) = 1 / 2 := by ring
    have hsub₂ : (x / 2 - 1 / 4) - (x / 2 + 1 / 4) = -(1 / 2) := by ring
    rw [hsub₁, hsub₂]
    norm_num

/-! ### Section 2: Inductive Coordinate-Spacing and Dimension-Splitting Step -/

/-- Adding an even integer `2 * m` to an odd integer preserves oddness. -/
private lemma odd_add_two_mul {k m : ℤ} (hk : Odd k) : Odd (k + 2 * m) := by
  rcases hk with ⟨a, rfl⟩
  exact ⟨a + m, by ring⟩

/-- Splice a two-dimensional head vector `c` and the tail coordinates of a `(d + 1)`-dimensional
vector `p` into a `(d + 2)`-dimensional Manhattan vector. -/
private noncomputable def spliceHeadTwo {d : ℕ} (c : PiLp 1 fun _ : Fin 2 ↦ ℝ)
    (p : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ) : PiLp 1 fun _ : Fin (d + 2) ↦ ℝ :=
  WithLp.toLp 1 (Fin.cons (c 0) (Fin.cons (c 1) fun t : Fin d ↦ p t.succ))

private lemma spliceHeadTwo_zero {d : ℕ} (c : PiLp 1 fun _ : Fin 2 ↦ ℝ)
    (p : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ) :
    spliceHeadTwo c p 0 = c 0 :=
  rfl

private lemma spliceHeadTwo_one {d : ℕ} (c : PiLp 1 fun _ : Fin 2 ↦ ℝ)
    (p : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ) :
    spliceHeadTwo c p 1 = c 1 :=
  rfl

private lemma spliceHeadTwo_succ_succ {d : ℕ} (c : PiLp 1 fun _ : Fin 2 ↦ ℝ)
    (p : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ) (t : Fin d) :
    spliceHeadTwo c p t.succ.succ = p t.succ :=
  rfl

private lemma dist_spliceHeadTwo {d : ℕ} (c₁ c₂ : PiLp 1 fun _ : Fin 2 ↦ ℝ)
    (p₁ p₂ : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ) :
    dist (spliceHeadTwo c₁ p₁) (spliceHeadTwo c₂ p₂) =
      dist c₁ c₂ + ∑ t : Fin d, |p₁ t.succ - p₂ t.succ| := by
  rw [manhattan_dist_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, manhattan_dist_eq_sum,
    Fin.sum_univ_two]
  simp only [spliceHeadTwo_zero, spliceHeadTwo_succ_succ, add_assoc]
  rfl

private lemma mem_halfIntGrid_spliceHeadTwo {d : ℕ} {c : PiLp 1 fun _ : Fin 2 ↦ ℝ}
    {p : PiLp 1 fun _ : Fin (d + 1) ↦ ℝ} (hc : c ∈ halfIntGrid 2)
    (hp : p ∈ halfIntGrid (d + 1)) :
    spliceHeadTwo c p ∈ halfIntGrid (d + 2) := by
  rw [mem_halfIntGrid, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨mem_halfIntGrid.mp hc 0, mem_halfIntGrid.mp hc 1,
    fun t ↦ mem_halfIntGrid.mp hp t.succ⟩

/-- Extract an explicit `Bool`-indexed pair of distinct planar half-integer vectors from a
two-element set produced by `exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet`. -/
private lemma exists_bool_pair_halfIntGrid_two {b : ℝ} (hb : b ∈ Real.halfIntSet) :
    ∃ c : Bool → PiLp 1 fun _ : Fin 2 ↦ ℝ,
      c false ≠ c true ∧
      (∀ s : Bool, c s ∈ halfIntGrid 2) ∧
      (∃ z : ℤ, Odd z ∧ dist (c false) (c true) = (z : ℝ)) ∧
      (∀ s : Bool, c s 0 + c s 1 = b) ∧
      ∀ (s : Bool) (r : Fin 2), b / 2 - 1 / 2 ≤ c s r ∧ c s r ≤ b / 2 + 1 / 2 := by
  obtain ⟨C, hC_grid, hC_odd, hC_card, hC_props⟩ :=
    exists_halfIntGrid_two_isOddDistanceSet_of_mem_halfIntSet hb
  obtain ⟨u₀, u₁, hne, rfl⟩ := Set.ncard_eq_two.mp hC_card
  have hu₀ : u₀ ∈ ({u₀, u₁} : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ)) := Set.mem_insert u₀ {u₁}
  have hu₁ : u₁ ∈ ({u₀, u₁} : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ)) :=
    Set.mem_insert_of_mem u₀ rfl
  refine ⟨fun s ↦ cond s u₁ u₀, hne, ?_, Set.isOddDistanceSet_def.mp hC_odd hu₀ hu₁ hne, ?_, ?_⟩
  · rintro (_ | _)
    · exact hC_grid hu₀
    · exact hC_grid hu₁
  · rintro (_ | _)
    · exact (hC_props u₀ hu₀).1
    · exact (hC_props u₁ hu₁).1
  · rintro (_ | _) r
    · exact (hC_props u₀ hu₀).2 r
    · exact (hC_props u₁ hu₁).2 r

/-- For any positive dimension `n` and any Manhattan odd-distance set
$P \subseteq (\frac{1}{2} \cdot \mathbb{Z})^n$, spacing out the first coordinate by even integers
in nondecreasing order and splitting it via two-dimensional half-integer pairs produces a Manhattan
odd-distance set $Q \subseteq (\frac{1}{2} \cdot \mathbb{Z})^{n + 1}$ of cardinality
$2 \cdot |P|$. -/
theorem exists_halfIntGrid_succ_isOddDistanceSet_two_mul_ncard {n : ℕ} (hn : 0 < n)
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP_grid : P ⊆ halfIntGrid n)
    (hP_odd : Set.IsOddDistanceSet P) :
    ∃ Q : Set (PiLp 1 fun _ : Fin (n + 1) ↦ ℝ),
      Q ⊆ halfIntGrid (n + 1) ∧ Set.IsOddDistanceSet Q ∧ Q.ncard = 2 * P.ncard := by
  classical
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ d =>
    have hfin : P.Finite := hP_odd.finite
    let N : ℕ := hfin.toFinset.card
    let e₀ : Fin N ≃ hfin.toFinset :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
    let p₀ : Fin N → PiLp 1 fun _ : Fin (d + 1) ↦ ℝ := fun i ↦ (e₀ i).val
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun i : Fin N ↦ p₀ i 0
    let p : Fin N → PiLp 1 fun _ : Fin (d + 1) ↦ ℝ := fun i ↦ p₀ (σ i)
    have hp_mem : ∀ i : Fin N, p i ∈ P := fun i ↦ hfin.mem_toFinset.mp (e₀ (σ i)).property
    have hp_inj : Function.Injective p := fun i j hij ↦
      σ.injective (e₀.injective (Subtype.ext hij))
    have hp_mono : Monotone fun i : Fin N ↦ p i 0 :=
      Tuple.monotone_sort fun i : Fin N ↦ p₀ i 0
    let b : Fin N → ℝ := fun i ↦ p i 0 + 2 * (i.val : ℝ)
    have hb_grid : ∀ i : Fin N, b i ∈ Real.halfIntSet := fun i ↦ by
      have hp0 : p i 0 ∈ Real.halfIntSet := mem_halfIntGrid.mp (hP_grid (hp_mem i)) 0
      have h2i : (2 * (i.val : ℝ)) ∈ Real.halfIntSet := by
        convert Real.natCast_mem_halfIntSet (2 * i.val) using 1
        push_cast
        ring
      exact Real.add_mem_halfIntSet hp0 h2i
    have hb_gap : ∀ ⦃i j : Fin N⦄, i < j → b i + 2 ≤ b j := fun i j hij ↦ by
      have hij_nat : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
      have hij_real : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij_nat
      have hp_le : p i 0 ≤ p j 0 := hp_mono hij.le
      dsimp only [b]
      linarith
    choose c hc_ne hc_grid hc_odd hc_sum hc_bounds using
      fun i : Fin N ↦ exists_bool_pair_halfIntGrid_two (hb_grid i)
    let q : Fin N × Bool → PiLp 1 fun _ : Fin (d + 2) ↦ ℝ :=
      fun ⟨i, r⟩ ↦ spliceHeadTwo (c i r) (p i)
    have hq_inj : Function.Injective q := by
      rintro ⟨i, r⟩ ⟨j, s⟩ heq
      have h0 : c i r 0 = c j s 0 := by
        simpa [q, spliceHeadTwo_zero] using congr_arg (fun v ↦ v 0) heq
      have h1 : c i r 1 = c j s 1 := by
        simpa [q, spliceHeadTwo_one] using congr_arg (fun v ↦ v 1) heq
      have hbij : b i = b j := by
        rw [← hc_sum i r, ← hc_sum j s, h0, h1]
      have hij : i = j := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · linarith [hb_gap hlt]
        · rfl
        · linarith [hb_gap hgt]
      subst hij
      have hcrs : c i r = c i s := by
        ext t
        fin_cases t
        · exact h0
        · exact h1
      cases r <;> cases s
      · rfl
      · exact (hc_ne i hcrs).elim
      · exact (hc_ne i hcrs.symm).elim
      · rfl
    have hq_lt_odd : ∀ ⦃i j : Fin N⦄, i < j → ∀ (r s : Bool),
        ∃ z : ℤ, Odd z ∧ dist (q (i, r)) (q (j, s)) = (z : ℝ) := by
      intro i j hij r s
      have hcoord_le : ∀ t : Fin 2, c i r t ≤ c j s t := fun t ↦ by
        have hi_hi : c i r t ≤ b i / 2 + 1 / 2 := (hc_bounds i r t).2
        have hj_lo : b j / 2 - 1 / 2 ≤ c j s t := (hc_bounds j s t).1
        have hgap := hb_gap hij
        linarith
      have hc_dist : dist (c i r) (c j s) = b j - b i := by
        rw [manhattan_dist_eq_sum, Fin.sum_univ_two,
          abs_of_nonpos (sub_nonpos.mpr (hcoord_le 0)),
          abs_of_nonpos (sub_nonpos.mpr (hcoord_le 1)),
          ← hc_sum j s, ← hc_sum i r]
        ring
      have hp0_abs : |p i 0 - p j 0| = p j 0 - p i 0 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hp_mono hij.le))]
        ring
      have hq_dist_eq :
          dist (q (i, r)) (q (j, s)) = dist (p i) (p j) + 2 * ((j.val : ℝ) - (i.val : ℝ)) := by
        rw [dist_spliceHeadTwo, hc_dist, manhattan_dist_eq_sum (p i) (p j), Fin.sum_univ_succ,
          hp0_abs]
        dsimp only [b]
        ring
      obtain ⟨k, hk, hdist_p⟩ :=
        Set.isOddDistanceSet_def.mp hP_odd (hp_mem i) (hp_mem j) (hp_inj.ne hij.ne)
      refine ⟨k + 2 * ((j.val : ℤ) - (i.val : ℤ)), odd_add_two_mul hk, ?_⟩
      rw [hq_dist_eq, hdist_p]
      push_cast
      ring
    refine ⟨Set.range q, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨i, r⟩, rfl⟩
      exact mem_halfIntGrid_spliceHeadTwo (hc_grid i r) (hP_grid (hp_mem i))
    · rw [Set.isOddDistanceSet_range_iff hq_inj]
      rintro ⟨i, r⟩ ⟨j, s⟩ hne
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hq_lt_odd hij r s
      · have hrs : r ≠ s := fun h ↦ hne (Prod.ext rfl h)
        have hdist_same : dist (q (i, r)) (q (i, s)) = dist (c i r) (c i s) := by
          simp [q, dist_spliceHeadTwo]
        obtain ⟨z, hz, hcd⟩ := hc_odd i
        cases r <;> cases s
        · exact (hrs rfl).elim
        · exact ⟨z, hz, hdist_same.trans hcd⟩
        · exact ⟨z, hz, hdist_same.trans ((dist_comm _ _).trans hcd)⟩
        · exact (hrs rfl).elim
      · obtain ⟨z, hz, hzd⟩ := hq_lt_odd hji s r
        exact ⟨z, hz, (dist_comm _ _).trans hzd⟩
    · rw [Set.ncard_range_of_injective hq_inj, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Nat.mul_comm, Set.ncard_eq_toFinset_card P hfin]

/-! ### Section 3: Exponential Lower Bounds on $\mathrm{odd}_1(n)$ -/

/-- For every positive integer `n`, the half-integer lattice $(\frac{1}{2} \cdot \mathbb{Z})^n$
contains a Manhattan odd-distance set of cardinality $2^n$. -/
theorem exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      P ⊆ halfIntGrid n ∧ Set.IsOddDistanceSet P ∧ P.ncard = 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    let p₁ : PiLp 1 fun _ : Fin 1 ↦ ℝ := WithLp.toLp 1 ![1]
    have hp_dist : dist (0 : PiLp 1 fun _ : Fin 1 ↦ ℝ) p₁ = 1 := by
      rw [manhattan_dist_eq_sum, Fin.sum_univ_one]
      norm_num [p₁]
    have hp_ne : (0 : PiLp 1 fun _ : Fin 1 ↦ ℝ) ≠ p₁ := by
      intro heq
      rw [heq, dist_self] at hp_dist
      norm_num at hp_dist
    refine ⟨{0, p₁}, ?_, ?_, by simpa using Set.ncard_pair hp_ne⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact zero_mem_halfIntGrid 1
      · rw [mem_halfIntGrid, Fin.forall_fin_one]
        exact Real.one_mem_halfIntSet
    · exact Set.isOddDistanceSet_pair_iff.mpr (Or.inr ⟨1, odd_one, by simpa using hp_dist⟩)
  | succ k hk ih =>
    obtain ⟨P, hP_grid, hP_odd, hP_card⟩ := ih
    obtain ⟨Q, hQ_grid, hQ_odd, hQ_card⟩ :=
      exists_halfIntGrid_succ_isOddDistanceSet_two_mul_ncard hk hP_grid hP_odd
    exact ⟨Q, hQ_grid, hQ_odd, by rw [hQ_card, hP_card, pow_succ']⟩

/-- For every positive integer `n`, the maximum size $\mathrm{odd}_1(n)$ of a Manhattan
odd-distance set in $\mathbb{R}^n$ satisfies $2^n \le \mathrm{odd}_1(n)$. -/
theorem two_pow_le_manhattanOddDistanceNumber_of_pos {n : ℕ} (hn : 0 < n) :
    2 ^ n ≤ manhattanOddDistanceNumber n := by
  obtain ⟨P, _, hP_odd, hP_card⟩ := exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos hn
  exact hP_card ▸ ncard_le_manhattanOddDistanceNumber hP_odd

/-- For every positive integer `n`, the $\mathbb{N}_\infty$-valued Manhattan odd-distance number
satisfies $2^n \le \mathrm{odd}_1(n)$. -/
theorem two_pow_le_oddDistanceNumber_one_of_pos {n : ℕ} (hn : 0 < n) :
    (2 : ℕ∞) ^ n ≤ oddDistanceNumber 1 n := by
  rw [← coe_manhattanOddDistanceNumber]
  exact_mod_cast two_pow_le_manhattanOddDistanceNumber_of_pos hn

/-- Combined exponential lower bound for positive dimensions `n`: $\mathrm{odd}_1(n) \ge 2^n$ (in
both `ℕ∞` and `ℕ`) witnessed by a Manhattan odd-distance subset of
$(\frac{1}{2} \cdot \mathbb{Z})^n$ of cardinality $2^n$. -/
theorem two_pow_le_oddDistanceNumber_and_exists_halfIntGrid {n : ℕ} (hn : 0 < n) :
    (2 : ℕ∞) ^ n ≤ oddDistanceNumber 1 n ∧
      2 ^ n ≤ manhattanOddDistanceNumber n ∧
      ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
        P ⊆ halfIntGrid n ∧ Set.IsOddDistanceSet P ∧ P.ncard = 2 ^ n :=
  ⟨two_pow_le_oddDistanceNumber_one_of_pos hn,
    two_pow_le_manhattanOddDistanceNumber_of_pos hn,
    exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos hn⟩

/-- For every dimension $n \in \mathbb{N}$ (including $n = 0$), the half-integer lattice
$(\frac{1}{2} \cdot \mathbb{Z})^n$ contains a Manhattan odd-distance set of cardinality $2^n$. -/
theorem exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow (n : ℕ) :
    ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      P ⊆ halfIntGrid n ∧ Set.IsOddDistanceSet P ∧ P.ncard = 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{0}, ?_, Set.isOddDistanceSet_singleton 0, by simp⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact zero_mem_halfIntGrid 0
  · exact exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow_of_pos hn

/-- For every dimension $n \in \mathbb{N}$, the Manhattan odd-distance number satisfies
$2^n \le \mathrm{odd}_1(n)$. -/
theorem two_pow_le_manhattanOddDistanceNumber (n : ℕ) :
    2 ^ n ≤ manhattanOddDistanceNumber n := by
  obtain ⟨P, _, hP_odd, hP_card⟩ := exists_halfIntGrid_isOddDistanceSet_ncard_eq_two_pow n
  exact hP_card ▸ ncard_le_manhattanOddDistanceNumber hP_odd

/-- For every dimension $n \in \mathbb{N}$, the $\mathbb{N}_\infty$-valued Manhattan odd-distance
number satisfies $2^n \le \mathrm{odd}_1(n)$. -/
theorem two_pow_le_oddDistanceNumber_one (n : ℕ) :
    (2 : ℕ∞) ^ n ≤ oddDistanceNumber 1 n := by
  rw [← coe_manhattanOddDistanceNumber]
  exact_mod_cast two_pow_le_manhattanOddDistanceNumber n

/-! ### Section 4: Explicit Non-Equilateral Planar Benchmark Witness -/

/-- Explicit four-point subset
$\{(\frac{1}{2}, -\frac{1}{2}), (0, 0), (2, 1), (\frac{3}{2}, \frac{3}{2})\} \subseteq
(\frac{1}{2} \cdot \mathbb{Z})^2$ produced by applying the dimension-splitting construction to
$\{0, 1\} \subseteq \mathbb{R}^1$. -/
noncomputable def planarHalfIntFour : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ) :=
  {WithLp.toLp 1 ![1 / 2, -1 / 2],
   WithLp.toLp 1 ![0, 0],
   WithLp.toLp 1 ![2, 1],
   WithLp.toLp 1 ![3 / 2, 3 / 2]}

/-- Definitional equality for `PiLp.planarHalfIntFour`. -/
theorem planarHalfIntFour_def :
    planarHalfIntFour =
      {WithLp.toLp 1 ![1 / 2, -1 / 2],
       WithLp.toLp 1 ![0, 0],
       WithLp.toLp 1 ![2, 1],
       WithLp.toLp 1 ![3 / 2, 3 / 2]} := by
  rw [planarHalfIntFour]

/-- Membership characterization for `PiLp.planarHalfIntFour`. -/
@[simp, grind =]
theorem mem_planarHalfIntFour {x : PiLp 1 fun _ : Fin 2 ↦ ℝ} :
    x ∈ planarHalfIntFour ↔
      x = WithLp.toLp 1 ![1 / 2, -1 / 2] ∨
        x = WithLp.toLp 1 ![0, 0] ∨
        x = WithLp.toLp 1 ![2, 1] ∨
        x = WithLp.toLp 1 ![3 / 2, 3 / 2] := by
  rw [planarHalfIntFour_def]
  simp

/-- `PiLp.planarHalfIntFour` lies in the planar half-integer lattice
$(\frac{1}{2} \cdot \mathbb{Z})^2$, is a Manhattan odd-distance set of cardinality `4`, and is not
equilateral (realizing both odd distances `1` and `3`). -/
theorem planarHalfIntFour_spec :
    planarHalfIntFour ⊆ halfIntGrid 2 ∧
      Set.IsOddDistanceSet planarHalfIntFour ∧
      planarHalfIntFour.ncard = 4 ∧
      ¬ Set.IsEquilateral planarHalfIntFour := by
  let u₀ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![1 / 2, -1 / 2]
  let u₁ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![0, 0]
  let u₂ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![2, 1]
  let u₃ : PiLp 1 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 1 ![3 / 2, 3 / 2]
  let f : Fin 4 → PiLp 1 fun _ : Fin 2 ↦ ℝ := ![u₀, u₁, u₂, u₃]
  have hrange : planarHalfIntFour = Set.range f := by
    ext x
    simp only [planarHalfIntFour_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    tauto
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h0 : f i 0 = f j 0 := congr_arg (fun v ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [f, u₀, u₁, u₂, u₃] at h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrange]
    rintro _ ⟨i, rfl⟩
    rw [mem_halfIntGrid, Fin.forall_fin_two]
    fin_cases i
    · exact ⟨Real.mem_halfIntSet.mpr ⟨1, by norm_num [f, u₀]⟩,
        Real.mem_halfIntSet.mpr ⟨-1, by norm_num [f, u₀]⟩⟩
    · exact ⟨Real.mem_halfIntSet.mpr ⟨0, by norm_num [f, u₁]⟩,
        Real.mem_halfIntSet.mpr ⟨0, by norm_num [f, u₁]⟩⟩
    · exact ⟨Real.mem_halfIntSet.mpr ⟨4, by norm_num [f, u₂]⟩,
        Real.mem_halfIntSet.mpr ⟨2, by norm_num [f, u₂]⟩⟩
    · exact ⟨Real.mem_halfIntSet.mpr ⟨3, by norm_num [f, u₃]⟩,
        Real.mem_halfIntSet.mpr ⟨3, by norm_num [f, u₃]⟩⟩
  · rw [hrange, Set.isOddDistanceSet_range_iff hf_inj]
    intro i j hij
    have hdist_odd : ∀ d : ℝ, d = 1 ∨ d = 3 → ∃ k : ℤ, Odd k ∧ d = (k : ℝ) := by
      rintro d (rfl | rfl)
      · exact ⟨1, odd_one, by norm_num⟩
      · exact ⟨3, ⟨1, by ring⟩, by norm_num⟩
    apply hdist_odd
    rw [manhattan_dist_eq_sum, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [f, u₀, u₁, u₂, u₃]
  · rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro heq
    have hu₀_mem : u₀ ∈ planarHalfIntFour := by
      rw [planarHalfIntFour_def]
      exact Set.mem_insert _ _
    have hu₁_mem : u₁ ∈ planarHalfIntFour := by
      rw [planarHalfIntFour_def]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hu₂_mem : u₂ ∈ planarHalfIntFour := by
      rw [planarHalfIntFour_def]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h01_ne : u₀ ≠ u₁ := fun h ↦ by
      have h0 : u₀ 0 = u₁ 0 := congr_arg (fun v ↦ v 0) h
      norm_num [u₀, u₁] at h0
    have h02_ne : u₀ ≠ u₂ := fun h ↦ by
      have h0 : u₀ 0 = u₂ 0 := congr_arg (fun v ↦ v 0) h
      norm_num [u₀, u₂] at h0
    have hd_eq : dist u₀ u₁ = dist u₀ u₂ :=
      Set.isEquilateral_iff_forall_dist_eq.mp heq hu₀_mem hu₁_mem hu₀_mem hu₂_mem h01_ne h02_ne
    rw [manhattan_dist_eq_sum, manhattan_dist_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hd_eq
    norm_num [u₀, u₁, u₂] at hd_eq

end PiLp

end Papers.arxiv_2410_18281

end
