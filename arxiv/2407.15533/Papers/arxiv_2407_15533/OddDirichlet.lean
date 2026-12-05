module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Dirichlet

/-!
# Self-Repellent Branching Random Walk: Odd-Lattice Tree Dirichlet Solution

Exact solution, asymptotic expansion, $\varepsilon$-separation, and two-sided spread-out cost
estimates for the tree Dirichlet problem with symmetric odd lattice boundary conditions
(`arXiv:2407.15533`, `explosion-arxiv.tex`, Sections 2.2–2.3). Formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2407_15533.oddLatticeBoundary`, `Papers.arxiv_2407_15533.oddDirichletSol`:
  symmetric odd lattice boundary condition and its harmonic extension
  $h^{\mathrm{Dir}}$ on $\mathbb{T}^{(M)}$.
* `Papers.arxiv_2407_15533.oddDirichletSol_eq_linearDirichletSol_of_head_true`,
  `Papers.arxiv_2407_15533.treeIncr_oddDirichletSol_eq_linear_of_head_true`,
  `Papers.arxiv_2407_15533.spreadCost_oddDirichletSol_eq_linear`: exact tree-automorphism
  reduction (`flipTail`) identifying the positive half-tree of `oddDirichletSol` and its total
  spread-out cost with `linearDirichletSol`.
* `Papers.arxiv_2407_15533.descendantBoundarySum_oddLatticeBoundary_cons_true`,
  `Papers.arxiv_2407_15533.descendantBoundarySum_oddLatticeBoundary_cons_false`,
  `Papers.arxiv_2407_15533.descendantBoundarySum_oddLatticeBoundary_singleton_true`: exact
  generation-$M$ descendant sums.
* `Papers.arxiv_2407_15533.treeIncr_oddDirichletSol_approx`,
  `Papers.arxiv_2407_15533.oddDirichletApprox`,
  `Papers.arxiv_2407_15533.oddDirichletSol_approx`,
  `Papers.arxiv_2407_15533.oddDirichletApprox_replicate_true`: large-horizon increment and
  position approximations.
* `Papers.arxiv_2407_15533.abs_sub_oddDirichletSol_ge`,
  `Papers.arxiv_2407_15533.collisionCountAt_oddDirichletSol_eq_zero`,
  `Papers.arxiv_2407_15533.totalCollisionTime_oddDirichletSol_eq_zero`: uniform
  $\varepsilon$-separation and zero collision local time up to generation $M$.
* `Papers.arxiv_2407_15533.spreadCost_oddDirichletSol_bounds`,
  `Papers.arxiv_2407_15533.spreadCost_oddDirichletSol_asymptotic`: two-sided generation-1/linear
  bounds and sharp leading-order asymptotic
  $S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(M)}) = \varepsilon^2 2^{2M-4} +
  O(\varepsilon^2 M^2 2^M)$.

## Source correspondence

* `\label{bdcond}` (lines 745–751): `oddLatticeBoundary`, `oddDirichletSol`.
* `\label{Direxpl}`, `\label{solution.100extra}` (lines 753–879):
  `descendantBoundarySum_oddLatticeBoundary_cons_true`, `treeIncr_oddDirichletSol_approx`,
  `oddDirichletApprox`, `oddDirichletSol_approx`, `oddDirichletApprox_replicate_true`.
* `\label{space.1}` (lines 883–903): `abs_sub_oddDirichletSol_ge`,
  `collisionCountAt_oddDirichletSol_eq_zero`, `totalCollisionTime_oddDirichletSol_eq_zero`.
* `\label{cost.101}`, `\label{up-low.101}` (lines 912–950): `spreadCost_oddDirichletSol_bounds`.
* `\label{conjecture.1}`, `\label{conjecture.2}` (lines 954–992):
  `spreadCost_oddDirichletSol_asymptotic`.

## Formalization Notes

* In `\label{Direxpl}` (lines 755, 765, and 873 of `explosion-arxiv.tex`), the lemma statement
  omits the positive-branch hypothesis $z_1 = 1$ (assumed in the proof at line 776, and false on
  the negative branch $z_1 = 0$), and simplifies $h(1^{(n)})$ as
  $\varepsilon 2^{M-1}(1 - n 2^{-n-1})$ instead of $\varepsilon 2^{M-1}(1 - (n+2) 2^{-n-1})$;
  `treeIncr_oddDirichletSol_approx` and `oddDirichletSol_approx` assume `z.head? = some true`
  and `oddDirichletApprox_replicate_true` states the exact expression.
* In `\label{cost.101}` and `\label{conjecture.1}` (lines 917, 928, 969, 989), the missing
  $j = n$ term in `\label{lisa.104}` inflates the generation-$1$ lower bound from
  $\varepsilon^2 2^{2M-6} / (1 - 2^{-M})^2$ to $\varepsilon^2 2^{2M-4} / (1 - 2^{-(M-1)})^2$, and
  `\label{anton.2}` omits $\frac{1}{2}$ from `\label{spread}`, doubling the leading asymptotic
  term from $\varepsilon^2 2^{2M-4}$ to $\varepsilon^2 2^{2M-3}$.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Local arithmetic and sign helpers -/

private lemma two_pow_sub_one_pos' (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ']; linarith

private lemma geom_sum_two_pow_real' (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

private lemma sum_Icc_rev' (a b : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Icc a b, f (a + b - k) :=
  Finset.sum_bij (fun k _ ↦ a + b - k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ hk₁ _ hk₂ heq ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun k hk ↦ ⟨a + b - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
      by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ hk ↦ by have := Finset.mem_Icc.mp hk; congr 1; omega)

private lemma sum_Icc_shift' (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ r ∈ Finset.range (b + 1 - a), f (a + r) :=
  Finset.sum_bij (fun j _ ↦ j - a)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ hj₁ _ hj₂ heq ↦ by
      have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
    (fun r hr ↦ ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
      by omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; congr 1; omega)

private lemma geom_sum_Icc_two_pow_neg' {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(j : ℤ)) =
      (2 : ℝ) ^ (-((a : ℤ) - 1)) - (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [sum_Icc_rev', sum_Icc_shift', show b + 1 - a = b - a + 1 by omega]
  have hc : ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ (-((a + b - (a + r) : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(b : ℤ)) * ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := Finset.mem_range.mp hr
    rw [show -((a + b - (a + r) : ℕ) : ℤ) = -(b : ℤ) + (r : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
  rw [hc, geom_sum_two_pow_real', mul_sub, mul_one, ← zpow_natCast (2 : ℝ) (b - a + 1),
    ← zpow_add₀ (by norm_num)]
  congr 2; omega

private lemma sum_Icc_const_real' {a b : ℕ} (hab : a ≤ b) (c : ℝ) :
    ∑ _j ∈ Finset.Icc a b, c = ((b : ℝ) - a + 1) * c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_one]
  ring

private lemma coeff_sub_half_bounds' {M j : ℕ} (hj : j ≤ M) :
    0 ≤ (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2 ∧
      (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2 ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - j)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos' (M - j)
  have hp : (2 : ℝ) ^ (M - j + 1) = 2 * (2 : ℝ) ^ (M - j) := pow_succ' 2 (M - j)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M - j) := one_le_pow₀ (by norm_num)
  have hpos_mj : (0 : ℝ) < (2 : ℝ) ^ (M - j) := by positivity
  refine ⟨by rw [sub_nonneg, le_div_iff₀ hpos]; linarith, ?_⟩
  rw [show -((M : ℤ) - j) = -((M - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  field_simp [hpos.ne', hpos_mj.ne']; rw [hp]; nlinarith

private noncomputable def bitSign' (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

private lemma sub_half_eq_bitSign' (b : Bool) :
    (if b then (1 : ℝ) else 0) - 1 / 2 = bitSign' b := by cases b <;> norm_num [bitSign']

private lemma abs_bitSign' (b : Bool) : |bitSign' b| = 1 / 2 := by cases b <;> norm_num [bitSign']

/-! ### Symmetric odd lattice boundary condition and cost asymptotics -/

/-- Symmetric odd lattice boundary condition:
$u(1 \cdot \mathbf{w}) = \varepsilon (\mathrm{binVal}(\mathbf{w}) + \frac{1}{2})$ and
$u(0 \cdot \mathbf{w}) = -\varepsilon (\mathrm{binVal}(\mathbf{w}) + \frac{1}{2})$. -/
noncomputable def oddLatticeBoundary (ε : ℝ) (z : List Bool) : ℝ :=
  match z with
  | [] => 0
  | true :: w => ε * ((binVal w : ℝ) + 1 / 2)
  | false :: w => -ε * ((binVal w : ℝ) + 1 / 2)

/-- Unfolding identity for `oddLatticeBoundary`. -/
theorem oddLatticeBoundary_def (ε : ℝ) (z : List Bool) :
    oddLatticeBoundary ε z =
      match z with
      | [] => 0
      | true :: w => ε * ((binVal w : ℝ) + 1 / 2)
      | false :: w => -ε * ((binVal w : ℝ) + 1 / 2) := by rfl

/-- At `[]`, `oddLatticeBoundary ε [] = 0`. -/
@[simp, grind =]
theorem oddLatticeBoundary_nil (ε : ℝ) : oddLatticeBoundary ε [] = 0 := by rfl

/-- Evaluation of `oddLatticeBoundary` on words starting with `true`. -/
@[simp]
theorem oddLatticeBoundary_cons_true (ε : ℝ) (w : List Bool) :
    oddLatticeBoundary ε (true :: w) = ε * ((binVal w : ℝ) + 1 / 2) := by rfl

/-- Evaluation of `oddLatticeBoundary` on words starting with `false`. -/
@[simp]
theorem oddLatticeBoundary_cons_false (ε : ℝ) (w : List Bool) :
    oddLatticeBoundary ε (false :: w) = -ε * ((binVal w : ℝ) + 1 / 2) := by rfl

/-- Solution $h^{\mathrm{Dir}}$ of the tree Dirichlet problem on $\mathbb{T}^{(M)}$ with
symmetric odd lattice boundary condition `oddLatticeBoundary ε`. -/
noncomputable def oddDirichletSol (M : ℕ) (ε : ℝ) : List Bool → ℝ :=
  dirichletSol (oddLatticeBoundary ε) M

/-- Unfolding identity for `oddDirichletSol`. -/
theorem oddDirichletSol_def (M : ℕ) (ε : ℝ) (z : List Bool) :
    oddDirichletSol M ε z = dirichletSol (oddLatticeBoundary ε) M z := by rfl

/-- At the root `[]`, `oddDirichletSol M ε [] = 0`. -/
@[simp, grind =]
theorem oddDirichletSol_nil (M : ℕ) (ε : ℝ) : oddDirichletSol M ε [] = 0 := by
  simp [oddDirichletSol_def]

/-- `oddDirichletSol M ε` solves `IsTreeHarmonic · M (oddLatticeBoundary ε)` for every `M`. -/
theorem isTreeHarmonic_oddDirichletSol (M : ℕ) (ε : ℝ) :
    IsTreeHarmonic (oddDirichletSol M ε) M (oddLatticeBoundary ε) := by
  cases M with
  | zero =>
    rw [isTreeHarmonic_iff]
    refine ⟨oddDirichletSol_nil 0 ε, fun z hz ↦ ?_, fun n hn ↦ by simp at hn⟩
    have hnil : z = [] := List.length_eq_zero_iff.mp (mem_binGen_iff.mp hz)
    subst hnil; simp
  | succ M => exact isTreeHarmonic_dirichletSol (oddLatticeBoundary ε) (by omega)

private def flipTail : List Bool → List Bool
  | [] => []
  | true :: w => true :: w
  | false :: w => false :: w.map not

private lemma flipTail_length (z : List Bool) : (flipTail z).length = z.length := by
  cases z with | nil => rfl | cons b w => cases b <;> simp [flipTail]

private lemma flipTail_involutive (z : List Bool) : flipTail (flipTail z) = z := by
  cases z with
  | nil => rfl
  | cons b w => cases b <;> simp [flipTail, Function.comp_def]

private lemma flipTail_dropLast (z : List Bool) : (flipTail z).dropLast = flipTail z.dropLast := by
  cases z with
  | nil => rfl
  | cons b w =>
    cases b
    · induction w with
      | nil => rfl
      | cons c ws ih => cases ws <;> simp [flipTail] at ih ⊢
    · cases w <;> rfl

private lemma binVal_map_not (w : List Bool) :
    binVal (w.map not) + binVal w = 2 ^ w.length - 1 := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    simp only [List.map_cons, binVal_cons, List.length_map, List.length_cons]
    have h1 : (1 : ℕ) ≤ 2 ^ ws.length := Nat.one_le_two_pow
    cases b <;> simp [Nat.pow_succ] <;> omega

private lemma linearBoundary_flipTail {M : ℕ} (hM : 1 ≤ M) (ε : ℝ) {z : List Bool}
    (hz : z ∈ binGen M) :
    linearBoundary M ε (flipTail z) = oddLatticeBoundary ε z := by
  have hzlen : z.length = M := mem_binGen_iff.mp hz
  cases z with
  | nil => simp at hzlen; omega
  | cons b w =>
    have hwlen : w.length = M - 1 := by simp at hzlen; omega
    simp only [linearBoundary_def, hM, ↓reduceIte]
    cases b
    · simp only [flipTail, binVal_cons, List.length_map, hwlen, Bool.false_eq_true, ↓reduceIte,
        Nat.mul_zero, Nat.zero_add, oddLatticeBoundary_cons_false]
      have hnot : (binVal (w.map not) : ℝ) = (2 : ℝ) ^ (M - 1) - 1 - (binVal w : ℝ) := by
        have hnat := binVal_map_not w; rw [hwlen] at hnat
        have hcast : ((binVal (w.map not) + binVal w : ℕ) : ℝ) = ((2 ^ (M - 1) - 1 : ℕ) : ℝ) :=
          congrArg Nat.cast hnat
        rw [Nat.cast_add, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one] at hcast
        linarith
      rw [hnot]; ring
    · simp only [flipTail, binVal_cons, hwlen, ↓reduceIte, Nat.mul_one,
        oddLatticeBoundary_cons_true, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      ring

private lemma oddDirichletSol_eq_linearDirichletSol_flipTail (M : ℕ) (ε : ℝ) {z : List Bool}
    (hz : z.length ≤ M) :
    oddDirichletSol M ε z = linearDirichletSol M ε (flipTail z) := by
  have hh_flip : IsTreeHarmonic (fun w ↦ linearDirichletSol M ε (flipTail w)) M
      (oddLatticeBoundary ε) := by
    have hlin := isTreeHarmonic_linearDirichletSol M ε
    rw [isTreeHarmonic_iff] at hlin ⊢
    refine ⟨by simp [flipTail, hlin.1], fun w hw ↦ ?_, fun n hn w hw ↦ ?_⟩
    · have hwlen : w.length = M := mem_binGen_iff.mp hw
      have hfw : flipTail w ∈ binGen M := mem_binGen_iff.mpr ((flipTail_length w).trans hwlen)
      cases M with
      | zero =>
        have hnil : w = [] := List.length_eq_zero_iff.mp hwlen
        subst hnil; simp [flipTail]
      | succ M =>
        rw [hlin.2.1 (flipTail w) hfw, linearBoundary_flipTail (by omega) ε hw]
    · have hn' := Finset.mem_Icc.mp hn
      have hwlen : w.length = n := mem_binGen_iff.mp hw
      have hfw : flipTail w ∈ binGen n := mem_binGen_iff.mpr ((flipTail_length w).trans hwlen)
      cases w with
      | nil => simp at hwlen; omega
      | cons b ws =>
        cases b
        · have hdrop_f : flipTail (false :: ws).dropLast = (false :: ws.map not).dropLast := by
            cases ws with
            | nil => rfl
            | cons c cs => simp [flipTail]
          have heq_f : flipTail (false :: ws ++ [false]) = (false :: ws.map not) ++ [true] := by
            simp [flipTail]
          have heq_t : flipTail (false :: ws ++ [true]) = (false :: ws.map not) ++ [false] := by
            simp [flipTail]
          have hfw' : false :: ws.map not ∈ binGen n := by
            simpa [flipTail] using hfw
          rw [heq_f, heq_t, hdrop_f]
          change linearDirichletSol M ε ((false :: ws.map not) ++ [true]) +
              linearDirichletSol M ε ((false :: ws.map not) ++ [false]) +
              linearDirichletSol M ε (false :: ws.map not).dropLast =
            3 * linearDirichletSol M ε (false :: ws.map not)
          rw [add_comm (linearDirichletSol M ε ((false :: ws.map not) ++ [true])),
            hlin.2.2 n (Finset.mem_Icc.mpr hn') (false :: ws.map not) hfw']
        · have hdrop_t : flipTail (true :: ws).dropLast = (true :: ws).dropLast := by
            cases ws <;> rfl
          have heq_f : flipTail (true :: ws ++ [false]) = (true :: ws) ++ [false] := rfl
          have heq_t : flipTail (true :: ws ++ [true]) = (true :: ws) ++ [true] := rfl
          rw [heq_f, heq_t, hdrop_t]
          change linearDirichletSol M ε ((true :: ws) ++ [false]) +
              linearDirichletSol M ε ((true :: ws) ++ [true]) +
              linearDirichletSol M ε (true :: ws).dropLast =
            3 * linearDirichletSol M ε (true :: ws)
          exact hlin.2.2 n (Finset.mem_Icc.mpr hn') (true :: ws) hfw
  exact (isTreeHarmonic_unique (isTreeHarmonic_oddDirichletSol M ε) hh_flip z hz).symm

/-- On words starting with `true` of length `≤ M`, `oddDirichletSol M ε` equals
`linearDirichletSol M ε`. -/
theorem oddDirichletSol_eq_linearDirichletSol_of_head_true (M : ℕ) (ε : ℝ) {z : List Bool}
    (hz : z.length ≤ M) (hh : z.head? = some true) :
    oddDirichletSol M ε z = linearDirichletSol M ε z := by
  rw [oddDirichletSol_eq_linearDirichletSol_flipTail M ε hz]
  cases z with
  | nil => simp at hh
  | cons b w => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl

/-- On words starting with `true` in `binGen n` (`n ≤ M`), `treeIncr (oddDirichletSol M ε)`
equals `treeIncr (linearDirichletSol M ε)`. -/
theorem treeIncr_oddDirichletSol_eq_linear_of_head_true (M : ℕ) (ε : ℝ) {n : ℕ}
    (hnM : n ≤ M) {z : List Bool} (hz : z ∈ binGen n) (hh : z.head? = some true) :
    treeIncr (oddDirichletSol M ε) z = treeIncr (linearDirichletSol M ε) z := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  rw [treeIncr_apply, treeIncr_apply,
    oddDirichletSol_eq_linearDirichletSol_of_head_true M ε (by omega) hh]
  congr 1
  cases z with
  | nil => simp at hh
  | cons b w =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases w with
    | nil => simp
    | cons c ws =>
      exact oddDirichletSol_eq_linearDirichletSol_of_head_true M ε
        (by simp [List.length_dropLast] at hzlen ⊢; omega) rfl

private lemma sum_binGen_binVal (k : ℕ) :
    ∑ y ∈ binGen k, (binVal y : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1) / 2 := by
  have hnat : ∑ y ∈ binGen k, binVal y = ∑ m ∈ Finset.range (2 ^ k), m := by
    rw [← image_binVal_binGen k,
      Finset.sum_image (fun _ ha _ hb h ↦ binVal_injOn_binGen k ha hb h)]
  rw [← Nat.cast_sum, hnat, Finset.sum_range_id]
  have heven : 2 ∣ 2 ^ k * (2 ^ k - 1) := by
    cases k with
    | zero => decide
    | succ k => rw [Nat.pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  obtain ⟨m, hm⟩ := heven
  have hm_real : ((2 ^ k * (2 ^ k - 1) : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := congrArg Nat.cast hm
  rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hm_real
  rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
  linarith

/-- Exact descendant boundary sum for `oddLatticeBoundary ε` below `true :: w`. -/
theorem descendantBoundarySum_oddLatticeBoundary_cons_true (ε : ℝ) {M : ℕ} {w : List Bool}
    (hw : (true :: w).length ≤ M) :
    descendantBoundarySum (oddLatticeBoundary ε) M (true :: w) =
      ε * ((2 : ℝ) ^ (2 * (M - (true :: w).length)) * (binVal w : ℝ) +
        (2 : ℝ) ^ (2 * ((M : ℤ) - (true :: w).length) - 1)) := by
  set k := M - (true :: w).length
  rw [descendantBoundarySum_def]
  simp only [List.cons_append, oddLatticeBoundary_cons_true, binVal_append, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hfirst : ∑ x ∈ binGen k, (2 : ℝ) ^ x.length * (binVal w : ℝ) =
      (2 : ℝ) ^ (2 * k) * (binVal w : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [mem_binGen_iff.mp hx], Finset.sum_const,
      card_binGen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      show 2 * k = k + k by omega, pow_add]
    ring
  have hsecond : ∑ x ∈ binGen k, (binVal x : ℝ) + ∑ x ∈ binGen k, (1 / 2 : ℝ) =
      (2 : ℝ) ^ (2 * (k : ℤ) - 1) := by
    rw [sum_binGen_binVal, Finset.sum_const, card_binGen, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2k : ((2 : ℝ) ^ k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * (k : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have hsub1 : (2 : ℝ) ^ (2 * (k : ℤ) - 1) = (2 : ℝ) ^ (2 * (k : ℤ)) * (2 : ℝ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]
      rfl
    rw [hsub1, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, ← h2k]; ring
  rw [Nat.cast_sub hw] at hsecond
  rw [show M - (true :: w).length = k from rfl, hfirst, add_assoc, hsecond]

/-- Exact descendant boundary sum for `oddLatticeBoundary ε` below `false :: w`. -/
theorem descendantBoundarySum_oddLatticeBoundary_cons_false (ε : ℝ) (M : ℕ) (w : List Bool) :
    descendantBoundarySum (oddLatticeBoundary ε) M (false :: w) =
      -descendantBoundarySum (oddLatticeBoundary ε) M (true :: w) := by
  rw [descendantBoundarySum_def, descendantBoundarySum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [List.cons_append, oddLatticeBoundary_cons_false, oddLatticeBoundary_cons_true]; ring

/-- Generation-`1` descendant boundary sum $S(1) = \varepsilon 2^{2M - 3}$ for `2 ≤ M`. -/
theorem descendantBoundarySum_oddLatticeBoundary_singleton_true {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) :
    descendantBoundarySum (oddLatticeBoundary ε) M [true] = ε * (2 : ℝ) ^ (2 * M - 3) := by
  rw [descendantBoundarySum_oddLatticeBoundary_cons_true ε (by simp; omega)]
  simp only [List.length_singleton, binVal_nil, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one]
  congr 1
  rw [show 2 * ((M : ℤ) - 1) - 1 = ((2 * M - 3 : ℕ) : ℤ) by omega, zpow_natCast]

/-- Uniform $O(|\varepsilon|)$ approximation to `treeIncr (oddDirichletSol M ε) z` for
`1 ≤ n ≤ M`, `z ∈ binGen n`, and `z.head? = some true`. -/
theorem treeIncr_oddDirichletSol_approx {M n : ℕ} (ε : ℝ) (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {z : List Bool} (hz : z ∈ binGen n) (hh : z.head? = some true) :
    |treeIncr (oddDirichletSol M ε) z -
      ε * (2 : ℝ) ^ ((M : ℤ) - n - 2) *
        (2 - (n : ℝ) + 2 * ∑ k ∈ Finset.Icc 2 n, if z[k - 1]! then (1 : ℝ) else 0)| ≤
      4 * |ε| := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hz0 : z[0]! = true := by
    cases z with
    | nil => simp at hh
    | cons b w =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp
  rw [treeIncr_oddDirichletSol_eq_linear_of_head_true M ε hnM hz hh,
    treeIncr_linearDirichletSol M ε hn1 hnM hz]
  simp_rw [sub_half_eq_bitSign']
  have hmain_eq :
      ε * (2 : ℝ) ^ ((M : ℤ) - n - 2) *
        (2 - (n : ℝ) + 2 * ∑ k ∈ Finset.Icc 2 n, if z[k - 1]! then (1 : ℝ) else 0) =
      ε * (2 : ℝ) ^ (M - n) * ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * bitSign' z[j - 1]! := by
    have h0 : bitSign' z[0]! = 1 / 2 := by simp [hz0, bitSign']
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.sub_self, h0]
    have hsum2 : ∑ k ∈ Finset.Icc 2 n, (1 / 2 : ℝ) * bitSign' z[k - 1]! =
        (1 / 4 : ℝ) * (2 * (∑ k ∈ Finset.Icc 2 n, if z[k - 1]! then (1 : ℝ) else 0) -
          ((n : ℝ) - 1)) := by
      simp_rw [← sub_half_eq_bitSign']
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp
      · rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_Icc_const_real' hn2]; ring
    have hp : (2 : ℝ) ^ (M - n) = 4 * (2 : ℝ) ^ ((M : ℤ) - n - 2) := by
      rw [← zpow_natCast (2 : ℝ) (M - n), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [hsum2, hp]; ring
  rw [hmain_eq, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (M - n))]
  have hsum_eq :
      (∑ x ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (M - x) / ((2 : ℝ) ^ (M - x + 1) - 1) * bitSign' z[x - 1]!) -
      (∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) * bitSign' z[j - 1]!) =
      ∑ j ∈ Finset.Icc 1 n,
        (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
          (1 / 2 : ℝ) * bitSign' z[j - 1]!) := by
    rw [← Finset.sum_sub_distrib]
  rw [hsum_eq]
  have hbound :
      (2 : ℝ) ^ (M - n) *
        |∑ j ∈ Finset.Icc 1 n,
          (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
            (1 / 2 : ℝ) * bitSign' z[j - 1]!)| ≤ 4 := by
    have habs_le :
        |∑ j ∈ Finset.Icc 1 n,
          (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
            (1 / 2 : ℝ) * bitSign' z[j - 1]!)| ≤
          ∑ j ∈ Finset.Icc 1 n, (1 / 4 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - j)) := by
      calc |∑ j ∈ Finset.Icc 1 n,
            (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
              (1 / 2 : ℝ) * bitSign' z[j - 1]!)|
          ≤ ∑ j ∈ Finset.Icc 1 n,
              |((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2) * bitSign' z[j - 1]!| := by
            simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / 4 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hb := coeff_sub_half_bounds' (by have := (Finset.mem_Icc.mp hj).2; omega : j ≤ M)
            rw [abs_mul, abs_bitSign', abs_of_nonneg hb.1]; linarith [hb.2]
    have hgeom : (2 : ℝ) ^ (M - n) *
        ∑ j ∈ Finset.Icc 1 n, (1 / 4 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - j)) ≤ 1 / 2 := by
      rw [sum_Icc_shift', Nat.add_sub_cancel]
      have hcongr : (2 : ℝ) ^ (M - n) *
          ∑ r ∈ Finset.range n, (1 / 4 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - (1 + r))) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ∑ r ∈ Finset.range n, (2 : ℝ) ^ r := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← zpow_natCast (2 : ℝ) (M - n), show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-1 : ℤ) by
          norm_num]
        calc (2 : ℝ) ^ ((M - n : ℕ) : ℤ) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-((M : ℤ) - (1 + r))))
            = (1 / 2 : ℝ) * ((2 : ℝ) ^ ((M - n : ℕ) : ℤ) * (2 : ℝ) ^ (-1 : ℤ) *
                (2 : ℝ) ^ (-((M : ℤ) - (1 + r)))) := by ring
          _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (r : ℤ)) := by
              rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
              congr 2; omega
          _ = _ := by rw [zpow_natCast]; ring
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hcongr, geom_sum_two_pow_real']
      have hle : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ ((n : ℤ)) := by rw [zpow_natCast]; linarith
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ n - 1)
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ ((n : ℤ)) := by gcongr
        _ = 1 / 2 := by
            rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
    have hnn_mn : (0 : ℝ) ≤ (2 : ℝ) ^ (M - n) := by positivity
    nlinarith
  have habs_eps : 0 ≤ |ε| := abs_nonneg ε
  calc |ε| * (2 : ℝ) ^ (M - n) *
        |∑ j ∈ Finset.Icc 1 n,
          (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
            (1 / 2 : ℝ) * bitSign' z[j - 1]!)|
      = |ε| * ((2 : ℝ) ^ (M - n) *
          |∑ j ∈ Finset.Icc 1 n,
            (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
              (1 / 2 : ℝ) * bitSign' z[j - 1]!)|) := by ring
    _ ≤ |ε| * 4 := mul_le_mul_of_nonneg_left hbound habs_eps
    _ = 4 * |ε| := by ring

/-- Large-horizon asymptotic profile for `oddDirichletSol M ε z` when `z.head? = some true`. -/
noncomputable def oddDirichletApprox (M : ℕ) (ε : ℝ) (z : List Bool) : ℝ :=
  let n := z.length
  ε * (2 : ℝ) ^ (M - 1) *
    ((n : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)) +
      2 * ∑ k ∈ Finset.Icc 2 n,
        ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
          (if z[k - 1]! then (1 : ℝ) else 0))

/-- Unfolding identity for `oddDirichletApprox`. -/
theorem oddDirichletApprox_def (M : ℕ) (ε : ℝ) (z : List Bool) :
    oddDirichletApprox M ε z =
      let n := z.length
      ε * (2 : ℝ) ^ (M - 1) *
        ((n : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)) +
          2 * ∑ k ∈ Finset.Icc 2 n,
            ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
              (if z[k - 1]! then (1 : ℝ) else 0)) := by rfl

private lemma oddDirichletApprox_eq_sum_bitSign (M : ℕ) {n : ℕ} (ε : ℝ) (hn1 : 1 ≤ n)
    {z : List Bool} (hz : z.length = n) (hz0 : z[0]! = true) :
    oddDirichletApprox M ε z =
      ε * ∑ j ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)))) *
          bitSign' z[j - 1]! := by
  rw [oddDirichletApprox_def]; dsimp only; rw [hz, mul_assoc]; congr 1
  have h0 : bitSign' z[0]! = 1 / 2 := by simp [hz0, bitSign']
  rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Nat.sub_self, h0]
  have h2n : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
    rw [show -(n : ℤ) = -((n : ℤ) + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring
  have hsum_k :
      ∑ k ∈ Finset.Icc 2 n,
        ((2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)))) *
          bitSign' z[k - 1]! =
      (2 : ℝ) ^ (M - 1) *
        (2 * (∑ k ∈ Finset.Icc 2 n,
            ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
              (if z[k - 1]! then (1 : ℝ) else 0)) -
          (1 / 2 - (2 : ℝ) ^ (-(n : ℤ))) + ((n : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℤ) + 1))) := by
    calc ∑ k ∈ Finset.Icc 2 n, _
        = (2 : ℝ) ^ (M - 1) * ∑ k ∈ Finset.Icc 2 n,
            (2 * (((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
              (if z[k - 1]! then (1 : ℝ) else 0)) -
              (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-((n : ℤ) + 1))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← sub_half_eq_bitSign', h2n]; ring
      _ = (2 : ℝ) ^ (M - 1) *
            (2 * (∑ k ∈ Finset.Icc 2 n,
                ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
                  (if z[k - 1]! then (1 : ℝ) else 0)) -
              (∑ k ∈ Finset.Icc 2 n, (2 : ℝ) ^ (-(k : ℤ))) +
              ∑ _k ∈ Finset.Icc 2 n, (2 : ℝ) ^ (-((n : ℤ) + 1))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by
          rcases eq_or_lt_of_le hn1 with rfl | hn2
          · simp
          · rw [geom_sum_Icc_two_pow_neg' (by omega) hn2, sum_Icc_const_real' hn2]; ring
  have h1 : (2 : ℝ) ^ (-(1 : ℕ) : ℤ) = 1 / 2 := by norm_num
  rw [hsum_k, h1, h2n]; ring

/-- Relative $O(2^{-(M - n)})$ approximation between `oddDirichletSol M ε z` and
`oddDirichletApprox M ε z` for `1 ≤ n ≤ M`, `z ∈ binGen n`, and `z.head? = some true`. -/
theorem oddDirichletSol_approx {M n : ℕ} (ε : ℝ) (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {z : List Bool} (hz : z ∈ binGen n) (hh : z.head? = some true) :
    |oddDirichletSol M ε z - oddDirichletApprox M ε z| ≤
      2 * (2 : ℝ) ^ (-((M : ℤ) - n)) * |ε| * oddDirichletApprox M 1 z := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hz0 : z[0]! = true := by
    cases z with
    | nil => simp at hh
    | cons b w =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp
  rw [oddDirichletSol_eq_linearDirichletSol_of_head_true M ε (by omega) hh,
    linearDirichletSol_def]
  split_ifs <;> try omega
  rw [hzlen, oddDirichletApprox_eq_sum_bitSign M ε hn1 hzlen hz0]
  simp_rw [sub_half_eq_bitSign']
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hsum_le :
      |∑ j ∈ Finset.Icc 1 n,
        ((((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
            ((2 : ℝ) ^ (M - j + 1) - 1)) * bitSign' z[j - 1]! -
          ((2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)))) *
            bitSign' z[j - 1]!)| ≤ (n : ℝ) / 2 := by
    calc |∑ j ∈ Finset.Icc 1 n, _|
        ≤ ∑ j ∈ Finset.Icc 1 n,
            |(((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
                ((2 : ℝ) ^ (M - j + 1) - 1) -
              (2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)) - (2 : ℝ) ^ (-(n : ℤ)))) *
              bitSign' z[j - 1]!| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [Finset.mem_Icc] at hj
          rw [abs_mul, abs_bitSign']
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos' (M - j)
          have hpos_mj : (0 : ℝ) < (2 : ℝ) ^ (M - j) := by positivity
          have hbeta_eq :
              (2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))) =
              ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
                (2 : ℝ) ^ (M - j + 1) := by
            have hp1 : (2 : ℝ) ^ (2 * M - 2 * j + 1) =
                (2 : ℝ) ^ (M - j) * (2 : ℝ) ^ (M - j + 1) := by rw [← pow_add]; congr 1; omega
            have hp2 : (2 : ℝ) ^ (2 * M - n - j) =
                (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - j) := by rw [← pow_add]; congr 1; omega
            have hpow_j : (2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ))) = (2 : ℝ) ^ (M - j) := by
              rw [← zpow_natCast (2 : ℝ) (M - 1), ← zpow_natCast (2 : ℝ) (M - j),
                ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
            have hpow_n : (2 : ℝ) ^ (M - 1) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (M - j + 1) =
                (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - j) := by
              rw [← zpow_natCast (2 : ℝ) (M - 1), ← zpow_natCast (2 : ℝ) (M - j + 1),
                ← zpow_natCast (2 : ℝ) (M - n), ← zpow_natCast (2 : ℝ) (M - j),
                ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
              congr 1; omega
            have hsplit : (2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)) - (2 : ℝ) ^ (-(n : ℤ))) *
                (2 : ℝ) ^ (M - j + 1) =
                ((2 : ℝ) ^ (M - 1) * (2 * (2 : ℝ) ^ (-(j : ℤ)))) * (2 : ℝ) ^ (M - j + 1) -
                  (2 : ℝ) ^ (M - 1) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (M - j + 1) := by ring
            rw [hp1, hp2]; field_simp [hpos_mj.ne']
            rw [hsplit, hpow_j, hpow_n]; ring
          have hnum_nn : 0 ≤ (2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j) :=
            sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
          have h0y : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * M - n - j) := by positivity
          have h1x : (1 : ℝ) ≤ (2 : ℝ) ^ (M - j) := one_le_pow₀ (by norm_num)
          have hp_succ : (2 : ℝ) ^ (M - j + 1) = 2 * (2 : ℝ) ^ (M - j) := pow_succ' 2 (M - j)
          have hp_num : (2 : ℝ) ^ (2 * M - 2 * j + 1) = 2 * ((2 : ℝ) ^ (M - j)) ^ 2 := by
            rw [show 2 * M - 2 * j + 1 = ((M - j) + (M - j)) + 1 by omega, pow_succ', pow_add]
            ring
          rw [hbeta_eq,
            show ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
                ((2 : ℝ) ^ (M - j + 1) - 1) -
              ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
                (2 : ℝ) ^ (M - j + 1) =
              ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
                (((2 : ℝ) ^ (M - j + 1) - 1) * (2 : ℝ) ^ (M - j + 1)) by
              field_simp [hpos.ne', hpos_mj.ne']; ring,
            abs_of_nonneg (div_nonneg hnum_nn (by positivity))]
          have hquot_le : ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) /
              (((2 : ℝ) ^ (M - j + 1) - 1) * (2 : ℝ) ^ (M - j + 1)) ≤ 1 := by
            rw [div_le_one (by positivity), hp_succ, hp_num]
            nlinarith [sq_nonneg ((2 : ℝ) ^ (M - j) - 1)]
          nlinarith
      _ = (n : ℝ) / 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have happrox_ge : (n : ℝ) / 2 ≤ 2 * (2 : ℝ) ^ (-((M : ℤ) - n)) * oddDirichletApprox M 1 z := by
    rw [oddDirichletApprox_def]; dsimp only; rw [hzlen, one_mul]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 n,
        ((2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-((n : ℤ) + 1))) *
          (if z[k - 1]! then (1 : ℝ) else 0) := by
      refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (by split_ifs <;> norm_num)
      have := (Finset.mem_Icc.mp hk).2
      exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hprod : 2 * (2 : ℝ) ^ (-((M : ℤ) - n)) *
        ((2 : ℝ) ^ (M - 1) * ((n : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)))) = (n : ℝ) / 2 := by
      rw [← zpow_natCast (2 : ℝ) (M - 1)]
      calc 2 * (2 : ℝ) ^ (-((M : ℤ) - n)) *
            ((2 : ℝ) ^ ((M - 1 : ℕ) : ℤ) * ((n : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1))))
          = 2 * (n : ℝ) * (((2 : ℝ) ^ (-((M : ℤ) - n)) * (2 : ℝ) ^ ((M - 1 : ℕ) : ℤ)) *
              (2 : ℝ) ^ (-((n : ℤ) + 1))) := by ring
        _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-2 : ℤ) := by
            rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 2; omega
        _ = (n : ℝ) / 2 := by norm_num; ring
    have hpref_nn : 0 ≤ 2 * (2 : ℝ) ^ (-((M : ℤ) - n)) * (2 : ℝ) ^ (M - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)) (by positivity)
    nlinarith
  calc |ε| * |∑ j ∈ Finset.Icc 1 n, _| ≤ |ε| * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg ε)
    _ ≤ |ε| * (2 * (2 : ℝ) ^ (-((M : ℤ) - n)) * oddDirichletApprox M 1 z) :=
        mul_le_mul_of_nonneg_left happrox_ge (abs_nonneg ε)
    _ = 2 * (2 : ℝ) ^ (-((M : ℤ) - n)) * |ε| * oddDirichletApprox M 1 z := by ring

/-- Specialization of `oddDirichletApprox` along the all-ones ray `List.replicate n true`
(`1 ≤ n`, correcting `\label{Direxpl}`). -/
theorem oddDirichletApprox_replicate_true (M : ℕ) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    oddDirichletApprox M ε (List.replicate n true) =
      ε * (2 : ℝ) ^ (M - 1) * (1 - ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℤ) + 1))) := by
  have h0 : (List.replicate n true)[0]! = true := by
    cases n with | zero => omega | succ n => simp
  rw [oddDirichletApprox_eq_sum_bitSign M ε hn List.length_replicate h0, mul_assoc]; congr 1
  have hbits : ∀ j ∈ Finset.Icc 1 n, bitSign' (List.replicate n true)[j - 1]! = 1 / 2 :=
    fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      have hj_lt : j - 1 < n := by omega
      simp [hj_lt, bitSign']
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hbits j hj],
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    geom_sum_Icc_two_pow_neg' le_rfl hn, sum_Icc_const_real' hn]
  have h2n : ((2 : ℝ) ^ n)⁻¹ = 2 * (2 : ℝ) ^ (-1 + -(n : ℤ)) := by
    calc ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℤ)) := by rw [← zpow_natCast, zpow_neg]
      _ = (2 : ℝ) ^ ((1 : ℤ) + (-1 + -(n : ℤ))) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (-1 + -(n : ℤ)) := by rw [zpow_add₀ (by norm_num), zpow_one]
  norm_num; rw [h2n]; ring

/-- Any two distinct generation-`n` particles (`n ≤ M`) under `oddDirichletSol M ε`
(`0 < ε`) are separated by at least `ε`. -/
theorem abs_sub_oddDirichletSol_ge {M n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : n ≤ M)
    {z y : List Bool} (hz : z ∈ binGen n) (hy : y ∈ binGen n) (hzy : z ≠ y) :
    ε ≤ |oddDirichletSol M ε z - oddDirichletSol M ε y| := by
  rw [oddDirichletSol_eq_linearDirichletSol_flipTail M ε (by rw [mem_binGen_iff.mp hz]; omega),
    oddDirichletSol_eq_linearDirichletSol_flipTail M ε (by rw [mem_binGen_iff.mp hy]; omega)]
  refine abs_sub_linearDirichletSol_ge hε hn
    (mem_binGen_iff.mpr ((flipTail_length z).trans (mem_binGen_iff.mp hz)))
    (mem_binGen_iff.mpr ((flipTail_length y).trans (mem_binGen_iff.mp hy)))
    (fun heq ↦ hzy ?_)
  have h1 := congrArg flipTail heq; rwa [flipTail_involutive, flipTail_involutive] at h1

/-- `oddDirichletSol M ε` (`0 < ε`) has zero collisions at every generation `n ≤ M`. -/
theorem collisionCountAt_oddDirichletSol_eq_zero {M n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : n ≤ M) :
    collisionCountAt (oddDirichletSol M ε) ε n = 0 :=
  collisionCountAt_eq_zero_iff.mpr fun _ hz _ hy hzy ↦
    abs_sub_oddDirichletSol_ge hε hn hz hy hzy

/-- `oddDirichletSol M ε` (`0 < ε`) has zero cumulative collision local time up to `M`. -/
theorem totalCollisionTime_oddDirichletSol_eq_zero (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    totalCollisionTime (oddDirichletSol M ε) ε M = 0 := by
  rw [totalCollisionTime_def]
  exact Finset.sum_eq_zero fun n hn ↦
    collisionCountAt_oddDirichletSol_eq_zero hε (Finset.mem_Icc.mp hn).2

private lemma dirichletSol_eq_oddDirichletSol_of_head_true {u : List Bool → ℝ} {M : ℕ} {ε : ℝ}
    (hu : ∀ z ∈ binGen M, z.head? = some true → u z = oddLatticeBoundary ε z)
    {z : List Bool} (hz : z.length ≤ M) (hh : z.head? = some true) :
    dirichletSol u M z = oddDirichletSol M ε z := by
  have hz1 : 1 ≤ z.length := by
    cases z with | nil => simp at hh | cons _ _ => simp
  have hS_eq : ∀ k ∈ Finset.Icc 1 z.length,
      descendantBoundarySum u M (z.take k) =
        descendantBoundarySum (oddLatticeBoundary ε) M (z.take k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkz : k ≤ z.length := (Finset.mem_Icc.mp hk).2
    have htake_head : (z.take k).head? = some true := by
      cases z with
      | nil => simp at hh
      | cons b w =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp
    have htake_len : (z.take k).length = k := List.length_take_of_le hkz
    rw [descendantBoundarySum_def, descendantBoundarySum_def]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hmem : z.take k ++ y ∈ binGen M := by
      have hlen : k + (M - k) = M := by omega
      simpa [htake_len, hlen] using
        append_mem_binGen (mem_binGen_iff.mpr htake_len) hy
    have hhead : (z.take k ++ y).head? = some true := by
      cases ht : z.take k with
      | nil => simp [ht] at htake_head
      | cons b w => rw [ht] at htake_head; simpa using htake_head
    exact hu (z.take k ++ y) hmem hhead
  have hSz : descendantBoundarySum u M z =
      descendantBoundarySum (oddLatticeBoundary ε) M z := by
    simpa [List.take_length] using hS_eq z.length (Finset.mem_Icc.mpr ⟨hz1, le_rfl⟩)
  rw [oddDirichletSol_def, dirichletSol_apply_of_length_le u hz1 hz,
    dirichletSol_apply_of_length_le (oddLatticeBoundary ε) hz1 hz, hSz]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem : k ∈ Finset.Icc 1 z.length :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)⟩
  rw [hS_eq k hk_mem]

/-- Branch-localized `\label{space.1}`: if `u` satisfies the `z_1 = 1` boundary formula on
`binGen M` (without constraining `z_1 = 0`) and `h` solves `IsTreeHarmonic h M u`, then any two
distinct generation-`n` particles (`n ≤ M`) with first bit `true` are separated by at least
`ε`. -/
theorem abs_sub_ge_of_isTreeHarmonic_head_true {h u : List Bool → ℝ} {M n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn : n ≤ M) (hh : IsTreeHarmonic h M u)
    (hu : ∀ w ∈ binGen M, w.head? = some true → u w = oddLatticeBoundary ε w)
    {z y : List Bool} (hz : z ∈ binGen n) (hy : y ∈ binGen n)
    (hz_head : z.head? = some true) (hy_head : y.head? = some true) (hzy : z ≠ y) :
    ε ≤ |h z - h y| := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hylen : y.length = n := mem_binGen_iff.mp hy
  rw [eq_dirichletSol_of_isTreeHarmonic hh (by omega),
    eq_dirichletSol_of_isTreeHarmonic hh (by omega),
    dirichletSol_eq_oddDirichletSol_of_head_true hu (by omega) hz_head,
    dirichletSol_eq_oddDirichletSol_of_head_true hu (by omega) hy_head]
  exact abs_sub_oddDirichletSol_ge hε hn hz hy hzy

/-- Exact equality of spread-out cost between `oddDirichletSol M ε` and
`linearDirichletSol M ε`. -/
theorem spreadCost_oddDirichletSol_eq_linear (M : ℕ) (ε : ℝ) :
    spreadCost (oddDirichletSol M ε) M = spreadCost (linearDirichletSol M ε) M := by
  rw [spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
  refine Finset.sum_bij (fun z _ ↦ flipTail z)
    (fun z hz ↦ mem_binGen_iff.mpr ((flipTail_length z).trans (mem_binGen_iff.mp hz)))
    (fun _ _ _ _ heq ↦ by
      have h1 := congrArg flipTail heq; rwa [flipTail_involutive, flipTail_involutive] at h1)
    (fun z hz ↦ ⟨flipTail z, mem_binGen_iff.mpr ((flipTail_length z).trans (mem_binGen_iff.mp hz)),
      flipTail_involutive z⟩)
    (fun z hz ↦ by
      have hzlen : z.length = n := mem_binGen_iff.mp hz
      rw [oddDirichletSol_eq_linearDirichletSol_flipTail M ε (by omega),
        oddDirichletSol_eq_linearDirichletSol_flipTail M ε (by simp [hzlen]; omega),
        flipTail_dropLast])

/-- Two-sided spread-out cost bounds for `oddDirichletSol M ε` (`2 ≤ M`). -/
theorem spreadCost_oddDirichletSol_bounds {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) :
    ε ^ 2 * ((2 : ℝ) ^ (2 * (M : ℤ) - 6) / (1 - (2 : ℝ) ^ (-(M : ℤ))) ^ 2) ≤
      spreadCost (oddDirichletSol M ε) M ∧
    spreadCost (oddDirichletSol M ε) M ≤
      ε ^ 2 * (((2 : ℝ) ^ (M - 1) + 1 / 2) ^ 2 / (1 - (2 : ℝ) ^ (-(M : ℤ)))) := by
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(M : ℤ)) := by
    have hlt : (2 : ℝ) ^ (-(M : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  constructor
  · rw [spreadCost_eq_half_sum_incr]
    have hterm_ge :
        ∑ z ∈ binGen 1, (oddDirichletSol M ε z - oddDirichletSol M ε z.dropLast) ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 M,
            ∑ z ∈ binGen n, (oddDirichletSol M ε z - oddDirichletSol M ε z.dropLast) ^ 2 :=
      Finset.single_le_sum
        (f := fun n ↦ ∑ z ∈ binGen n, (oddDirichletSol M ε z - oddDirichletSol M ε z.dropLast) ^ 2)
        (fun n _ ↦ Finset.sum_nonneg fun z _ ↦ sq_nonneg _)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hgen1 : binGen 1 = {[false], [true]} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton, mem_binGen_iff]
      cases w with | nil => simp | cons b ws => cases ws <;> cases b <;> simp
    have ha_t : oddDirichletSol M ε [true] - oddDirichletSol M ε ([true] : List Bool).dropLast =
        ((2 : ℝ) ^ M - 1)⁻¹ * (ε * (2 : ℝ) ^ (2 * M - 3)) := by
      have hincr := treeIncr_eq_of_isTreeHarmonic (isTreeHarmonic_oddDirichletSol M ε)
        le_rfl (by omega) (mem_binGen_iff.mpr (rfl : ([true] : List Bool).length = 1))
      rw [treeIncr_apply] at hincr
      rw [hincr, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 1 - 1), Finset.sum_empty, mul_zero,
        sub_zero, dirichletCoeff_def, descendantBoundarySum_oddLatticeBoundary_singleton_true hM ε,
        Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have ha_f : oddDirichletSol M ε [false] - oddDirichletSol M ε ([false] : List Bool).dropLast =
        -(oddDirichletSol M ε [true] - oddDirichletSol M ε ([true] : List Bool).dropLast) := by
      have hincr := treeIncr_eq_of_isTreeHarmonic (isTreeHarmonic_oddDirichletSol M ε)
        le_rfl (by omega) (mem_binGen_iff.mpr (rfl : ([false] : List Bool).length = 1))
      rw [treeIncr_apply] at hincr
      rw [hincr, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 1 - 1), Finset.sum_empty, mul_zero,
        sub_zero, descendantBoundarySum_oddLatticeBoundary_cons_false ε M [], ha_t,
        dirichletCoeff_def, descendantBoundarySum_oddLatticeBoundary_singleton_true hM ε,
        Nat.sub_add_cancel (by omega : 1 ≤ M)]
      ring
    have hsum1 :
        (1 / 2 : ℝ) * ∑ z ∈ binGen 1, (oddDirichletSol M ε z - oddDirichletSol M ε z.dropLast) ^ 2 =
          ε ^ 2 * ((2 : ℝ) ^ (2 * (M : ℤ) - 6) / (1 - (2 : ℝ) ^ (-(M : ℤ))) ^ 2) := by
      rw [hgen1, Finset.sum_pair (by decide), ha_f, ha_t]
      have hsub_eq : (2 : ℝ) ^ M - 1 = (2 : ℝ) ^ M * (1 - (2 : ℝ) ^ (-(M : ℤ))) := by
        rw [mul_sub, mul_one, ← zpow_natCast (2 : ℝ) M, ← zpow_add₀ (by norm_num),
          add_neg_cancel, zpow_zero]
      have hpow_eq : (2 : ℝ) ^ (2 * M - 3) = (2 : ℝ) ^ M * (2 : ℝ) ^ ((M : ℤ) - 3) := by
        rw [← zpow_natCast (2 : ℝ) (2 * M - 3), ← zpow_natCast (2 : ℝ) M,
          ← zpow_add₀ (by norm_num)]
        congr 1
        omega
      have hpow_sq : ((2 : ℝ) ^ ((M : ℤ) - 3)) ^ 2 = (2 : ℝ) ^ (2 * (M : ℤ) - 6) := by
        rw [← zpow_natCast ((2 : ℝ) ^ ((M : ℤ) - 3)) 2, ← zpow_mul]
        congr 1
        omega
      have h2M_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
      rw [hsub_eq, hpow_eq, mul_inv]
      calc (1 / 2 : ℝ) *
            ((-(((2 : ℝ) ^ M)⁻¹ * (1 - (2 : ℝ) ^ (-(M : ℤ)))⁻¹ *
                (ε * ((2 : ℝ) ^ M * (2 : ℝ) ^ ((M : ℤ) - 3))))) ^ 2 +
              (((2 : ℝ) ^ M)⁻¹ * (1 - (2 : ℝ) ^ (-(M : ℤ)))⁻¹ *
                (ε * ((2 : ℝ) ^ M * (2 : ℝ) ^ ((M : ℤ) - 3)))) ^ 2)
          = ε ^ 2 * ((((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) ^ 2 *
              (((2 : ℝ) ^ ((M : ℤ) - 3)) ^ 2 * ((1 - (2 : ℝ) ^ (-(M : ℤ)))⁻¹) ^ 2)) := by ring
        _ = ε ^ 2 * ((2 : ℝ) ^ (2 * (M : ℤ) - 6) / (1 - (2 : ℝ) ^ (-(M : ℤ))) ^ 2) := by
            rw [inv_mul_cancel₀ h2M_ne, one_pow, one_mul, hpow_sq, inv_pow, div_eq_mul_inv]
    linarith
  · rw [spreadCost_oddDirichletSol_eq_linear]
    have h1 := spreadCost_linearDirichletSol_le_of_pos (by omega : 1 ≤ M) ε
    have hden_le : 1 - (2 : ℝ) ^ (-(M : ℤ)) ≤ 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(M : ℤ)) := zpow_nonneg (by norm_num) _
      linarith
    have hnum_le : (2 : ℝ) ^ (2 * M - 3) + (2 : ℝ) ^ (M - 2) ≤
        ((2 : ℝ) ^ (M - 1) + 1 / 2) ^ 2 := by
      have hp1 : ((2 : ℝ) ^ (M - 1)) ^ 2 = 2 * (2 : ℝ) ^ (2 * M - 3) := by
        rw [← pow_mul, show (M - 1) * 2 = (2 * M - 3) + 1 by omega]; exact pow_succ' 2 _
      have hp2 : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
        rw [show M - 1 = (M - 2) + 1 by omega]; exact pow_succ' 2 _
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * M - 3) := by positivity
      have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 2) := by positivity
      calc (2 : ℝ) ^ (2 * M - 3) + (2 : ℝ) ^ (M - 2)
          ≤ 2 * (2 : ℝ) ^ (2 * M - 3) + 2 * (2 : ℝ) ^ (M - 2) + 1 / 4 := by linarith
        _ = ((2 : ℝ) ^ (M - 1) + 1 / 2) ^ 2 := by rw [← hp1, ← hp2]; ring
    have hquot : (2 : ℝ) ^ (2 * M - 3) + (2 : ℝ) ^ (M - 2) ≤
        ((2 : ℝ) ^ (M - 1) + 1 / 2) ^ 2 / (1 - (2 : ℝ) ^ (-(M : ℤ))) := by
      rw [le_div_iff₀ hden_pos]; nlinarith [sq_nonneg ((2 : ℝ) ^ (M - 1) + 1 / 2)]
    have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith

/-- Leading-order asymptotic formula `spreadCost (oddDirichletSol M ε) M = ε^2 * 2^(2*M - 4) +
O(ε^2 * M^2 * 2^M)` for `1 ≤ M`. -/
theorem spreadCost_oddDirichletSol_asymptotic {M : ℕ} (hM : 1 ≤ M) (ε : ℝ) :
    |spreadCost (oddDirichletSol M ε) M - ε ^ 2 * (2 : ℝ) ^ (2 * M - 4)| ≤
      4 * ε ^ 2 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by
  rw [spreadCost_oddDirichletSol_eq_linear, spreadCost_linearDirichletSol_exact,
    linearDirichletSol_split_main_error]
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub, pow_zero, mul_one,
      Nat.cast_one, one_pow, pow_one]
    have habs1 : |ε ^ 2 * ((2 : ℝ) ^ ((2 : ℤ) - 4) - ((1 : ℝ) + 2) * (2 : ℝ) ^ ((1 : ℤ) - 5) +
          (2 : ℝ) ^ ((2 : ℤ) - 1 - 3) *
            ((1 / ((2 : ℝ) ^ (0 + 1) - 1)) ^ 2 - 1 / 4)) - ε ^ 2| =
        (3 / 4 : ℝ) * ε ^ 2 := by
      have hval : ε ^ 2 * ((2 : ℝ) ^ ((2 : ℤ) - 4) - ((1 : ℝ) + 2) * (2 : ℝ) ^ ((1 : ℤ) - 5) +
          (2 : ℝ) ^ ((2 : ℤ) - 1 - 3) *
            ((1 / ((2 : ℝ) ^ (0 + 1) - 1)) ^ 2 - 1 / 4)) - ε ^ 2 =
          -((3 / 4 : ℝ) * ε ^ 2) := by norm_num; ring
      rw [hval, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs1]
    nlinarith [sq_nonneg ε]
  · have herr := linearDirichletSol_sum_error_le M
    rw [show (2 : ℝ) ^ (2 * (M : ℤ) - 4) = (2 : ℝ) ^ (2 * M - 4) by
        rw [show 2 * (M : ℤ) - 4 = ((2 * M - 4 : ℕ) : ℤ) by omega, zpow_natCast]]
    have hsimp :
        ε ^ 2 * ((2 : ℝ) ^ (2 * M - 4) - ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5) +
          ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
            ∑ j ∈ Finset.Icc 1 n,
              (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4)) -
        ε ^ 2 * (2 : ℝ) ^ (2 * M - 4) =
        ε ^ 2 * (-(((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5)) +
          ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
            ∑ j ∈ Finset.Icc 1 n,
              (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4)) := by ring
    rw [hsimp, abs_mul, abs_sq]
    have habs_diff :
        |-(((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5)) +
          ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
            ∑ j ∈ Finset.Icc 1 n,
              (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4)| ≤
          4 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by
      have h1 :
          ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5) ≤ ((M : ℝ) + 2) * (2 : ℝ) ^ M := by
        rw [← zpow_natCast (2 : ℝ) M]
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
      have h2 : (M : ℝ) * (2 : ℝ) ^ ((M : ℤ) - 2) ≤ (M : ℝ) * (2 : ℝ) ^ M := by
        rw [← zpow_natCast (2 : ℝ) M]
        exact mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
      have hnn1 : 0 ≤ ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5) :=
        mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _)
      have hpoly : 2 * (M : ℝ) + 2 ≤ 4 * ((M : ℝ) ^ 2 + 1) := by
        nlinarith [sq_nonneg ((M : ℝ) - 1)]
      have h2M_nn : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      rw [abs_le]
      constructor <;> nlinarith [herr.1, herr.2]
    have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    calc ε ^ 2 * |-(((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5)) + _|
        ≤ ε ^ 2 * (4 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M) :=
          mul_le_mul_of_nonneg_left habs_diff hsq
      _ = 4 * ε ^ 2 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by ring

end Papers.arxiv_2407_15533
