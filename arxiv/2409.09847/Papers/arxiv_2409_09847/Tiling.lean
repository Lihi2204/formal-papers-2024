module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Squiral Block Substitution, Supertiles, and Infinite Tiling

This module formalizes the $3 \times 3$ block substitution $\mu$, the finite supertiles
$T_n = \mu^n(0)$, and the infinite squiral tiling
$T : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$ as both the product-topology limit of
centered supertiles and the unique origin-$0$ fixed point of $\mu$, from Sections 1 and 2 of
Johan Nilsson, *The Pattern Complexity of the Squiral Tiling* (`arXiv:2409.09847v1`), in Lean
with standard Lean axioms.

## Main declarations

- **Block substitution and supertiles**:
  `Papers.arxiv_2409_09847.squiralBlock`,
  `Papers.arxiv_2409_09847.squiralBlock_transpose`,
  `Papers.arxiv_2409_09847.squiralBlock_one_apply`,
  `Papers.arxiv_2409_09847.squiralBlock_injective_at`,
  `Papers.arxiv_2409_09847.substMatrix`,
  `Papers.arxiv_2409_09847.supertileFrom`,
  `Papers.arxiv_2409_09847.squiralSupertile`,
  `Papers.arxiv_2409_09847.squiralSupertile_succ_block`.
- **Infinite squiral tiling, product-topology limit, and fixed-point uniqueness**:
  `Papers.arxiv_2409_09847.supertileHalfWidth`,
  `Papers.arxiv_2409_09847.centeredSupertile`,
  `Papers.arxiv_2409_09847.squiralTiling`,
  `Papers.arxiv_2409_09847.tendsto_centeredSupertile`,
  `Papers.arxiv_2409_09847.substTiling`,
  `Papers.arxiv_2409_09847.substTiling_squiralTiling`,
  `Papers.arxiv_2409_09847.eq_squiralTiling_of_substTiling_eq`,
  `Papers.arxiv_2409_09847.squiralTiling_swap`.

## Source correspondence

- `squiral.tex`:
  - Section 1: `squiralBlock`, `substMatrix`, `substTiling`.
  - Section 2 (`\label{eq:DefTnBlock}`, `T0.tex`, `T1.tex`, `T2.tex`,
    `T3.tex`): `supertileFrom`, `squiralSupertile`, `squiralSupertile_succ_block`,
    `centeredSupertile`, `squiralTiling`, `tendsto_centeredSupertile`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-! ### 1. Block substitution $\mu$ -/

/-- The $3 \times 3$ block substitution $\mu(a)$ on the binary alphabet $\mathrm{Fin}\,2$.
For $a = 0$, the four corner entries $(0,0), (0,2), (2,0), (2,2)$ are $1$ and the five central
cross entries $(0,1), (1,0), (1,1), (1,2), (2,1)$ are $0$; for $a = 1$, every entry is the
bitwise complement $1 - \mu(0)_{i,j}$. -/
def squiralBlock (a : Fin 2) : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  Matrix.of fun i j ↦
    let base : Fin 2 := if i.1 ≠ 1 ∧ j.1 ≠ 1 then 1 else 0
    if a = 0 then base else 1 - base

/-- Definitional unfolding of `squiralBlock`. -/
theorem squiralBlock_def (a : Fin 2) :
    squiralBlock a = Matrix.of fun i j ↦
      let base : Fin 2 := if i.1 ≠ 1 ∧ j.1 ≠ 1 then 1 else 0
      if a = 0 then base else 1 - base :=
  (rfl)

/-- Evaluation of `squiralBlock 0` at $(i, j)$. -/
@[simp, grind =]
theorem squiralBlock_zero_apply (i j : Fin 3) :
    squiralBlock 0 i j = if i.1 ≠ 1 ∧ j.1 ≠ 1 then 1 else 0 :=
  (rfl)

/-- Evaluation of `squiralBlock 1` as the bitwise complement of `squiralBlock 0`. -/
@[simp, grind =]
theorem squiralBlock_one_apply (i j : Fin 3) :
    squiralBlock 1 i j = 1 - squiralBlock 0 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every $3 \times 3$ block $\mu(a)$ is symmetric under matrix transposition. -/
@[simp, grind =]
theorem squiralBlock_transpose (a : Fin 2) :
    (squiralBlock a).transpose = squiralBlock a := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

/-- Symmetry of entries of `squiralBlock a` under index swap. -/
theorem squiralBlock_swap (a : Fin 2) (i j : Fin 3) :
    squiralBlock a j i = squiralBlock a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

/-- Flipping the input symbol $1 - a$ complements every entry of $\mu(a)$. -/
@[simp, grind =]
theorem squiralBlock_one_sub (a : Fin 2) (i j : Fin 3) :
    squiralBlock (1 - a) i j = 1 - squiralBlock a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

/-- Every single cell $(i, j)$ of the $3 \times 3$ block $\mu(a)$ uniquely determines the symbol
$a \in \mathrm{Fin}\,2$. -/
theorem squiralBlock_injective_at (i j : Fin 3) :
    Function.Injective (fun a : Fin 2 ↦ squiralBlock a i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all [squiralBlock]

/-- The top and bottom rows of $\mu(a)$ coincide. -/
theorem squiralBlock_row_zero_eq_two (a : Fin 2) (j : Fin 3) :
    squiralBlock a 0 j = squiralBlock a 2 j := by
  fin_cases a <;> fin_cases j <;> decide

/-- The left and right columns of $\mu(a)$ coincide. -/
theorem squiralBlock_col_zero_eq_two (a : Fin 2) (i : Fin 3) :
    squiralBlock a i 0 = squiralBlock a i 2 := by
  fin_cases a <;> fin_cases i <;> decide

/-- The $3 \times 3$ block substitution $\mu$ applied cellwise to an $M \times N$ binary matrix,
producing a $(3M) \times (3N)$ binary matrix. -/
def substMatrix {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) :
    Matrix (Fin (3 * M)) (Fin (3 * N)) (Fin 2) :=
  Matrix.of fun r c ↦
    squiralBlock (S ⟨r.1 / 3, by omega⟩ ⟨c.1 / 3, by omega⟩)
      ⟨r.1 % 3, by omega⟩ ⟨c.1 % 3, by omega⟩

/-- Definitional unfolding of `substMatrix`. -/
theorem substMatrix_def {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) :
    substMatrix S = Matrix.of fun r c ↦
      squiralBlock (S ⟨r.1 / 3, by omega⟩ ⟨c.1 / 3, by omega⟩)
        ⟨r.1 % 3, by omega⟩ ⟨c.1 % 3, by omega⟩ :=
  (rfl)

/-- Entrywise evaluation of `substMatrix`. -/
@[simp, grind =]
theorem substMatrix_apply {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2))
    (r : Fin (3 * M)) (c : Fin (3 * N)) :
    substMatrix S r c =
      squiralBlock (S ⟨r.1 / 3, by omega⟩ ⟨c.1 / 3, by omega⟩)
        ⟨r.1 % 3, by omega⟩ ⟨c.1 % 3, by omega⟩ :=
  (rfl)

/-- Applying the block substitution $\mu$ commutes with matrix transposition. -/
@[simp, grind =]
theorem substMatrix_transpose {M N : ℕ} (S : Matrix (Fin M) (Fin N) (Fin 2)) :
    (substMatrix S).transpose = substMatrix S.transpose := by
  refine Matrix.ext fun r c ↦ ?_
  simp only [Matrix.transpose_apply, substMatrix_apply]
  exact squiralBlock_swap _ _ _

/-! ### 2. Supertiles $\mu^n(a)$ and $T_n := \mu^n(0)$ -/

/-- The order-$n$ supertile $\mu^n(a)$ of size $3^n \times 3^n$ starting from a single letter
$a \in \mathrm{Fin}\,2$. -/
def supertileFrom (a : Fin 2) : (n : ℕ) → Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) (Fin 2)
  | 0 => Matrix.of fun _ _ ↦ a
  | n + 1 =>
    Matrix.of fun r c ↦
      substMatrix (supertileFrom a n)
        ⟨r.1, by have := r.2; have := pow_succ' 3 n; omega⟩
        ⟨c.1, by have := c.2; have := pow_succ' 3 n; omega⟩

/-- Evaluation of the order-$0$ supertile $\mu^0(a)$. -/
@[simp, grind =]
theorem supertileFrom_zero_apply (a : Fin 2) (r c : Fin 1) :
    supertileFrom a 0 r c = a :=
  (rfl)

/-- Recursive evaluation of the order-$(n+1)$ supertile $\mu^{n+1}(a)$ via `substMatrix`. -/
@[simp, grind =]
theorem supertileFrom_succ_apply (a : Fin 2) (n : ℕ) (r c : Fin (3 ^ (n + 1))) :
    supertileFrom a (n + 1) r c =
      substMatrix (supertileFrom a n)
        ⟨r.1, by have := r.2; have := pow_succ' 3 n; omega⟩
        ⟨c.1, by have := c.2; have := pow_succ' 3 n; omega⟩ :=
  (rfl)

/-- Every supertile $\mu^n(a)$ is symmetric under matrix transposition. -/
@[simp, grind =]
theorem supertileFrom_transpose (a : Fin 2) (n : ℕ) :
    (supertileFrom a n).transpose = supertileFrom a n := by
  induction n with
  | zero =>
    exact Matrix.ext fun _ _ ↦ rfl
  | succ n ih =>
    refine Matrix.ext fun r c ↦ ?_
    simp only [Matrix.transpose_apply, supertileFrom_succ_apply, substMatrix_apply]
    have h := congr_fun (congr_fun ih ⟨r.1 / 3, by have := r.2; have := pow_succ' 3 n; omega⟩)
      ⟨c.1 / 3, by have := c.2; have := pow_succ' 3 n; omega⟩
    simp only [Matrix.transpose_apply] at h
    rw [h, squiralBlock_swap]

/-- Flipping the starting seed complements every entry of the order-$n$ supertile. -/
theorem supertileFrom_one_sub (a : Fin 2) (n : ℕ) (r c : Fin (3 ^ n)) :
    supertileFrom (1 - a) n r c = 1 - supertileFrom a n r c := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    simp only [supertileFrom_succ_apply, substMatrix_apply]
    rw [ih, squiralBlock_one_sub]

/-- Auxiliary shift-and-reassociate lemma showing $\mu^{n+1}(a)$ equals $\mu^n(\mu(a))$ in block
coordinates. -/
private theorem supertileFrom_succ_block_aux (n : ℕ) (a : Fin 2) (br bc : Fin 3)
    (u v : Fin (3 ^ n))
    (hr : br.1 * 3 ^ n + u.1 < 3 ^ (n + 1)) (hc : bc.1 * 3 ^ n + v.1 < 3 ^ (n + 1)) :
    supertileFrom a (n + 1) ⟨br.1 * 3 ^ n + u.1, hr⟩ ⟨bc.1 * 3 ^ n + v.1, hc⟩ =
      supertileFrom (squiralBlock a br bc) n u v := by
  induction n with
  | zero =>
    have hu : u.1 = 0 := by omega
    have hv : v.1 = 0 := by omega
    simp only [supertileFrom_succ_apply, substMatrix_apply, pow_zero, mul_one, add_zero, hu, hv,
      supertileFrom_zero_apply]
    have hbr : br.1 % 3 = br.1 := Nat.mod_eq_of_lt br.2
    have hbc : bc.1 % 3 = bc.1 := Nat.mod_eq_of_lt bc.2
    congr 1
    · exact Fin.ext hbr
    · exact Fin.ext hbc
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    have hpow2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
    change squiralBlock
        (supertileFrom a (n + 1)
          ⟨(br.1 * 3 ^ (n + 1) + u.1) / 3, by omega⟩
          ⟨(bc.1 * 3 ^ (n + 1) + v.1) / 3, by omega⟩)
        ⟨(br.1 * 3 ^ (n + 1) + u.1) % 3, by omega⟩
        ⟨(bc.1 * 3 ^ (n + 1) + v.1) % 3, by omega⟩ =
      squiralBlock
        (supertileFrom (squiralBlock a br bc) n
          ⟨u.1 / 3, by have := u.2; omega⟩
          ⟨v.1 / 3, by have := v.2; omega⟩)
        ⟨u.1 % 3, by omega⟩
        ⟨v.1 % 3, by omega⟩
    have h1r : br.1 * 3 ^ (n + 1) + u.1 = u.1 + 3 * (br.1 * 3 ^ n) :=
      calc br.1 * 3 ^ (n + 1) + u.1 = br.1 * (3 * 3 ^ n) + u.1 :=
            congrArg (fun x ↦ br.1 * x + u.1) hpow
        _ = u.1 + 3 * (br.1 * 3 ^ n) := by ring
    have hdiv_r : (br.1 * 3 ^ (n + 1) + u.1) / 3 = br.1 * 3 ^ n + u.1 / 3 := by
      rw [h1r, Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_r : (br.1 * 3 ^ (n + 1) + u.1) % 3 = u.1 % 3 := by
      rw [h1r, Nat.add_mul_mod_self_left]
    have h1c : bc.1 * 3 ^ (n + 1) + v.1 = v.1 + 3 * (bc.1 * 3 ^ n) :=
      calc bc.1 * 3 ^ (n + 1) + v.1 = bc.1 * (3 * 3 ^ n) + v.1 :=
            congrArg (fun x ↦ bc.1 * x + v.1) hpow
        _ = v.1 + 3 * (bc.1 * 3 ^ n) := by ring
    have hdiv_c : (bc.1 * 3 ^ (n + 1) + v.1) / 3 = bc.1 * 3 ^ n + v.1 / 3 := by
      rw [h1c, Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hmod_c : (bc.1 * 3 ^ (n + 1) + v.1) % 3 = v.1 % 3 := by
      rw [h1c, Nat.add_mul_mod_self_left]
    have hu_div : u.1 / 3 < 3 ^ n := by have := u.2; omega
    have hv_div : v.1 / 3 < 3 ^ n := by have := v.2; omega
    have hr' : br.1 * 3 ^ n + u.1 / 3 < 3 ^ (n + 1) := by
      have := br.2
      have hmul : br.1 * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hc' : bc.1 * 3 ^ n + v.1 / 3 < 3 ^ (n + 1) := by
      have := bc.2
      have hmul : bc.1 * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      omega
    have heq_s : supertileFrom a (n + 1)
        ⟨(br.1 * 3 ^ (n + 1) + u.1) / 3, by omega⟩
        ⟨(bc.1 * 3 ^ (n + 1) + v.1) / 3, by omega⟩ =
        supertileFrom (squiralBlock a br bc) n ⟨u.1 / 3, hu_div⟩ ⟨v.1 / 3, hv_div⟩ := by
      rw [← ih ⟨u.1 / 3, hu_div⟩ ⟨v.1 / 3, hv_div⟩ hr' hc']
      congr 1
      · exact Fin.ext hdiv_r
      · exact Fin.ext hdiv_c
    rw [heq_s]
    congr 1
    · exact Fin.ext hmod_r
    · exact Fin.ext hmod_c

/-- The $n$-th squiral supertile $T_n := \mu^n(0)$ of size $3^n \times 3^n$. -/
def squiralSupertile (n : ℕ) : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) (Fin 2) :=
  supertileFrom 0 n

/-- Definitional unfolding of `squiralSupertile`. -/
theorem squiralSupertile_def (n : ℕ) : squiralSupertile n = supertileFrom 0 n :=
  (rfl)

/-- Evaluation of $T_0$. -/
@[simp, grind =]
theorem squiralSupertile_zero_apply (r c : Fin 1) : squiralSupertile 0 r c = 0 :=
  (rfl)

/-- Recursive evaluation of $T_{n+1}$ via `substMatrix`. -/
@[simp, grind =]
theorem squiralSupertile_succ_apply (n : ℕ) (r c : Fin (3 ^ (n + 1))) :
    squiralSupertile (n + 1) r c =
      substMatrix (squiralSupertile n)
        ⟨r.1, by have := r.2; have := pow_succ' 3 n; omega⟩
        ⟨c.1, by have := c.2; have := pow_succ' 3 n; omega⟩ :=
  (rfl)

/-- Every squiral supertile $T_n$ is symmetric under matrix transposition. -/
@[simp, grind =]
theorem squiralSupertile_transpose (n : ℕ) :
    (squiralSupertile n).transpose = squiralSupertile n :=
  supertileFrom_transpose 0 n

/-- The $3 \times 3$ block recursion for $T_{n+1}$: each of the nine $3^n \times 3^n$ blocks at
block position $(b_r, b_c) \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ equals $T_n$ on the central
cross where $\mu(0)_{b_r, b_c} = 0$, and $\mu^n(1)$ on the four corners where
$\mu(0)_{b_r, b_c} = 1$. -/
theorem squiralSupertile_succ_block (n : ℕ) (br bc : Fin 3) (u v : Fin (3 ^ n))
    (hr : br.1 * 3 ^ n + u.1 < 3 ^ (n + 1)) (hc : bc.1 * 3 ^ n + v.1 < 3 ^ (n + 1)) :
    squiralSupertile (n + 1) ⟨br.1 * 3 ^ n + u.1, hr⟩ ⟨bc.1 * 3 ^ n + v.1, hc⟩ =
      (if squiralBlock 0 br bc = 0 then squiralSupertile n else supertileFrom 1 n) u v := by
  rw [squiralSupertile_def, supertileFrom_succ_block_aux]
  have hlt := (squiralBlock 0 br bc).2
  have hval : squiralBlock 0 br bc = 0 ∨ squiralBlock 0 br bc = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · left; exact Fin.ext (by omega)
    · right; exact Fin.ext h1
  rcases hval with h | h
  · simp [h, squiralSupertile_def]
  · simp [h]

/-- Sanity check matching $T_1 = \mu(0)$. -/
theorem squiralSupertile_one_eq : squiralSupertile 1 = squiralBlock 0 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [squiralSupertile_succ_apply, substMatrix_apply]

/-- Sanity check matching $T_2 = \mu^2(0)$ at representative cells of its $9 \times 9$ grid. -/
theorem squiralSupertile_two_corners_and_center :
    squiralSupertile 2 0 0 = 0 ∧ squiralSupertile 2 0 1 = 1 ∧
      squiralSupertile 2 1 1 = 1 ∧ squiralSupertile 2 4 4 = 0 := by
  simp [squiralSupertile_succ_apply, substMatrix_apply]

/-! ### 3. Infinite squiral tiling, product-topology limit, and fixed-point characterization -/

/-- The half-width $h_n := (3^n - 1) / 2$ centering the $3^n \times 3^n$ supertile $T_n$ on the
integer square $[-h_n, h_n]^2 \subset \mathbb{Z} \times \mathbb{Z}$. -/
def supertileHalfWidth (n : ℕ) : ℕ :=
  (3 ^ n - 1) / 2

/-- Definitional unfolding of `supertileHalfWidth`. -/
theorem supertileHalfWidth_def (n : ℕ) : supertileHalfWidth n = (3 ^ n - 1) / 2 :=
  (rfl)

/-- At $n = 0$, the half-width is $0$. -/
@[simp, grind =]
theorem supertileHalfWidth_zero : supertileHalfWidth 0 = 0 :=
  (rfl)

/-- The identity $2 h_n + 1 = 3^n$. -/
theorem two_mul_supertileHalfWidth_add_one (n : ℕ) :
    2 * supertileHalfWidth n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := pow_succ' 3 n
    have h1 : 3 ^ (n + 1) - 1 = 2 * (3 * supertileHalfWidth n + 1) := by omega
    rw [supertileHalfWidth_def, h1]
    omega

/-- The step recursion $h_{n+1} = 3 h_n + 1$. -/
theorem supertileHalfWidth_succ (n : ℕ) :
    supertileHalfWidth (n + 1) = 3 * supertileHalfWidth n + 1 := by
  have h0 := two_mul_supertileHalfWidth_add_one n
  have h1 := two_mul_supertileHalfWidth_add_one (n + 1)
  have hp := pow_succ' 3 n
  omega

/-- Equivalent step recursion $h_{n+1} = h_n + 3^n$. -/
theorem supertileHalfWidth_succ_eq_add_pow (n : ℕ) :
    supertileHalfWidth (n + 1) = supertileHalfWidth n + 3 ^ n := by
  have h0 := two_mul_supertileHalfWidth_add_one n
  have h1 := supertileHalfWidth_succ n
  omega

/-- Strict lower bound $n \le h_{n+1}$ ensuring every lattice coordinate lies inside $[-h_n, h_n]$
for $n$ sufficiently large. -/
theorem le_supertileHalfWidth_succ (n : ℕ) : n ≤ supertileHalfWidth (n + 1) := by
  induction n with
  | zero => simp [supertileHalfWidth]
  | succ n ih =>
    rw [supertileHalfWidth_succ]
    omega

/-- Helper bound showing $(x + h_n).\mathrm{toNat} < 3^n$ when $-h_n \le x \le h_n$. -/
theorem toNat_lt_three_pow_of_abs_le {n : ℕ} {x : ℤ}
    (hx₁ : -(supertileHalfWidth n : ℤ) ≤ x) (hx₂ : x ≤ (supertileHalfWidth n : ℤ)) :
    (x + supertileHalfWidth n).toNat < 3 ^ n := by
  have h := two_mul_supertileHalfWidth_add_one n
  omega

/-- The centered supertile function extending $T_n$ from $[-h_n, h_n]^2$ to
$\mathbb{Z} \times \mathbb{Z}$ by $0$ outside $[-h_n, h_n]^2$. -/
def centeredSupertile (n : ℕ) (p : ℤ × ℤ) : Fin 2 :=
  if h : -(supertileHalfWidth n : ℤ) ≤ p.1 ∧ p.1 ≤ (supertileHalfWidth n : ℤ) ∧
      -(supertileHalfWidth n : ℤ) ≤ p.2 ∧ p.2 ≤ (supertileHalfWidth n : ℤ) then
    squiralSupertile n
      ⟨(p.1 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le h.1 h.2.1⟩
      ⟨(p.2 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le h.2.2.1 h.2.2.2⟩
  else 0

/-- Definitional unfolding of `centeredSupertile`. -/
theorem centeredSupertile_def (n : ℕ) (p : ℤ × ℤ) :
    centeredSupertile n p =
      if h : -(supertileHalfWidth n : ℤ) ≤ p.1 ∧ p.1 ≤ (supertileHalfWidth n : ℤ) ∧
          -(supertileHalfWidth n : ℤ) ≤ p.2 ∧ p.2 ≤ (supertileHalfWidth n : ℤ) then
        squiralSupertile n
          ⟨(p.1 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le h.1 h.2.1⟩
          ⟨(p.2 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le h.2.2.1 h.2.2.2⟩
      else 0 :=
  (rfl)

/-- Evaluation of `centeredSupertile` inside $[-h_n, h_n]^2$. -/
theorem centeredSupertile_of_mem {n : ℕ} {p : ℤ × ℤ}
    (hr₁ : -(supertileHalfWidth n : ℤ) ≤ p.1) (hr₂ : p.1 ≤ (supertileHalfWidth n : ℤ))
    (hc₁ : -(supertileHalfWidth n : ℤ) ≤ p.2) (hc₂ : p.2 ≤ (supertileHalfWidth n : ℤ)) :
    centeredSupertile n p =
      squiralSupertile n
        ⟨(p.1 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le hr₁ hr₂⟩
        ⟨(p.2 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le hc₁ hc₂⟩ := by
  rw [centeredSupertile_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hr₁, hr₂, hc₁, hc₂⟩)

/-- Step consistency of centered supertiles: because the central block $(1, 1)$ of $T_{n+1}$ is
$T_n$ and $h_{n+1} = h_n + 3^n$, `centeredSupertile (n + 1)` agrees with `centeredSupertile n` on
$[-h_n, h_n]^2$. -/
theorem centeredSupertile_succ_eq {n : ℕ} {p : ℤ × ℤ}
    (hr₁ : -(supertileHalfWidth n : ℤ) ≤ p.1) (hr₂ : p.1 ≤ (supertileHalfWidth n : ℤ))
    (hc₁ : -(supertileHalfWidth n : ℤ) ≤ p.2) (hc₂ : p.2 ≤ (supertileHalfWidth n : ℤ)) :
    centeredSupertile (n + 1) p = centeredSupertile n p := by
  have hstep := supertileHalfWidth_succ_eq_add_pow n
  have hpow_pos : 0 < 3 ^ n := Nat.pow_pos (by omega)
  have hr₁' : -(supertileHalfWidth (n + 1) : ℤ) ≤ p.1 := by omega
  have hr₂' : p.1 ≤ (supertileHalfWidth (n + 1) : ℤ) := by omega
  have hc₁' : -(supertileHalfWidth (n + 1) : ℤ) ≤ p.2 := by omega
  have hc₂' : p.2 ≤ (supertileHalfWidth (n + 1) : ℤ) := by omega
  rw [centeredSupertile_of_mem hr₁' hr₂' hc₁' hc₂', centeredSupertile_of_mem hr₁ hr₂ hc₁ hc₂]
  let u : Fin (3 ^ n) := ⟨(p.1 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le hr₁ hr₂⟩
  let v : Fin (3 ^ n) := ⟨(p.2 + supertileHalfWidth n).toNat, toNat_lt_three_pow_of_abs_le hc₁ hc₂⟩
  have hur : (p.1 + supertileHalfWidth (n + 1)).toNat = (1 : Fin 3).1 * 3 ^ n + u.1 := by
    change (p.1 + supertileHalfWidth (n + 1)).toNat = 1 * 3 ^ n + (p.1 + supertileHalfWidth n).toNat
    omega
  have hvc : (p.2 + supertileHalfWidth (n + 1)).toNat = (1 : Fin 3).1 * 3 ^ n + v.1 := by
    change (p.2 + supertileHalfWidth (n + 1)).toNat = 1 * 3 ^ n + (p.2 + supertileHalfWidth n).toNat
    omega
  have hr_lt : (1 : Fin 3).1 * 3 ^ n + u.1 < 3 ^ (n + 1) := by
    rw [← hur]
    exact toNat_lt_three_pow_of_abs_le hr₁' hr₂'
  have hc_lt : (1 : Fin 3).1 * 3 ^ n + v.1 < 3 ^ (n + 1) := by
    rw [← hvc]
    exact toNat_lt_three_pow_of_abs_le hc₁' hc₂'
  have hblock := squiralSupertile_succ_block n 1 1 u v hr_lt hc_lt
  have hb0 : squiralBlock 0 1 1 = 0 := by decide
  simp only [hb0, ↓reduceIte] at hblock
  rw [← hblock]
  congr 1
  · exact Fin.ext hur
  · exact Fin.ext hvc

private theorem supertileHalfWidth_mono {n k : ℕ} (h : n ≤ k) :
    supertileHalfWidth n ≤ supertileHalfWidth k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, supertileHalfWidth_succ]
    omega

/-- Stabilization of centered supertiles: for all $k \ge n$, `centeredSupertile k` agrees with
`centeredSupertile n` on $[-h_n, h_n]^2$. -/
theorem centeredSupertile_eq_of_le {n k : ℕ} (hnk : n ≤ k) {p : ℤ × ℤ}
    (hr₁ : -(supertileHalfWidth n : ℤ) ≤ p.1) (hr₂ : p.1 ≤ (supertileHalfWidth n : ℤ))
    (hc₁ : -(supertileHalfWidth n : ℤ) ≤ p.2) (hc₂ : p.2 ≤ (supertileHalfWidth n : ℤ)) :
    centeredSupertile k p = centeredSupertile n p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  clear hnk
  induction d with
  | zero => rfl
  | succ d ih =>
    have hmono : supertileHalfWidth n ≤ supertileHalfWidth (n + d) :=
      supertileHalfWidth_mono (Nat.le_add_right n d)
    rw [Nat.add_succ, centeredSupertile_succ_eq (by omega) (by omega) (by omega) (by omega), ih]

/-- The infinite squiral tiling $T : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$, evaluated at
each lattice point $p = (r, c)$ via the stabilized centered supertile at order
$\max(|r|, |c|) + 1$. -/
def squiralTiling (p : ℤ × ℤ) : Fin 2 :=
  centeredSupertile (max p.1.natAbs p.2.natAbs + 1) p

/-- Definitional unfolding of `squiralTiling`. -/
theorem squiralTiling_def (p : ℤ × ℤ) :
    squiralTiling p = centeredSupertile (max p.1.natAbs p.2.natAbs + 1) p :=
  (rfl)

/-- Whenever $p \in [-h_n, h_n]^2$, `squiralTiling p` equals `centeredSupertile n p`. -/
theorem squiralTiling_eq_centeredSupertile {n : ℕ} {p : ℤ × ℤ}
    (hr₁ : -(supertileHalfWidth n : ℤ) ≤ p.1) (hr₂ : p.1 ≤ (supertileHalfWidth n : ℤ))
    (hc₁ : -(supertileHalfWidth n : ℤ) ≤ p.2) (hc₂ : p.2 ≤ (supertileHalfWidth n : ℤ)) :
    squiralTiling p = centeredSupertile n p := by
  rw [squiralTiling_def]
  have hN : max p.1.natAbs p.2.natAbs ≤ supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) :=
    le_supertileHalfWidth_succ (max p.1.natAbs p.2.natAbs)
  have hNr₁ : -(supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) ≤ p.1 := by omega
  have hNr₂ : p.1 ≤ (supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) := by omega
  have hNc₁ : -(supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) ≤ p.2 := by omega
  have hNc₂ : p.2 ≤ (supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) := by omega
  rcases le_total n (max p.1.natAbs p.2.natAbs + 1) with hnN | hNn
  · exact centeredSupertile_eq_of_le hnN hr₁ hr₂ hc₁ hc₂
  · exact (centeredSupertile_eq_of_le hNn hNr₁ hNr₂ hNc₁ hNc₂).symm

/-- The centered supertiles converge to `squiralTiling` in the product topology on
$\mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$. -/
theorem tendsto_centeredSupertile :
    Filter.Tendsto centeredSupertile Filter.atTop (nhds squiralTiling) := by
  rw [tendsto_pi_nhds]
  intro p
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
  refine ⟨max p.1.natAbs p.2.natAbs + 1, fun k hk ↦ ?_⟩
  have hN : max p.1.natAbs p.2.natAbs ≤ supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) :=
    le_supertileHalfWidth_succ (max p.1.natAbs p.2.natAbs)
  have hNr₁ : -(supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) ≤ p.1 := by omega
  have hNr₂ : p.1 ≤ (supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) := by omega
  have hNc₁ : -(supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) ≤ p.2 := by omega
  have hNc₂ : p.2 ≤ (supertileHalfWidth (max p.1.natAbs p.2.natAbs + 1) : ℤ) := by omega
  rw [centeredSupertile_eq_of_le hk hNr₁ hNr₂ hNc₁ hNc₂, ← squiralTiling_def]

/-- Centered two-dimensional $3 \times 3$ block substitution $\mu$ on infinite tilings
$S : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$, mapping cell $(q_r, q_c)$ to the
$3 \times 3$ block centered on
$\{3 q_r - 1, 3 q_r, 3 q_r + 1\} \times \{3 q_c - 1, 3 q_c, 3 q_c + 1\}$. -/
def substTiling (S : ℤ × ℤ → Fin 2) (p : ℤ × ℤ) : Fin 2 :=
  squiralBlock (S ((p.1 + 1) / 3, (p.2 + 1) / 3))
    ⟨((p.1 + 1) % 3).toNat, by omega⟩
    ⟨((p.2 + 1) % 3).toNat, by omega⟩

/-- Definitional unfolding of `substTiling`. -/
theorem substTiling_def (S : ℤ × ℤ → Fin 2) (p : ℤ × ℤ) :
    substTiling S p =
      squiralBlock (S ((p.1 + 1) / 3, (p.2 + 1) / 3))
        ⟨((p.1 + 1) % 3).toNat, by omega⟩
        ⟨((p.2 + 1) % 3).toNat, by omega⟩ :=
  (rfl)

/-- Pointwise evaluation of `substTiling`. -/
@[simp, grind =]
theorem substTiling_apply (S : ℤ × ℤ → Fin 2) (r c : ℤ) :
    substTiling S (r, c) =
      squiralBlock (S ((r + 1) / 3, (c + 1) / 3))
        ⟨((r + 1) % 3).toNat, by omega⟩
        ⟨((c + 1) % 3).toNat, by omega⟩ :=
  (rfl)

/-- Applying `substTiling` to `centeredSupertile n` agrees with `centeredSupertile (n + 1)` on
$[-h_{n+1}, h_{n+1}]^2$. -/
private theorem substTiling_centeredSupertile_eq {n : ℕ} {p : ℤ × ℤ}
    (hr₁ : -(supertileHalfWidth (n + 1) : ℤ) ≤ p.1)
    (hr₂ : p.1 ≤ (supertileHalfWidth (n + 1) : ℤ))
    (hc₁ : -(supertileHalfWidth (n + 1) : ℤ) ≤ p.2)
    (hc₂ : p.2 ≤ (supertileHalfWidth (n + 1) : ℤ)) :
    substTiling (centeredSupertile n) p = centeredSupertile (n + 1) p := by
  have hstep := supertileHalfWidth_succ n
  have hqr₁ : -(supertileHalfWidth n : ℤ) ≤ (p.1 + 1) / 3 := by omega
  have hqr₂ : (p.1 + 1) / 3 ≤ (supertileHalfWidth n : ℤ) := by omega
  have hqc₁ : -(supertileHalfWidth n : ℤ) ≤ (p.2 + 1) / 3 := by omega
  have hqc₂ : (p.2 + 1) / 3 ≤ (supertileHalfWidth n : ℤ) := by omega
  rw [substTiling_def, centeredSupertile_of_mem hqr₁ hqr₂ hqc₁ hqc₂,
    centeredSupertile_of_mem hr₁ hr₂ hc₁ hc₂, squiralSupertile_succ_apply, substMatrix_apply]
  congr 1
  · congr 1
    · refine Fin.ext ?_
      change ((p.1 + 1) / 3 + supertileHalfWidth n).toNat =
        (p.1 + supertileHalfWidth (n + 1)).toNat / 3
      omega
    · refine Fin.ext ?_
      change ((p.2 + 1) / 3 + supertileHalfWidth n).toNat =
        (p.2 + supertileHalfWidth (n + 1)).toNat / 3
      omega
  · refine Fin.ext ?_
    change ((p.1 + 1) % 3).toNat = (p.1 + supertileHalfWidth (n + 1)).toNat % 3
    omega
  · refine Fin.ext ?_
    change ((p.2 + 1) % 3).toNat = (p.2 + supertileHalfWidth (n + 1)).toNat % 3
    omega

/-- The infinite squiral tiling is a fixed point of the centered $3 \times 3$ block substitution
$\mu$. -/
@[simp, grind =]
theorem substTiling_squiralTiling : substTiling squiralTiling = squiralTiling := by
  funext ⟨r, c⟩
  have hn : max r.natAbs c.natAbs ≤ supertileHalfWidth (max r.natAbs c.natAbs + 1) :=
    le_supertileHalfWidth_succ (max r.natAbs c.natAbs)
  have hstep := supertileHalfWidth_succ (max r.natAbs c.natAbs + 1)
  have hr₁ : -(supertileHalfWidth (max r.natAbs c.natAbs + 1 + 1) : ℤ) ≤ r := by omega
  have hr₂ : r ≤ (supertileHalfWidth (max r.natAbs c.natAbs + 1 + 1) : ℤ) := by omega
  have hc₁ : -(supertileHalfWidth (max r.natAbs c.natAbs + 1 + 1) : ℤ) ≤ c := by omega
  have hc₂ : c ≤ (supertileHalfWidth (max r.natAbs c.natAbs + 1 + 1) : ℤ) := by omega
  have hqr₁ : -(supertileHalfWidth (max r.natAbs c.natAbs + 1) : ℤ) ≤ (r + 1) / 3 := by omega
  have hqr₂ : (r + 1) / 3 ≤ (supertileHalfWidth (max r.natAbs c.natAbs + 1) : ℤ) := by omega
  have hqc₁ : -(supertileHalfWidth (max r.natAbs c.natAbs + 1) : ℤ) ≤ (c + 1) / 3 := by omega
  have hqc₂ : (c + 1) / 3 ≤ (supertileHalfWidth (max r.natAbs c.natAbs + 1) : ℤ) := by omega
  rw [substTiling_apply,
    squiralTiling_eq_centeredSupertile (p := ((r + 1) / 3, (c + 1) / 3)) hqr₁ hqr₂ hqc₁ hqc₂,
    ← substTiling_apply, substTiling_centeredSupertile_eq hr₁ hr₂ hc₁ hc₂,
    ← squiralTiling_eq_centeredSupertile hr₁ hr₂ hc₁ hc₂]

/-- The origin symbol of `squiralTiling` is $0$. -/
@[simp, grind =]
theorem squiralTiling_origin : squiralTiling (0, 0) = 0 := by
  rw [squiralTiling_eq_centeredSupertile (n := 0) (by simp) (by simp) (by simp) (by simp)]
  simp [centeredSupertile]

/-- Uniqueness of the squiral tiling: any tiling
$S : \mathbb{Z} \times \mathbb{Z} \to \mathrm{Fin}\,2$ satisfying $\mu(S) = S$ and $S(0, 0) = 0$
is equal to `squiralTiling`. -/
theorem eq_squiralTiling_of_substTiling_eq {S : ℤ × ℤ → Fin 2}
    (hfix : substTiling S = S) (horigin : S (0, 0) = 0) :
    S = squiralTiling := by
  have hbox : ∀ (n : ℕ) (p : ℤ × ℤ),
      -(supertileHalfWidth n : ℤ) ≤ p.1 → p.1 ≤ (supertileHalfWidth n : ℤ) →
      -(supertileHalfWidth n : ℤ) ≤ p.2 → p.2 ≤ (supertileHalfWidth n : ℤ) →
      S p = squiralTiling p := by
    intro n
    induction n with
    | zero =>
      intro ⟨r, c⟩ hr₁ hr₂ hc₁ hc₂
      have hw0 : supertileHalfWidth 0 = 0 := rfl
      have hr0 : r = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hr0 hc0
      rw [horigin, squiralTiling_origin]
    | succ n ih =>
      intro ⟨r, c⟩ hr₁ hr₂ hc₁ hc₂
      have hstep := supertileHalfWidth_succ n
      have hqr₁ : -(supertileHalfWidth n : ℤ) ≤ (r + 1) / 3 := by omega
      have hqr₂ : (r + 1) / 3 ≤ (supertileHalfWidth n : ℤ) := by omega
      have hqc₁ : -(supertileHalfWidth n : ℤ) ≤ (c + 1) / 3 := by omega
      have hqc₂ : (c + 1) / 3 ≤ (supertileHalfWidth n : ℤ) := by omega
      calc S (r, c)
        _ = substTiling S (r, c) := (congr_fun hfix (r, c)).symm
        _ = squiralBlock (S ((r + 1) / 3, (c + 1) / 3))
              ⟨((r + 1) % 3).toNat, by omega⟩ ⟨((c + 1) % 3).toNat, by omega⟩ :=
              substTiling_apply S r c
        _ = squiralBlock (squiralTiling ((r + 1) / 3, (c + 1) / 3))
              ⟨((r + 1) % 3).toNat, by omega⟩ ⟨((c + 1) % 3).toNat, by omega⟩ := by
              rw [ih ((r + 1) / 3, (c + 1) / 3) hqr₁ hqr₂ hqc₁ hqc₂]
        _ = substTiling squiralTiling (r, c) := (substTiling_apply squiralTiling r c).symm
        _ = squiralTiling (r, c) := congr_fun substTiling_squiralTiling (r, c)
  funext ⟨r, c⟩
  have hn := le_supertileHalfWidth_succ (max r.natAbs c.natAbs)
  exact hbox (max r.natAbs c.natAbs + 1) (r, c) (by omega) (by omega) (by omega) (by omega)

/-- Transpose symmetry of the infinite squiral tiling under swapping row and column coordinates. -/
@[grind =]
theorem squiralTiling_swap (r c : ℤ) : squiralTiling (c, r) = squiralTiling (r, c) := by
  let S : ℤ × ℤ → Fin 2 := fun p ↦ squiralTiling (p.2, p.1)
  have hS : S = squiralTiling := by
    apply eq_squiralTiling_of_substTiling_eq
    · funext ⟨x, y⟩
      change squiralBlock (squiralTiling ((y + 1) / 3, (x + 1) / 3))
          ⟨((x + 1) % 3).toNat, by omega⟩ ⟨((y + 1) % 3).toNat, by omega⟩ =
        squiralTiling (y, x)
      rw [squiralBlock_swap]
      exact congr_fun substTiling_squiralTiling (y, x)
    · exact squiralTiling_origin
  exact congr_fun hS (r, c)

end Papers.arxiv_2409_09847
