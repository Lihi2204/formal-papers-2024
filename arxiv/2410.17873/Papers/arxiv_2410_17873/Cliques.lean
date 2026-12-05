module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Kunt, "Solving the n-Queens Problem in
   Higher Dimensions", arXiv:2410.17873 (v1), https://arxiv.org/abs/2410.17873. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17873.IPFormulation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cube Cliques, Star Cliques, and LP Relaxation Tightening

This module formalizes Section 2.2.3 (Cube and Star Cliques, `main.tex:218-247`, Eqs. (4)-(7)),
strict LP relaxation tightening (`main.tex:205`), verification of the star-clique lower-bound
misprint (`main.tex:238`), and Figure 1 non-vacuity checks (`main.tex:226`) of Tim Kunt,
*Solving the n-Queens Problem in Higher Dimensions* (`arXiv:2410.17873v1`).

## Main declarations

- `Papers.«arxiv-2410.17873».isClique_cubeVertices`, `cube_clique_ineq_valid`: hypercube clique
  of size $2^d$ and validity of Eq. (4) (`main.tex:229-232`).
- `Papers.«arxiv-2410.17873».isClique_centeredCubeVertices`, `centered_cube_clique_ineq_valid`:
  centered hypercube clique of size $2^d + 1$ for even $h$ and validity of Eqs. (5)-(6)
  (`main.tex:233-237`).
- `Papers.«arxiv-2410.17873».isClique_starVertices`, `star_clique_ineq_valid`: cross-polytope
  star clique of size $2d + 1$ and validity of Eq. (7) (`main.tex:238-247`).
- `Papers.«arxiv-2410.17873».star_literal_bound_empty`, `star_literal_bound_h_zero_counterexample`:
  verification of the `main.tex:238` misprint $s_i - h \ge n$ (intended $s_i - h \ge 1$).
- `Papers.«arxiv-2410.17873».cube_clique_cuts_uniform_baseLP`,
  `centered_cube_clique_cuts_uniform_baseLP`, `star_clique_cuts_uniform_baseLP`: strict cuts off
  the fractional Base LP feasible point $x_s = 1/n$, verifying that the clique inequalities
  strictly restrict the Base LP relaxation (`main.tex:205`).
- `Papers.«arxiv-2410.17873».fig1_centered_cube_9_3`, `fig1_star_9_3`: concrete $(9, 3)$-board
  instances matching Figure 1 (`main.tex:226`).
-/

public section

namespace Papers.arxiv_2410_17873

open Finset SimpleGraph

/-! ### Cube Cliques (Section 2.2.3, `main.tex:229-237`, Eqs. (4)-(6)) -/

/-- A vertex $(s_1 + a_1 h, \dots, s_d + a_d h)$ of the side-$h$ hypercube anchored at $s$
(`main.tex:231`). -/
def cubeVertex (n d : ℕ) (s : Queen n d) (h : ℕ) (hs : ∀ i, s.coord i + h ≤ n)
    (a : Fin d → Fin 2) : Queen n d where
  coord i := s.coord i + (a i : ℤ) * h
  lower i := by
    have h1 := s.lower i
    have ha : (0 : ℤ) ≤ (a i : ℤ) := Int.natCast_nonneg _
    have hh : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg _
    nlinarith
  upper i := by
    have h2 := hs i
    have ha : (a i : ℤ) ≤ 1 := by have := (a i).isLt; omega
    have hh : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg _
    nlinarith

@[simp]
lemma cubeVertex_coord {n d : ℕ} {s : Queen n d} {h : ℕ} {hs : ∀ i, s.coord i + h ≤ n}
    (a : Fin d → Fin 2) (i : Fin d) :
    (cubeVertex n d s h hs a).coord i = s.coord i + (a i : ℤ) * h := by
  rw [cubeVertex]

/-- For $h \ge 1$, distinct binary indices give distinct cube vertices. -/
theorem cubeVertex_injective {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hs : ∀ i, s.coord i + h ≤ n) :
    Function.Injective (cubeVertex n d s h hs) := by
  intro a b hab
  funext i
  have hi := congrFun (congrArg Queen.coord hab) i
  simp only [cubeVertex_coord] at hi
  have hmul : ((a i : ℤ) - (b i : ℤ)) * h = 0 := by linarith
  have hh0 : (h : ℤ) ≠ 0 := by omega
  have heq : (a i : ℤ) - (b i : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_right hh0
  ext
  omega

/-- The finite set of $2^d$ hypercube vertices $\{s + h a : a \in \{0, 1\}^d\}$. -/
def cubeVertices (n d : ℕ) (s : Queen n d) (h : ℕ) (hs : ∀ i, s.coord i + h ≤ n) :
    Finset (Queen n d) :=
  Finset.univ.image (cubeVertex n d s h hs)

@[simp]
lemma mem_cubeVertices_iff {n d : ℕ} {s : Queen n d} {h : ℕ} {hs : ∀ i, s.coord i + h ≤ n}
    {q : Queen n d} :
    q ∈ cubeVertices n d s h hs ↔ ∃ a : Fin d → Fin 2, cubeVertex n d s h hs a = q := by
  simp [cubeVertices]

theorem card_cubeVertices {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hs : ∀ i, s.coord i + h ≤ n) :
    (cubeVertices n d s h hs).card = 2 ^ d := by
  rw [cubeVertices, Finset.card_image_of_injective _ (cubeVertex_injective hh hs)]
  simp

/-- The hypercube vertices form a clique in `queenGraph n d` (`main.tex:229-232`). -/
theorem isClique_cubeVertices {n d : ℕ} {s : Queen n d} {h : ℕ}
    (hs : ∀ i, s.coord i + h ≤ n) :
    (queenGraph n d).IsClique (cubeVertices n d s h hs : Set (Queen n d)) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rw [Finset.mem_coe, cubeVertices, Finset.mem_image] at hq₁ hq₂
  rcases hq₁ with ⟨a, _, rfl⟩
  rcases hq₂ with ⟨b, _, rfl⟩
  have hab : a ≠ b := fun h' ↦ hne (congrArg _ h')
  have hex : ∃ i : Fin d, a i ≠ b i := by
    by_contra hall
    push Not at hall
    exact hab (funext hall)
  rw [queenGraph_adj, attacks_def]
  refine ⟨fun h' ↦ hne (Queen.ext h'), (h : ℤ), fun i ↦ (a i : ℤ) - (b i : ℤ),
    fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only
    have ha := (a i).isLt
    have hb := (b i).isLt
    omega
  · rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp only
    intro heq
    exact hi (Fin.ext (by omega))
  · dsimp only
    simp only [cubeVertex_coord]
    ring

/-- Cube clique inequality (`main.tex:229-232`, Eq. (4)): valid for every $h \ge 1$ (in particular
for odd $h$) and every $x \in \mathrm{baseIPHull}(n, d)$. -/
theorem cube_clique_ineq_valid {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hs : ∀ i, s.coord i + h ≤ n) :
    ∀ x ∈ baseIPHull n d, ∑ a : Fin d → Fin 2, x (cubeVertex n d s h hs a) ≤ 1 := by
  intro x hx
  have hsum :
      ∑ a : Fin d → Fin 2, x (cubeVertex n d s h hs a) =
        ∑ q ∈ cubeVertices n d s h hs, x q := by
    rw [cubeVertices, Finset.sum_image (fun a _ b _ hab ↦ cubeVertex_injective hh hs hab)]
  rw [hsum]
  exact clique_ineq_valid (isClique_cubeVertices hs) x hx

/-- The center $(s_1 + h/2, \dots, s_d + h/2)$ of a side-$h$ hypercube anchored at $s$
(`main.tex:236`). -/
def cubeCenter (n d : ℕ) (s : Queen n d) (h : ℕ) (hs : ∀ i, s.coord i + h ≤ n) : Queen n d where
  coord i := s.coord i + ((h / 2 : ℕ) : ℤ)
  lower i := by
    have h1 := s.lower i
    omega
  upper i := by
    have h2 := hs i
    omega

@[simp]
lemma cubeCenter_coord {n d : ℕ} {s : Queen n d} {h : ℕ} {hs : ∀ i, s.coord i + h ≤ n}
    (i : Fin d) :
    (cubeCenter n d s h hs).coord i = s.coord i + ((h / 2 : ℕ) : ℤ) := by
  rw [cubeCenter]

/-- For $d \ge 1$ and even $h \ge 1$ (hence $h \ge 2$), the hypercube center is distinct from all
$2^d$ corners. -/
theorem cubeCenter_notMem_cubeVertices {n d : ℕ} (hd : 1 ≤ d) {s : Queen n d} {h : ℕ}
    (heven : Even h) (hh : 1 ≤ h) (hs : ∀ i, s.coord i + h ≤ n) :
    cubeCenter n d s h hs ∉ cubeVertices n d s h hs := by
  rw [cubeVertices, Finset.mem_image]
  rintro ⟨a, _, heq⟩
  rcases heven with ⟨r, rfl⟩
  have h0 := congrFun (congrArg Queen.coord heq) ⟨0, hd⟩
  simp only [cubeVertex_coord, cubeCenter_coord] at h0
  have ha := (a ⟨0, hd⟩).isLt
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv] at h0
  have hcases : (a ⟨0, hd⟩ : ℕ) = 0 ∨ (a ⟨0, hd⟩ : ℕ) = 1 := by omega
  rcases hcases with hzero | hone
  · simp only [hzero] at h0; omega
  · simp only [hone] at h0; omega

/-- The centered hypercube of $2^d + 1$ squares for even $h$ (`main.tex:233-237`). -/
def centeredCubeVertices (n d : ℕ) (s : Queen n d) (h : ℕ) (hs : ∀ i, s.coord i + h ≤ n) :
    Finset (Queen n d) :=
  insert (cubeCenter n d s h hs) (cubeVertices n d s h hs)

theorem card_centeredCubeVertices {n d : ℕ} (hd : 1 ≤ d) {s : Queen n d} {h : ℕ}
    (heven : Even h) (hh : 1 ≤ h) (hs : ∀ i, s.coord i + h ≤ n) :
    (centeredCubeVertices n d s h hs).card = 2 ^ d + 1 := by
  rw [centeredCubeVertices,
    Finset.card_insert_of_notMem (cubeCenter_notMem_cubeVertices hd heven hh hs),
    card_cubeVertices hh hs]

/-- For $d \ge 1$ and even $h$, the hypercube corners together with the center form a clique in
`queenGraph n d` (`main.tex:233-237`). -/
theorem isClique_centeredCubeVertices {n d : ℕ} (hd : 1 ≤ d) {s : Queen n d} {h : ℕ}
    (heven : Even h) (hs : ∀ i, s.coord i + h ≤ n) :
    (queenGraph n d).IsClique (centeredCubeVertices n d s h hs : Set (Queen n d)) := by
  rw [centeredCubeVertices, Finset.coe_insert, SimpleGraph.isClique_insert]
  refine ⟨isClique_cubeVertices hs, fun q hq hne ↦ ?_⟩
  rw [Finset.mem_coe, cubeVertices, Finset.mem_image] at hq
  rcases hq with ⟨a, _, rfl⟩
  rcases heven with ⟨r, rfl⟩
  have hdiv : (r + r) / 2 = r := by omega
  rw [queenGraph_adj, attacks_def]
  refine ⟨fun h' ↦ hne (Queen.ext h'), (r : ℤ), fun i ↦ 1 - 2 * (a i : ℤ),
    fun i ↦ ?_, ⟨⟨0, hd⟩, ?_⟩, fun i ↦ ?_⟩
  · dsimp only
    have ha := (a i).isLt
    omega
  · dsimp only
    have ha := (a ⟨0, hd⟩).isLt
    omega
  · dsimp only
    simp only [cubeCenter_coord, cubeVertex_coord, hdiv]
    push_cast
    ring

/-- Even-$h$ centered cube clique inequality (`main.tex:233-237`, Eqs. (5)-(6)): for $d \ge 1$,
even $h \ge 1$, and $s_i + h \le n$, every $x \in \mathrm{baseIPHull}(n, d)$ satisfies
$\sum_{a \in \{0,1\}^d} x_{s + h a} + x_{s + (h/2,\dots,h/2)} \le 1$. -/
theorem centered_cube_clique_ineq_valid {n d : ℕ} (hd : 1 ≤ d) {s : Queen n d} {h : ℕ}
    (heven : Even h) (hh : 1 ≤ h) (hs : ∀ i, s.coord i + h ≤ n) :
    ∀ x ∈ baseIPHull n d,
      (∑ a : Fin d → Fin 2, x (cubeVertex n d s h hs a)) + x (cubeCenter n d s h hs) ≤ 1 := by
  intro x hx
  have hsum :
      (∑ a : Fin d → Fin 2, x (cubeVertex n d s h hs a)) + x (cubeCenter n d s h hs) =
        ∑ q ∈ centeredCubeVertices n d s h hs, x q := by
    rw [centeredCubeVertices,
      Finset.sum_insert (cubeCenter_notMem_cubeVertices hd heven hh hs),
      cubeVertices, Finset.sum_image (fun a _ b _ hab ↦ cubeVertex_injective hh hs hab), add_comm]
  rw [hsum]
  exact clique_ineq_valid (isClique_centeredCubeVertices hd heven hs) x hx

/-! ### Star (Cross-Polytope) Cliques (Section 2.2.3, `main.tex:238-247`, Eq. (7)) -/

/-- The positive axial neighbor $s + h e_i$ of $s$ in the star clique (`main.tex:241-246`). -/
def starPlus (n d : ℕ) (s : Queen n d) (h : ℕ) (hsPlus : ∀ i, s.coord i + h ≤ n) (i : Fin d) :
    Queen n d where
  coord j := if j = i then s.coord j + h else s.coord j
  lower j := by
    have h1 := s.lower j
    split_ifs <;> omega
  upper j := by
    have h2 := s.upper j
    have h3 := hsPlus j
    split_ifs <;> omega

@[simp]
lemma starPlus_coord {n d : ℕ} {s : Queen n d} {h : ℕ} {hsPlus : ∀ i, s.coord i + h ≤ n}
    (i j : Fin d) :
    (starPlus n d s h hsPlus i).coord j = if j = i then s.coord j + h else s.coord j := by
  rw [starPlus]

/-- The negative axial neighbor $s - h e_i$ of $s$ in the star clique (`main.tex:241-246`). -/
def starMinus (n d : ℕ) (s : Queen n d) (h : ℕ) (hsMinus : ∀ i, 1 ≤ s.coord i - h) (i : Fin d) :
    Queen n d where
  coord j := if j = i then s.coord j - h else s.coord j
  lower j := by
    have h1 := s.lower j
    have h3 := hsMinus j
    split_ifs <;> omega
  upper j := by
    have h2 := s.upper j
    split_ifs <;> omega

@[simp]
lemma starMinus_coord {n d : ℕ} {s : Queen n d} {h : ℕ} {hsMinus : ∀ i, 1 ≤ s.coord i - h}
    (i j : Fin d) :
    (starMinus n d s h hsMinus i).coord j = if j = i then s.coord j - h else s.coord j := by
  rw [starMinus]

private lemma starPlus_injective {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsPlus : ∀ i, s.coord i + h ≤ n) :
    Function.Injective (starPlus n d s h hsPlus) := by
  intro i j hij
  by_contra hne
  have hi := congrFun (congrArg Queen.coord hij) i
  simp only [starPlus_coord, ↓reduceIte, hne] at hi
  omega

private lemma starMinus_injective {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsMinus : ∀ i, 1 ≤ s.coord i - h) :
    Function.Injective (starMinus n d s h hsMinus) := by
  intro i j hij
  by_contra hne
  have hi := congrFun (congrArg Queen.coord hij) i
  simp only [starMinus_coord, ↓reduceIte, hne] at hi
  omega

private lemma starPlus_ne_center {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsPlus : ∀ i, s.coord i + h ≤ n) (i : Fin d) :
    starPlus n d s h hsPlus i ≠ s := by
  intro heq
  have hi := congrFun (congrArg Queen.coord heq) i
  simp only [starPlus_coord, ↓reduceIte] at hi
  omega

private lemma starMinus_ne_center {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsMinus : ∀ i, 1 ≤ s.coord i - h) (i : Fin d) :
    starMinus n d s h hsMinus i ≠ s := by
  intro heq
  have hi := congrFun (congrArg Queen.coord heq) i
  simp only [starMinus_coord, ↓reduceIte] at hi
  omega

private lemma starPlus_ne_starMinus {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsPlus : ∀ i, s.coord i + h ≤ n) (hsMinus : ∀ i, 1 ≤ s.coord i - h) (i j : Fin d) :
    starPlus n d s h hsPlus i ≠ starMinus n d s h hsMinus j := by
  intro heq
  have hi := congrFun (congrArg Queen.coord heq) i
  simp only [starPlus_coord, starMinus_coord, ↓reduceIte] at hi
  split_ifs at hi <;> omega

/-- The $(2d + 1)$-point cross-polytope (star) clique $\{s\} \cup \{s \pm h e_i : 1 \le i \le d\}$
(`main.tex:238-247`). -/
def starVertices (n d : ℕ) (s : Queen n d) (h : ℕ)
    (hsPlus : ∀ i, s.coord i + h ≤ n) (hsMinus : ∀ i, 1 ≤ s.coord i - h) :
    Finset (Queen n d) :=
  insert s
    (Finset.univ.image (starPlus n d s h hsPlus) ∪ Finset.univ.image (starMinus n d s h hsMinus))

theorem card_starVertices {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsPlus : ∀ i, s.coord i + h ≤ n) (hsMinus : ∀ i, 1 ≤ s.coord i - h) :
    (starVertices n d s h hsPlus hsMinus).card = 2 * d + 1 := by
  have hdisj : Disjoint (Finset.univ.image (starPlus n d s h hsPlus))
      (Finset.univ.image (starMinus n d s h hsMinus)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨j, _, heq⟩
    exact starPlus_ne_starMinus hh hsPlus hsMinus i j heq.symm
  have hnotmem : s ∉ Finset.univ.image (starPlus n d s h hsPlus) ∪
      Finset.univ.image (starMinus n d s h hsMinus) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun i ↦ starPlus_ne_center hh hsPlus i, fun i ↦ starMinus_ne_center hh hsMinus i⟩
  rw [starVertices, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (starPlus_injective hh hsPlus),
    Finset.card_image_of_injective _ (starMinus_injective hh hsMinus)]
  simp
  omega

/-- Every pair of distinct points in the star (cross-polytope) $\{s\} \cup \{s \pm h e_i\}$ attacks
each other, forming a clique in `queenGraph n d` (`main.tex:238-247`). -/
theorem isClique_starVertices {n d : ℕ} {s : Queen n d} {h : ℕ}
    (hsPlus : ∀ i, s.coord i + h ≤ n) (hsMinus : ∀ i, 1 ≤ s.coord i - h) :
    (queenGraph n d).IsClique (starVertices n d s h hsPlus hsMinus : Set (Queen n d)) := by
  have hmem_char : ∀ q ∈ starVertices n d s h hsPlus hsMinus,
      q = s ∨ (∃ i, q = starPlus n d s h hsPlus i) ∨ (∃ i, q = starMinus n d s h hsMinus i) := by
    intro q hq
    simp only [starVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hq
    rcases hq with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  intro q₁ hq₁ q₂ hq₂ hne
  rw [Finset.mem_coe] at hq₁ hq₂
  rw [queenGraph_adj, attacks_def]
  refine ⟨fun h' ↦ hne (Queen.ext h'), ?_⟩
  rcases hmem_char q₁ hq₁ with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hmem_char q₂ hq₂ with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact absurd rfl hne
  · refine ⟨(h : ℤ), fun k ↦ if k = j then -1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨j, by simp⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starPlus_coord]; split_ifs <;> ring
  · refine ⟨(h : ℤ), fun k ↦ if k = j then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨j, by simp⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starMinus_coord]; split_ifs <;> ring
  · refine ⟨(h : ℤ), fun k ↦ if k = i then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starPlus_coord]; split_ifs <;> ring
  · have hij : i ≠ j := fun h' ↦ hne (by subst h'; rfl)
    refine ⟨(h : ℤ), fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0),
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp [hij]⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starPlus_coord]; split_ifs <;> ring
  · by_cases hij : i = j
    · subst hij
      refine ⟨2 * (h : ℤ), fun k ↦ if k = i then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp⟩, fun k ↦ ?_⟩
      dsimp only; simp only [starPlus_coord, starMinus_coord]; split_ifs <;> ring
    · refine ⟨(h : ℤ), fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0),
        fun k ↦ by
          dsimp only; split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hij
          · simp
          · simp
          · simp,
        ⟨i, by simp [hij]⟩, fun k ↦ ?_⟩
      dsimp only; simp only [starPlus_coord, starMinus_coord]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hij
      · ring
      · ring
      · ring
  · refine ⟨(h : ℤ), fun k ↦ if k = i then -1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starMinus_coord]; split_ifs <;> ring
  · by_cases hij : i = j
    · subst hij
      refine ⟨-2 * (h : ℤ), fun k ↦ if k = i then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp⟩, fun k ↦ ?_⟩
      dsimp only; simp only [starPlus_coord, starMinus_coord]; split_ifs <;> ring
    · refine ⟨(h : ℤ), fun k ↦ -(if k = i then 1 else 0) - (if k = j then 1 else 0),
        fun k ↦ by
          dsimp only; split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hij
          · simp
          · simp
          · simp,
        ⟨i, by simp [hij]⟩, fun k ↦ ?_⟩
      dsimp only; simp only [starPlus_coord, starMinus_coord]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hij
      · ring
      · ring
      · ring
  · have hij : i ≠ j := fun h' ↦ hne (by subst h'; rfl)
    refine ⟨(h : ℤ), fun k ↦ -(if k = i then 1 else 0) + (if k = j then 1 else 0),
      fun k ↦ by dsimp only; split_ifs <;> simp, ⟨i, by simp [hij]⟩, fun k ↦ ?_⟩
    dsimp only; simp only [starMinus_coord]; split_ifs <;> ring

/-- Star (cross-polytope) clique inequality (`main.tex:238-247`, Eq. (7)): for $h \ge 1$ and a
center $s$ satisfying $s_i + h \le n$ and $1 \le s_i - h$ (correcting the misprint $s_i - h \ge n$
on `main.tex:238`), every $x \in \mathrm{baseIPHull}(n, d)$ satisfies
$x_s + \sum_{i=1}^d (x_{s + h e_i} + x_{s - h e_i}) \le 1$. -/
theorem star_clique_ineq_valid {n d : ℕ} {s : Queen n d} {h : ℕ} (hh : 1 ≤ h)
    (hsPlus : ∀ i, s.coord i + h ≤ n) (hsMinus : ∀ i, 1 ≤ s.coord i - h) :
    ∀ x ∈ baseIPHull n d,
      x s + ∑ i : Fin d, (x (starPlus n d s h hsPlus i) + x (starMinus n d s h hsMinus i)) ≤ 1
  := by
  intro x hx
  have hdisj : Disjoint (Finset.univ.image (starPlus n d s h hsPlus))
      (Finset.univ.image (starMinus n d s h hsMinus)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨j, _, heq⟩
    exact starPlus_ne_starMinus hh hsPlus hsMinus i j heq.symm
  have hnotmem : s ∉ Finset.univ.image (starPlus n d s h hsPlus) ∪
      Finset.univ.image (starMinus n d s h hsMinus) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun i ↦ starPlus_ne_center hh hsPlus i, fun i ↦ starMinus_ne_center hh hsMinus i⟩
  have hsum :
      x s + ∑ i : Fin d, (x (starPlus n d s h hsPlus i) + x (starMinus n d s h hsMinus i)) =
        ∑ q ∈ starVertices n d s h hsPlus hsMinus, x q := by
    rw [starVertices, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab ↦ starPlus_injective hh hsPlus hab),
      Finset.sum_image (fun a _ b _ hab ↦ starMinus_injective hh hsMinus hab),
      Finset.sum_add_distrib]
  rw [hsum]
  exact clique_ineq_valid (isClique_starVertices hsPlus hsMinus) x hx

/-- Verification of the typographical misprint on `main.tex:238` ("$s_i - h \ge n$" instead of
"$s_i - h \ge 1$"): for every $d \ge 1$, $h \ge 1$, and square $s$ on the $(n, d)$-board, the
literal bound $s_i - h \ge n$ is unsatisfiable. -/
theorem star_literal_bound_empty {n d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (s : Queen n d) :
    ¬ ∀ i : Fin d, (n : ℤ) ≤ s.coord i - h := by
  intro hall
  have h0 := hall ⟨0, hd⟩
  have hup := s.upper ⟨0, hd⟩
  omega

/-- If $h = 0$ is permitted alongside the literal `main.tex:238` bound $s_i + h \le n$ and
$s_i - h \ge n$, the corner $s = (n, \dots, n)$ satisfies both bounds while the singleton integer
solution $x = \mathbf{1}_{\{s\}}$ violates Eq. (7) for every $n, d \ge 1$. -/
theorem star_literal_bound_h_zero_counterexample {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ (s : Queen n d) (x : Queen n d → ℝ),
      (∀ i, s.coord i + (0 : ℕ) ≤ n ∧ (n : ℤ) ≤ s.coord i - (0 : ℕ)) ∧
      x ∈ baseIPFeasible n d ∧
      ¬ (x s + ∑ _i : Fin d, (x s + x s) ≤ 1) := by
  let s : Queen n d := ⟨fun _ ↦ (n : ℤ), fun _ ↦ by omega, fun _ ↦ le_rfl⟩
  let x : Queen n d → ℝ := queenIndicator ({s} : Finset (Queen n d))
  have hx : x ∈ baseIPFeasible n d := by
    rw [mem_baseIPFeasible_iff]
    refine ⟨{s}, ?_, rfl⟩
    rw [isNonAttacking_iff]
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  refine ⟨s, x, fun _ ↦ ⟨by simp [s], by simp [s]⟩, hx, ?_⟩
  have hxs : x s = 1 := by simp [x]
  simp only [hxs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-! ### Strict LP Relaxation Tightening (`main.tex:205`) and Figure 1 Checks (`main.tex:226`) -/

/-- Whenever $2 \le n < 2^d$, the $h = 1$ cube clique inequality strictly cuts off the fractional
Base LP feasible point $x_s = 1/n$, restricting the LP relaxation (`main.tex:205`). -/
theorem cube_clique_cuts_uniform_baseLP {n d : ℕ} (hn2 : 2 ≤ n) (hlt : n < 2 ^ d) :
    let u : Queen n d → ℝ := fun _ ↦ (1 : ℝ) / n
    ∃ (s : Queen n d) (hs : ∀ i, s.coord i + (1 : ℕ) ≤ n),
      u ∈ baseLPPolyhedron n d ∧
      1 < ∑ a : Fin d → Fin 2, u (cubeVertex n d s 1 hs a) := by
  let s : Queen n d := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ by omega⟩
  have hs : ∀ i : Fin d, s.coord i + (1 : ℕ) ≤ n := fun _ ↦ by simp only [s]; omega
  refine ⟨s, hs, uniform_mem_baseLPPolyhedron (by omega), ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]
  rw [one_lt_div hnpos]
  exact_mod_cast hlt

/-- Whenever $3 \le n < 2^d + 1$, the $h = 2$ centered cube clique inequality strictly cuts off
the fractional Base LP feasible point $x_s = 1/n$, restricting the LP relaxation
(`main.tex:205`). -/
theorem centered_cube_clique_cuts_uniform_baseLP {n d : ℕ} (hn3 : 3 ≤ n) (hlt : n < 2 ^ d + 1) :
    let u : Queen n d → ℝ := fun _ ↦ (1 : ℝ) / n
    ∃ (s : Queen n d) (hs : ∀ i, s.coord i + (2 : ℕ) ≤ n),
      u ∈ baseLPPolyhedron n d ∧
      1 < (∑ a : Fin d → Fin 2, u (cubeVertex n d s 2 hs a)) + u (cubeCenter n d s 2 hs) := by
  let s : Queen n d := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ by omega⟩
  have hs : ∀ i : Fin d, s.coord i + (2 : ℕ) ≤ n := fun _ ↦ by simp only [s]; omega
  refine ⟨s, hs, uniform_mem_baseLPPolyhedron (by omega), ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]
  rw [← add_div, one_lt_div hnpos]
  exact_mod_cast hlt

/-- Whenever $3 \le n < 2d + 1$, the $h = 1$ star clique inequality strictly cuts off the fractional
Base LP feasible point $x_s = 1/n$, restricting the LP relaxation (`main.tex:205`). -/
theorem star_clique_cuts_uniform_baseLP {n d : ℕ} (hn3 : 3 ≤ n) (hlt : n < 2 * d + 1) :
    let u : Queen n d → ℝ := fun _ ↦ (1 : ℝ) / n
    ∃ (s : Queen n d) (hsPlus : ∀ i, s.coord i + (1 : ℕ) ≤ n)
        (hsMinus : ∀ i, 1 ≤ s.coord i - (1 : ℕ)),
      u ∈ baseLPPolyhedron n d ∧
      1 < u s + ∑ i : Fin d, (u (starPlus n d s 1 hsPlus i) + u (starMinus n d s 1 hsMinus i)) :=
  by
  let s : Queen n d := ⟨fun _ ↦ 2, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hsPlus : ∀ i : Fin d, s.coord i + (1 : ℕ) ≤ n := fun _ ↦ by simp only [s]; omega
  have hsMinus : ∀ i : Fin d, 1 ≤ s.coord i - (1 : ℕ) := fun _ ↦ by simp only [s]; omega
  refine ⟨s, hsPlus, hsMinus, uniform_mem_baseLPPolyhedron (by omega), ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrew :
      (1 : ℝ) / n + ∑ _i : Fin d, ((1 : ℝ) / n + (1 : ℝ) / n) = ((2 * d + 1 : ℕ) : ℝ) / n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hrew, one_lt_div hnpos]
  exact_mod_cast hlt

/-- Figure 1 non-vacuity check (`main.tex:226`): on the $(9, 3)$-board, the $h = 6$ centered cube
clique has $2^3 + 1 = 9$ mutually attacking squares. -/
theorem fig1_centered_cube_9_3 :
    ∃ (s : Queen 9 3) (hs : ∀ i, s.coord i + (6 : ℕ) ≤ 9),
      (queenGraph 9 3).IsClique (centeredCubeVertices 9 3 s 6 hs : Set (Queen 9 3)) ∧
      (centeredCubeVertices 9 3 s 6 hs).card = 9 := by
  let s : Queen 9 3 := ⟨fun _ ↦ 2, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hs : ∀ i : Fin 3, s.coord i + (6 : ℕ) ≤ 9 := fun _ ↦ by simp only [s]; omega
  refine ⟨s, hs,
    isClique_centeredCubeVertices (by decide) ⟨3, rfl⟩ hs,
    by rw [card_centeredCubeVertices (by decide) ⟨3, rfl⟩ (by decide) hs]; decide⟩

/-- Figure 1 non-vacuity check (`main.tex:226`): on the $(9, 3)$-board, the $h = 3$ star clique
has $2 \cdot 3 + 1 = 7$ mutually attacking squares. -/
theorem fig1_star_9_3 :
    ∃ (s : Queen 9 3) (hsPlus : ∀ i, s.coord i + (3 : ℕ) ≤ 9)
        (hsMinus : ∀ i, 1 ≤ s.coord i - (3 : ℕ)),
      (queenGraph 9 3).IsClique (starVertices 9 3 s 3 hsPlus hsMinus : Set (Queen 9 3)) ∧
      (starVertices 9 3 s 3 hsPlus hsMinus).card = 7 := by
  let s : Queen 9 3 := ⟨fun _ ↦ 5, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hsPlus : ∀ i : Fin 3, s.coord i + (3 : ℕ) ≤ 9 := fun _ ↦ by simp only [s]; omega
  have hsMinus : ∀ i : Fin 3, 1 ≤ s.coord i - (3 : ℕ) := fun _ ↦ by simp only [s]; omega
  refine ⟨s, hsPlus, hsMinus,
    isClique_starVertices hsPlus hsMinus,
    by rw [card_starVertices (by decide) hsPlus hsMinus]⟩

end Papers.arxiv_2410_17873

end
