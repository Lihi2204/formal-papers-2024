module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S Dey, Dahye Han, Yang Wang,
   "Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural
   Model Updating Problem", arXiv:2410.14163, https://arxiv.org/abs/2410.14163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2410_14163.Defs

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_14163.HyperbolaGeometry

/-!
# Two-Variable Aggregation of Bilinear Bipartite Equality Constraints

Complete proof of the two-variable ($n_1 = n_2 = 1$) exact aggregation result for two bilinear
bipartite equality constraints over $[0, 1]^2$: there always exists a finite set of at most three
aggregation weight vectors whose aggregation closure equals the convex hull of the feasible set,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_14163.exists_finite_aggClosure_eq_convexHull_one_one`:
  for any two bilinear bipartite equality constraints with $n_1 = n_2 = 1$, there exists a finite
  set $T \subseteq \mathbb{R}^2$ with $|T| \le 3$ whose aggregation closure equals
  $\mathrm{conv}(S)$.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `theorem:n1=n2=1` and `sec:proof_n1=n2=1`
    (`exists_finite_aggClosure_eq_convexHull_one_one`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

private def box2D : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def eval2D (q a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  q * p.1 * p.2 + a * p.1 + b * p.2 + c

private def set2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ box2D ∧ eval2D q₁ a₁ b₁ c₁ p = 0 ∧ eval2D q₂ a₂ b₂ c₂ p = 0}

private def agg2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ) (lam : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ box2D ∧ lam.1 * eval2D q₁ a₁ b₁ c₁ p + lam.2 * eval2D q₂ a₂ b₂ c₂ p = 0}

private def closure2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋂ lam ∈ T, convexHull ℝ (agg2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ lam)

private theorem convex_box2D : Convex ℝ box2D :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

private theorem convex_linear_slice (α β γ : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p ∈ box2D ∧ α * p.1 + β * p.2 + γ = 0} := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_box2D hp.1 hq.1 ha hb hab, ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hp2 := hp.2
  have hq2 := hq.2
  calc
    α * (a * p.1 + b * q.1) + β * (a * p.2 + b * q.2) + γ
        = a * (α * p.1 + β * p.2 + γ) + b * (α * q.1 + β * q.2 + γ) + (1 - (a + b)) * γ := by
          ring
    _ = 0 := by rw [hp2, hq2, hab]; ring

private theorem set2D_subset_agg2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ) (lam : ℝ × ℝ) :
    set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ ⊆ agg2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ lam := by
  intro p hp
  exact ⟨hp.1, by rw [hp.2.1, hp.2.2]; ring⟩

private theorem convexHull_set2D_subset_closure2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ)
    (T : Set (ℝ × ℝ)) :
    convexHull ℝ (set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂) ⊆ closure2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ T := by
  intro p hp
  simp only [closure2D, Set.mem_iInter]
  intro lam _
  exact convexHull_mono (set2D_subset_agg2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ lam) hp

private theorem ncard_le_one_singleton (x : ℝ × ℝ) : ({x} : Set (ℝ × ℝ)).ncard ≤ 1 := by
  simp

private theorem ncard_le_two_pair (x y : ℝ × ℝ) : ({x, y} : Set (ℝ × ℝ)).ncard ≤ 2 := by
  calc ({x, y} : Set (ℝ × ℝ)).ncard
      ≤ ({y} : Set (ℝ × ℝ)).ncard + 1 := Set.ncard_insert_le x {y}
    _ = 2 := by simp

private theorem ncard_le_three_triple (x y z : ℝ × ℝ) : ({x, y, z} : Set (ℝ × ℝ)).ncard ≤ 3 := by
  calc ({x, y, z} : Set (ℝ × ℝ)).ncard
      ≤ ({y, z} : Set (ℝ × ℝ)).ncard + 1 := Set.ncard_insert_le x {y, z}
    _ ≤ 2 + 1 := Nat.add_le_add_right (ncard_le_two_pair y z) 1
    _ = 3 := rfl

/-- Linear change of basis in constraint space transfers a finite aggregation witness of size
at most $3$. -/
private theorem transfer_linear_combo {q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ}
    {r₁₁ r₁₂ r₂₁ r₂₂ : ℝ} (hdet : r₁₁ * r₂₂ - r₁₂ * r₂₁ ≠ 0)
    (h : ∃ T' : Set (ℝ × ℝ), T'.Finite ∧ T'.ncard ≤ 3 ∧
      convexHull ℝ (set2D
        (r₁₁ * q₁ + r₁₂ * q₂) (r₁₁ * a₁ + r₁₂ * a₂) (r₁₁ * b₁ + r₁₂ * b₂) (r₁₁ * c₁ + r₁₂ * c₂)
        (r₂₁ * q₁ + r₂₂ * q₂) (r₂₁ * a₁ + r₂₂ * a₂) (r₂₁ * b₁ + r₂₂ * b₂) (r₂₁ * c₁ + r₂₂ * c₂)) =
      closure2D
        (r₁₁ * q₁ + r₁₂ * q₂) (r₁₁ * a₁ + r₁₂ * a₂) (r₁₁ * b₁ + r₁₂ * b₂) (r₁₁ * c₁ + r₁₂ * c₂)
        (r₂₁ * q₁ + r₂₂ * q₂) (r₂₁ * a₁ + r₂₂ * a₂) (r₂₁ * b₁ + r₂₂ * b₂) (r₂₁ * c₁ + r₂₂ * c₂)
        T') :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂) =
        closure2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ T := by
  rcases h with ⟨T', hT'fin, hT'card, hT'eq⟩
  let φ : ℝ × ℝ → ℝ × ℝ := fun μ ↦ (μ.1 * r₁₁ + μ.2 * r₂₁, μ.1 * r₁₂ + μ.2 * r₂₂)
  have heval1 : ∀ p, eval2D (r₁₁ * q₁ + r₁₂ * q₂) (r₁₁ * a₁ + r₁₂ * a₂)
      (r₁₁ * b₁ + r₁₂ * b₂) (r₁₁ * c₁ + r₁₂ * c₂) p =
      r₁₁ * eval2D q₁ a₁ b₁ c₁ p + r₁₂ * eval2D q₂ a₂ b₂ c₂ p := by
    intro p; simp only [eval2D]; ring
  have heval2 : ∀ p, eval2D (r₂₁ * q₁ + r₂₂ * q₂) (r₂₁ * a₁ + r₂₂ * a₂)
      (r₂₁ * b₁ + r₂₂ * b₂) (r₂₁ * c₁ + r₂₂ * c₂) p =
      r₂₁ * eval2D q₁ a₁ b₁ c₁ p + r₂₂ * eval2D q₂ a₂ b₂ c₂ p := by
    intro p; simp only [eval2D]; ring
  have hset_eq :
      set2D (r₁₁ * q₁ + r₁₂ * q₂) (r₁₁ * a₁ + r₁₂ * a₂)
        (r₁₁ * b₁ + r₁₂ * b₂) (r₁₁ * c₁ + r₁₂ * c₂)
        (r₂₁ * q₁ + r₂₂ * q₂) (r₂₁ * a₁ + r₂₂ * a₂)
        (r₂₁ * b₁ + r₂₂ * b₂) (r₂₁ * c₁ + r₂₂ * c₂) =
      set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ := by
    ext p
    simp only [set2D, Set.mem_ofPred, heval1, heval2]
    constructor
    · rintro ⟨hbox, h1, h2⟩
      refine ⟨hbox, ?_, ?_⟩
      · have hmul : (r₁₁ * r₂₂ - r₁₂ * r₂₁) * eval2D q₁ a₁ b₁ c₁ p = 0 := by
          calc (r₁₁ * r₂₂ - r₁₂ * r₂₁) * eval2D q₁ a₁ b₁ c₁ p
              = r₂₂ * (r₁₁ * eval2D q₁ a₁ b₁ c₁ p + r₁₂ * eval2D q₂ a₂ b₂ c₂ p) -
                r₁₂ * (r₂₁ * eval2D q₁ a₁ b₁ c₁ p + r₂₂ * eval2D q₂ a₂ b₂ c₂ p) := by ring
            _ = 0 := by rw [h1, h2]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      · have hmul : (r₁₁ * r₂₂ - r₁₂ * r₂₁) * eval2D q₂ a₂ b₂ c₂ p = 0 := by
          calc (r₁₁ * r₂₂ - r₁₂ * r₂₁) * eval2D q₂ a₂ b₂ c₂ p
              = r₁₁ * (r₂₁ * eval2D q₁ a₁ b₁ c₁ p + r₂₂ * eval2D q₂ a₂ b₂ c₂ p) -
                r₂₁ * (r₁₁ * eval2D q₁ a₁ b₁ c₁ p + r₁₂ * eval2D q₂ a₂ b₂ c₂ p) := by ring
            _ = 0 := by rw [h1, h2]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdet
    · rintro ⟨hbox, h1, h2⟩
      exact ⟨hbox, by rw [h1, h2]; ring, by rw [h1, h2]; ring⟩
  have hagg_eq : ∀ μ : ℝ × ℝ,
      agg2D (r₁₁ * q₁ + r₁₂ * q₂) (r₁₁ * a₁ + r₁₂ * a₂)
        (r₁₁ * b₁ + r₁₂ * b₂) (r₁₁ * c₁ + r₁₂ * c₂)
        (r₂₁ * q₁ + r₂₂ * q₂) (r₂₁ * a₁ + r₂₂ * a₂)
        (r₂₁ * b₁ + r₂₂ * b₂) (r₂₁ * c₁ + r₂₂ * c₂) μ =
      agg2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ (φ μ) := by
    intro μ
    ext p
    simp only [agg2D, Set.mem_ofPred, heval1, heval2, φ]
    have hlin :
        μ.1 * (r₁₁ * eval2D q₁ a₁ b₁ c₁ p + r₁₂ * eval2D q₂ a₂ b₂ c₂ p) +
          μ.2 * (r₂₁ * eval2D q₁ a₁ b₁ c₁ p + r₂₂ * eval2D q₂ a₂ b₂ c₂ p) =
        (μ.1 * r₁₁ + μ.2 * r₂₁) * eval2D q₁ a₁ b₁ c₁ p +
          (μ.1 * r₁₂ + μ.2 * r₂₂) * eval2D q₂ a₂ b₂ c₂ p := by
      ring
    rw [hlin]
  refine ⟨φ '' T', hT'fin.image φ, (Set.ncard_image_le hT'fin).trans hT'card, ?_⟩
  rw [← hset_eq, hT'eq]
  ext p
  simp only [closure2D, Set.mem_iInter, Set.mem_image]
  constructor
  · intro hp lam hlam
    rcases hlam with ⟨μ, hμ, rfl⟩
    rw [← hagg_eq μ]
    exact hp μ hμ
  · intro hp μ hμ
    rw [hagg_eq μ]
    exact hp (φ μ) ⟨μ, hμ, rfl⟩

/-- Swapping coordinates $x \leftrightarrow y$ transfers a finite aggregation witness of size
at most $3$. -/
private theorem transfer_swap_xy {q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ}
    (h : ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D q₁ b₁ a₁ c₁ q₂ b₂ a₂ c₂) =
        closure2D q₁ b₁ a₁ c₁ q₂ b₂ a₂ c₂ T) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂) =
        closure2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ T := by
  rcases h with ⟨T, hTfin, hTcard, hTeq⟩
  refine ⟨T, hTfin, hTcard, ?_⟩
  let e := LinearEquiv.prodComm ℝ ℝ ℝ
  have hset : set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ =
      e.toLinearMap '' set2D q₁ b₁ a₁ c₁ q₂ b₂ a₂ c₂ := by
    ext p
    simp only [set2D, box2D, eval2D, Set.mem_image, Set.mem_ofPred, Set.mem_prod,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨⟨hx, hy⟩, h1, h2⟩
      exact ⟨(p.2, p.1), ⟨⟨hy, hx⟩, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨q, ⟨⟨hy, hx⟩, h1, h2⟩, rfl⟩
      change (q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ q.1 ∈ Set.Icc (0 : ℝ) 1) ∧
        q₁ * q.2 * q.1 + a₁ * q.2 + b₁ * q.1 + c₁ = 0 ∧
        q₂ * q.2 * q.1 + a₂ * q.2 + b₂ * q.1 + c₂ = 0
      exact ⟨⟨hx, hy⟩, by linarith, by linarith⟩
  have hagg : ∀ lam : ℝ × ℝ,
      agg2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ lam =
        e.toLinearMap '' agg2D q₁ b₁ a₁ c₁ q₂ b₂ a₂ c₂ lam := by
    intro lam
    ext p
    simp only [agg2D, box2D, eval2D, Set.mem_image, Set.mem_ofPred, Set.mem_prod,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨⟨hx, hy⟩, h1⟩
      exact ⟨(p.2, p.1), ⟨⟨hy, hx⟩, by linarith⟩, rfl⟩
    · rintro ⟨q, ⟨⟨hy, hx⟩, h1⟩, rfl⟩
      change (q.2 ∈ Set.Icc (0 : ℝ) 1 ∧ q.1 ∈ Set.Icc (0 : ℝ) 1) ∧
        lam.1 * (q₁ * q.2 * q.1 + a₁ * q.2 + b₁ * q.1 + c₁) +
          lam.2 * (q₂ * q.2 * q.1 + a₂ * q.2 + b₂ * q.1 + c₂) = 0
      exact ⟨⟨hx, hy⟩, by linarith⟩
  rw [hset, ← LinearMap.image_convexHull e.toLinearMap, hTeq]
  ext p
  simp only [closure2D, Set.mem_image, Set.mem_iInter]
  constructor
  · rintro ⟨q, hq, rfl⟩ lam hlam
    rw [hagg lam, ← LinearMap.image_convexHull e.toLinearMap]
    exact ⟨q, hq lam hlam, rfl⟩
  · intro hp
    refine ⟨e.symm p, fun lam hlam ↦ ?_, e.apply_symm_apply p⟩
    have hplam := hp lam hlam
    rw [hagg lam, ← LinearMap.image_convexHull e.toLinearMap] at hplam
    rcases hplam with ⟨q, hq, hqp⟩
    have : q = e.symm p := by
      rw [← hqp]; exact (e.symm_apply_apply q).symm
    rwa [← this]

/-- Unified Hyperbola Sign-Inversion Lemma: for the normalized system
$f_1(x, y) = xy + a_1 x + b_1 y + c_1$, $f_2(x, y) = m x - y + b$, let
$P(x) = m x^2 + (a_1 + b_1 m + b) x + (c_1 + b_1 b)$.
For any $u \notin [0, 1]$, taking $t = u + b_1$ yields a hyperbola whose single branch intersecting
$[0, 1]^2$ enforces $P(x) \le 0$ when $P(u) > 0$, and $P(x) \ge 0$ when $P(u) < 0$, for every
$(x, y) \in \mathrm{conv}(S_{(1, t)}) \cap S_{(0, 1)}$. -/
private theorem hyperbola_sign_inversion (a₁ b₁ c₁ m b u : ℝ)
    (hu : u < 0 ∨ 1 < u) :
    (0 < m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) →
      ∀ p ∈ convexHull ℝ (agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, u + b₁)),
        p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) →
          m * p.1 ^ 2 + (a₁ + b₁ * m + b) * p.1 + (c₁ + b₁ * b) ≤ 0) ∧
    (m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) < 0 →
      ∀ p ∈ convexHull ℝ (agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, u + b₁)),
        p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) →
          0 ≤ m * p.1 ^ 2 + (a₁ + b₁ * m + b) * p.1 + (c₁ + b₁ * b)) := by
  set Pu : ℝ := m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b)
  set t : ℝ := u + b₁
  set v : ℝ := -(a₁ + t * m)
  have halg : ∀ p : ℝ × ℝ,
      1 * eval2D 1 a₁ b₁ c₁ p + t * eval2D 0 m (-1) b p =
        (p.1 - u) * (p.2 - v) + Pu := by
    intro p
    simp only [eval2D, Pu, t, v]
    ring
  have hline : ∀ p : ℝ × ℝ,
      m * p.1 - p.2 + b = 0 →
        (p.1 - u) * (p.2 - v) + Pu =
          m * p.1 ^ 2 + (a₁ + b₁ * m + b) * p.1 + (c₁ + b₁ * b) := by
    intro p hp
    have hy : p.2 = m * p.1 + b := by linarith
    rw [hy]
    simp only [Pu, t, v]
    ring
  have hline_eq : ∀ p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1), m * p.1 - p.2 + b = 0 := by
    intro p hp
    have h0 := hp.2
    simp only [eval2D] at h0
    linarith
  constructor
  · intro hPu p hp_conv hp_line
    rcases hu with hu0 | hu1
    · set C : Set (ℝ × ℝ) := {q : ℝ × ℝ | u < q.1 ∧ q.2 ≤ (-Pu) / (q.1 - u) + v}
      have hC_conv : Convex ℝ C := by
        have hconc :=
          (hyperbolaSet_neg_geometry (u := u) (v := v) (neg_lt_zero.mpr hPu)).2.2.2.2.2.1
        intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
        refine ⟨?_, ?_⟩
        · have : u < α * q₁.1 + β * q₂.1 := by
            have := convex_Ioi u hq₁.1 hq₂.1 hα hβ hαβ
            simpa [smul_eq_mul] using this
          simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using this
        · have hle := hconc.2 hq₁.1 hq₂.1 hα hβ hαβ
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hle ⊢
          nlinarith [hq₁.2, hq₂.2]
      have hsub : agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, t) ⊆ C := by
        intro q hq
        have hq1 : u < q.1 := lt_of_lt_of_le hu0 hq.1.1.1
        have hqeq : (q.1 - u) * (q.2 - v) + Pu = 0 := by
          rw [← halg q]; exact hq.2
        refine ⟨hq1, ?_⟩
        have hne : q.1 - u ≠ 0 := (sub_pos.mpr hq1).ne'
        have hq2 : q.2 = (-Pu) / (q.1 - u) + v := by
          have : q.2 - v = (-Pu) / (q.1 - u) := eq_div_of_mul_eq hne (by linarith)
          linarith
        exact le_of_eq hq2
      have hpC : p ∈ C := convexHull_min hsub hC_conv hp_conv
      have hpos : 0 < p.1 - u := sub_pos.mpr hpC.1
      have hmul : (p.1 - u) * (p.2 - v) ≤ -Pu := by
        have h1 : p.2 - v ≤ (-Pu) / (p.1 - u) := by linarith [hpC.2]
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      rw [← hline p (hline_eq p hp_line)]
      linarith
    · set C : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < u ∧ (-Pu) / (q.1 - u) + v ≤ q.2}
      have hC_conv : Convex ℝ C := by
        have hconv := (hyperbolaSet_neg_geometry (u := u) (v := v) (neg_lt_zero.mpr hPu)).2.2.2.2.1
        intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
        refine ⟨?_, ?_⟩
        · have : α * q₁.1 + β * q₂.1 < u := by
            have := convex_Iio u hq₁.1 hq₂.1 hα hβ hαβ
            simpa [smul_eq_mul] using this
          simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using this
        · have hle := hconv.2 hq₁.1 hq₂.1 hα hβ hαβ
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hle ⊢
          nlinarith [hq₁.2, hq₂.2]
      have hsub : agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, t) ⊆ C := by
        intro q hq
        have hq1 : q.1 < u := lt_of_le_of_lt hq.1.1.2 hu1
        have hqeq : (q.1 - u) * (q.2 - v) + Pu = 0 := by
          rw [← halg q]; exact hq.2
        refine ⟨hq1, ?_⟩
        have hne : q.1 - u ≠ 0 := (sub_neg.mpr hq1).ne
        have hq2 : q.2 = (-Pu) / (q.1 - u) + v := by
          have : q.2 - v = (-Pu) / (q.1 - u) := eq_div_of_mul_eq hne (by linarith)
          linarith
        exact le_of_eq hq2.symm
      have hpC : p ∈ C := convexHull_min hsub hC_conv hp_conv
      have hneg : p.1 - u < 0 := sub_neg.mpr hpC.1
      have hmul : (p.1 - u) * (p.2 - v) ≤ -Pu := by
        have h1 : (-Pu) / (p.1 - u) ≤ p.2 - v := by linarith [hpC.2]
        have := mul_le_mul_of_nonpos_left h1 hneg.le
        rwa [mul_div_cancel₀ _ hneg.ne] at this
      rw [← hline p (hline_eq p hp_line)]
      linarith
  · intro hPu p hp_conv hp_line
    have hnegPu : 0 < -Pu := neg_pos.mpr hPu
    rcases hu with hu0 | hu1
    · set C : Set (ℝ × ℝ) := {q : ℝ × ℝ | u < q.1 ∧ (-Pu) / (q.1 - u) + v ≤ q.2}
      have hC_conv : Convex ℝ C := by
        have hconv := (hyperbolaSet_pos_geometry (u := u) (v := v) hnegPu).2.2.2.2.1
        intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
        refine ⟨?_, ?_⟩
        · have : u < α * q₁.1 + β * q₂.1 := by
            have := convex_Ioi u hq₁.1 hq₂.1 hα hβ hαβ
            simpa [smul_eq_mul] using this
          simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using this
        · have hle := hconv.2 hq₁.1 hq₂.1 hα hβ hαβ
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hle ⊢
          nlinarith [hq₁.2, hq₂.2]
      have hsub : agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, t) ⊆ C := by
        intro q hq
        have hq1 : u < q.1 := lt_of_lt_of_le hu0 hq.1.1.1
        have hqeq : (q.1 - u) * (q.2 - v) + Pu = 0 := by
          rw [← halg q]; exact hq.2
        refine ⟨hq1, ?_⟩
        have hne : q.1 - u ≠ 0 := (sub_pos.mpr hq1).ne'
        have hq2 : q.2 = (-Pu) / (q.1 - u) + v := by
          have : q.2 - v = (-Pu) / (q.1 - u) := eq_div_of_mul_eq hne (by linarith)
          linarith
        exact le_of_eq hq2.symm
      have hpC : p ∈ C := convexHull_min hsub hC_conv hp_conv
      have hpos : 0 < p.1 - u := sub_pos.mpr hpC.1
      have hmul : -Pu ≤ (p.1 - u) * (p.2 - v) := by
        have h1 : (-Pu) / (p.1 - u) ≤ p.2 - v := by linarith [hpC.2]
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      rw [← hline p (hline_eq p hp_line)]
      linarith
    · set C : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < u ∧ q.2 ≤ (-Pu) / (q.1 - u) + v}
      have hC_conv : Convex ℝ C := by
        have hconc := (hyperbolaSet_pos_geometry (u := u) (v := v) hnegPu).2.2.2.2.2.1
        intro q₁ hq₁ q₂ hq₂ α β hα hβ hαβ
        refine ⟨?_, ?_⟩
        · have : α * q₁.1 + β * q₂.1 < u := by
            have := convex_Iio u hq₁.1 hq₂.1 hα hβ hαβ
            simpa [smul_eq_mul] using this
          simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using this
        · have hle := hconc.2 hq₁.1 hq₂.1 hα hβ hαβ
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hle ⊢
          nlinarith [hq₁.2, hq₂.2]
      have hsub : agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, t) ⊆ C := by
        intro q hq
        have hq1 : q.1 < u := lt_of_le_of_lt hq.1.1.2 hu1
        have hqeq : (q.1 - u) * (q.2 - v) + Pu = 0 := by
          rw [← halg q]; exact hq.2
        refine ⟨hq1, ?_⟩
        have hne : q.1 - u ≠ 0 := (sub_neg.mpr hq1).ne
        have hq2 : q.2 = (-Pu) / (q.1 - u) + v := by
          have : q.2 - v = (-Pu) / (q.1 - u) := eq_div_of_mul_eq hne (by linarith)
          linarith
        exact le_of_eq hq2
      have hpC : p ∈ C := convexHull_min hsub hC_conv hp_conv
      have hneg : p.1 - u < 0 := sub_neg.mpr hpC.1
      have hmul : -Pu ≤ (p.1 - u) * (p.2 - v) := by
        have h1 : p.2 - v ≤ (-Pu) / (p.1 - u) := by linarith [hpC.2]
        have := mul_le_mul_of_nonpos_left h1 hneg.le
        rwa [mul_div_cancel₀ _ hneg.ne] at this
      rw [← hline p (hline_eq p hp_line)]
      linarith

private theorem agg2D_line_convex (a₁ b₁ c₁ m b : ℝ) :
    convexHull ℝ (agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1)) =
      agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
  refine Convex.convexHull_eq ?_
  have heq : agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) =
      {p : ℝ × ℝ | p ∈ box2D ∧ m * p.1 + (-1) * p.2 + b = 0} := by
    ext p
    simp only [agg2D, eval2D, Set.mem_ofPred]
    constructor <;> rintro ⟨hbox, h⟩ <;> exact ⟨hbox, by linarith⟩
  rw [heq]
  exact convex_linear_slice m (-1) b

private theorem mem_set2D_of_P_zero {a₁ b₁ c₁ m b : ℝ} {p : ℝ × ℝ}
    (h1 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1))
    (hP : m * p.1 ^ 2 + (a₁ + b₁ * m + b) * p.1 + (c₁ + b₁ * b) = 0) :
    p ∈ set2D 1 a₁ b₁ c₁ 0 m (-1) b := by
  have hline : m * p.1 - p.2 + b = 0 := by
    have h0 := h1.2
    simp only [eval2D] at h0
    linarith
  have hy : p.2 = m * p.1 + b := by linarith
  refine ⟨h1.1, ?_, ?_⟩
  · simp only [eval2D]
    rw [hy]
    linarith
  · simp only [eval2D]
    linarith

private theorem exists_agg2D_of_sign_pair {a₁ b₁ c₁ m b u₁ u₂ : ℝ}
    (hu₁ : u₁ < 0 ∨ 1 < u₁) (hu₂ : u₂ < 0 ∨ 1 < u₂)
    (hP₁ : 0 < m * u₁ ^ 2 + (a₁ + b₁ * m + b) * u₁ + (c₁ + b₁ * b))
    (hP₂ : m * u₂ ^ 2 + (a₁ + b₁ * m + b) * u₂ + (c₁ + b₁ * b) < 0) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D 1 a₁ b₁ c₁ 0 m (-1) b) =
        closure2D 1 a₁ b₁ c₁ 0 m (-1) b T := by
  refine ⟨{(0, 1), (1, u₁ + b₁), (1, u₂ + b₁)}, by simp, ncard_le_three_triple _ _ _, ?_⟩
  apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
  intro p hp
  simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
    rw [← agg2D_line_convex]
    exact hp (0, 1) (Or.inl rfl)
  have hp1 := hp (1, u₁ + b₁) (Or.inr (Or.inl rfl))
  have hp2 := hp (1, u₂ + b₁) (Or.inr (Or.inr rfl))
  have hle := (hyperbola_sign_inversion a₁ b₁ c₁ m b u₁ hu₁).1 hP₁ p hp1 hp0
  have hge := (hyperbola_sign_inversion a₁ b₁ c₁ m b u₂ hu₂).2 hP₂ p hp2 hp0
  exact subset_convexHull ℝ _ (mem_set2D_of_P_zero hp0 (le_antisymm hle hge))

/-- Normalized system $f_1 = xy + a_1 x + b_1 y + c_1$, $f_2 = m x - y + b$ when $m = 0$. -/
private theorem exists_agg2D_normalized_m_zero (a₁ b₁ c₁ b : ℝ) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D 1 a₁ b₁ c₁ 0 0 (-1) b) =
        closure2D 1 a₁ b₁ c₁ 0 0 (-1) b T := by
  set α : ℝ := a₁ + b
  set β : ℝ := c₁ + b₁ * b
  by_cases hα : α = 0
  · have hP_const : ∀ x : ℝ,
        (0 : ℝ) * x ^ 2 + (a₁ + b₁ * 0 + b) * x + (c₁ + b₁ * b) = β := by
      intro x
      calc (0 : ℝ) * x ^ 2 + (a₁ + b₁ * 0 + b) * x + (c₁ + b₁ * b)
          = α * x + β := by simp only [α, β]; ring
        _ = β := by rw [hα]; ring
    by_cases hβ : β = 0
    · refine ⟨{(0, 1)}, by simp, (ncard_le_one_singleton _).trans (by norm_num), ?_⟩
      apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
      intro p hp
      simp only [closure2D, Set.mem_iInter, Set.mem_singleton_iff] at hp
      have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 0 (-1) b (0, 1) := by
        rw [← agg2D_line_convex]; exact hp (0, 1) rfl
      refine subset_convexHull ℝ _ (mem_set2D_of_P_zero hp0 ?_)
      rw [hP_const, hβ]
    · rcases lt_or_gt_of_ne hβ with hβneg | hβpos
      · refine ⟨{(0, 1), (1, -1 + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
        apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
        intro p hp
        simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 0 (-1) b (0, 1) := by
          rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
        have hp1 := hp (1, -1 + b₁) (Or.inr rfl)
        have hP : (0 : ℝ) * (-1) ^ 2 + (a₁ + b₁ * 0 + b) * (-1) + (c₁ + b₁ * b) < 0 := by
          rw [hP_const]; exact hβneg
        have hge := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b (-1) (Or.inl (by norm_num))).2
          hP p hp1 hp0
        rw [hP_const] at hge
        exact False.elim (not_le_of_gt hβneg hge)
      · refine ⟨{(0, 1), (1, -1 + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
        apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
        intro p hp
        simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 0 (-1) b (0, 1) := by
          rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
        have hp1 := hp (1, -1 + b₁) (Or.inr rfl)
        have hP : 0 < (0 : ℝ) * (-1) ^ 2 + (a₁ + b₁ * 0 + b) * (-1) + (c₁ + b₁ * b) := by
          rw [hP_const]; exact hβpos
        have hle := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b (-1) (Or.inl (by norm_num))).1
          hP p hp1 hp0
        rw [hP_const] at hle
        exact False.elim (not_le_of_gt hβpos hle)
  · set xstar : ℝ := -β / α
    have hP_eq : ∀ x, (0 : ℝ) * x ^ 2 + (a₁ + b₁ * 0 + b) * x + (c₁ + b₁ * b) =
        α * (x - xstar) := by
      intro x
      calc (0 : ℝ) * x ^ 2 + (a₁ + b₁ * 0 + b) * x + (c₁ + b₁ * b)
          = α * x + β := by simp only [α, β]; ring
        _ = α * x + α * (β / α) := by rw [mul_div_cancel₀ β hα]
        _ = α * (x - xstar) := by simp only [xstar]; ring
    by_cases hx0 : xstar < 0
    · refine ⟨{(0, 1), (1, 2 + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
      apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
      intro p hp
      simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 0 (-1) b (0, 1) := by
        rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
      have hp1 := hp (1, 2 + b₁) (Or.inr rfl)
      have hxpos : 0 < p.1 - xstar := by linarith [hp0.1.1.1]
      rcases lt_or_gt_of_ne hα with hαneg | hαpos
      · have hP2 : (0 : ℝ) * 2 ^ 2 + (a₁ + b₁ * 0 + b) * 2 + (c₁ + b₁ * b) < 0 := by
          rw [hP_eq]; exact mul_neg_of_neg_of_pos hαneg (by linarith)
        have hge := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b 2 (Or.inr (by norm_num))).2
          hP2 p hp1 hp0
        rw [hP_eq] at hge
        have : α * (p.1 - xstar) < 0 := mul_neg_of_neg_of_pos hαneg hxpos
        linarith
      · have hP2 : 0 < (0 : ℝ) * 2 ^ 2 + (a₁ + b₁ * 0 + b) * 2 + (c₁ + b₁ * b) := by
          rw [hP_eq]; exact mul_pos hαpos (by linarith)
        have hle := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b 2 (Or.inr (by norm_num))).1
          hP2 p hp1 hp0
        rw [hP_eq] at hle
        have : 0 < α * (p.1 - xstar) := mul_pos hαpos hxpos
        linarith
    · by_cases hx1 : 1 < xstar
      · refine ⟨{(0, 1), (1, -1 + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
        apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
        intro p hp
        simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 0 (-1) b (0, 1) := by
          rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
        have hp1 := hp (1, -1 + b₁) (Or.inr rfl)
        have hxneg : p.1 - xstar < 0 := by linarith [hp0.1.1.2]
        rcases lt_or_gt_of_ne hα with hαneg | hαpos
        · have hPm : 0 < (0 : ℝ) * (-1) ^ 2 + (a₁ + b₁ * 0 + b) * (-1) + (c₁ + b₁ * b) := by
            rw [hP_eq]; exact mul_pos_of_neg_of_neg hαneg (by linarith)
          have hle := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b (-1) (Or.inl (by norm_num))).1
            hPm p hp1 hp0
          rw [hP_eq] at hle
          have : 0 < α * (p.1 - xstar) := mul_pos_of_neg_of_neg hαneg hxneg
          linarith
        · have hPm : (0 : ℝ) * (-1) ^ 2 + (a₁ + b₁ * 0 + b) * (-1) + (c₁ + b₁ * b) < 0 := by
            rw [hP_eq]; exact mul_neg_of_pos_of_neg hαpos (by linarith)
          have hge := (hyperbola_sign_inversion a₁ b₁ c₁ 0 b (-1) (Or.inl (by norm_num))).2
            hPm p hp1 hp0
          rw [hP_eq] at hge
          have : α * (p.1 - xstar) < 0 := mul_neg_of_pos_of_neg hαpos hxneg
          linarith
      · push Not at hx0 hx1
        rcases lt_or_gt_of_ne hα with hαneg | hαpos
        · refine exists_agg2D_of_sign_pair (u₁ := -1) (u₂ := 2)
            (Or.inl (by norm_num)) (Or.inr (by norm_num)) ?_ ?_
          · rw [hP_eq]; exact mul_pos_of_neg_of_neg hαneg (by linarith)
          · rw [hP_eq]; exact mul_neg_of_neg_of_pos hαneg (by linarith)
        · refine exists_agg2D_of_sign_pair (u₁ := 2) (u₂ := -1)
            (Or.inr (by norm_num)) (Or.inl (by norm_num)) ?_ ?_
          · rw [hP_eq]; exact mul_pos hαpos (by linarith)
          · rw [hP_eq]; exact mul_neg_of_pos_of_neg hαpos (by linarith)

/-- Helper for the quadratic case $m \neq 0$ with two distinct real roots $x_1 < x_2$ where
at least one root satisfies $x_k \notin [0, 1]$ (or both roots lie in $[0, 1]^2$). -/
private theorem exists_agg2D_quad_root_cases (a₁ b₁ c₁ m b x₁ x₂ : ℝ) (hm : m ≠ 0)
    (hxlt : x₁ < x₂)
    (hPfac : ∀ x, m * x ^ 2 + (a₁ + b₁ * m + b) * x + (c₁ + b₁ * b) = m * (x - x₁) * (x - x₂))
    (hcase :
      ((x₁ ∈ Set.Icc (0 : ℝ) 1 ∧ m * x₁ + b ∈ Set.Icc (0 : ℝ) 1) ∧
       (x₂ ∈ Set.Icc (0 : ℝ) 1 ∧ m * x₂ + b ∈ Set.Icc (0 : ℝ) 1)) ∨
      (x₁ ∉ Set.Icc (0 : ℝ) 1 ∨ x₂ ∉ Set.Icc (0 : ℝ) 1)) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D 1 a₁ b₁ c₁ 0 m (-1) b) =
        closure2D 1 a₁ b₁ c₁ 0 m (-1) b T := by
  set p₁ : ℝ × ℝ := (x₁, m * x₁ + b)
  set p₂ : ℝ × ℝ := (x₂, m * x₂ + b)
  have hp_in_of_box : ∀ x : ℝ, (x = x₁ ∨ x = x₂) →
      x ∈ Set.Icc (0 : ℝ) 1 → m * x + b ∈ Set.Icc (0 : ℝ) 1 →
      (x, m * x + b) ∈ set2D 1 a₁ b₁ c₁ 0 m (-1) b := by
    intro x hx hxbox hybox
    refine mem_set2D_of_P_zero ?_ ?_
    · refine ⟨⟨hxbox, hybox⟩, ?_⟩
      simp only [eval2D]; ring
    · rw [hPfac]
      rcases hx with rfl | rfl <;> ring
  have hsign_outer : ∀ u : ℝ, (u < 0 ∨ 1 < u) → (u < x₁ ∨ x₂ < u) →
      ∀ p ∈ convexHull ℝ (agg2D 1 a₁ b₁ c₁ 0 m (-1) b (1, u + b₁)),
        p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) → (p.1 - x₁) * (p.1 - x₂) ≤ 0 := by
    intro u hu hout p hp1 hp0
    have hprod_pos : 0 < (u - x₁) * (u - x₂) := by
      rcases hout with hlt | hgt
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hm with hmneg | hmpos
    · have hPu : m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) < 0 := by
        rw [hPfac, mul_assoc]; exact mul_neg_of_neg_of_pos hmneg hprod_pos
      have hge := (hyperbola_sign_inversion a₁ b₁ c₁ m b u hu).2 hPu p hp1 hp0
      rw [hPfac, mul_assoc] at hge
      nlinarith
    · have hPu : 0 < m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) := by
        rw [hPfac, mul_assoc]; exact mul_pos hmpos hprod_pos
      have hle := (hyperbola_sign_inversion a₁ b₁ c₁ m b u hu).1 hPu p hp1 hp0
      rw [hPfac, mul_assoc] at hle
      nlinarith
  have hpair_from_roots : ∀ u₁ u₂ : ℝ,
      (u₁ < 0 ∨ 1 < u₁) → (u₂ < 0 ∨ 1 < u₂) →
      (u₁ < x₁ ∨ x₂ < u₁) → (x₁ < u₂ ∧ u₂ < x₂) →
      ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
        convexHull ℝ (set2D 1 a₁ b₁ c₁ 0 m (-1) b) =
          closure2D 1 a₁ b₁ c₁ 0 m (-1) b T := by
    intro u₁ u₂ hu₁ hu₂ hout hin
    have hprod1 : 0 < (u₁ - x₁) * (u₁ - x₂) := by
      rcases hout with hlt | hgt
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    have hprod2 : (u₂ - x₁) * (u₂ - x₂) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hm with hmneg | hmpos
    · refine exists_agg2D_of_sign_pair hu₂ hu₁ ?_ ?_
      · rw [hPfac, mul_assoc]; exact mul_pos_of_neg_of_neg hmneg hprod2
      · rw [hPfac, mul_assoc]; exact mul_neg_of_neg_of_pos hmneg hprod1
    · refine exists_agg2D_of_sign_pair hu₁ hu₂ ?_ ?_
      · rw [hPfac, mul_assoc]; exact mul_pos hmpos hprod1
      · rw [hPfac, mul_assoc]; exact mul_neg_of_pos_of_neg hmpos hprod2
  rcases hcase with ⟨⟨hx1box, hy1box⟩, ⟨hx2box, hy2box⟩⟩ | hout_box
  · refine ⟨{(0, 1), (1, -1 + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
    apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
    intro p hp
    simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
      rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
    have hp1 := hp (1, -1 + b₁) (Or.inr rfl)
    have hle : (p.1 - x₁) * (p.1 - x₂) ≤ 0 :=
      hsign_outer (-1) (Or.inl (by norm_num)) (Or.inl (by linarith [hx1box.1])) p hp1 hp0
    have hge1 : x₁ ≤ p.1 := by nlinarith
    have hle2 : p.1 ≤ x₂ := by nlinarith
    have hy : p.2 = m * p.1 + b := by
      have h0 := hp0.2; simp only [eval2D] at h0; linarith
    have hp₁_mem : p₁ ∈ set2D 1 a₁ b₁ c₁ 0 m (-1) b :=
      hp_in_of_box x₁ (Or.inl rfl) hx1box hy1box
    have hp₂_mem : p₂ ∈ set2D 1 a₁ b₁ c₁ 0 m (-1) b :=
      hp_in_of_box x₂ (Or.inr rfl) hx2box hy2box
    set θ : ℝ := (x₂ - p.1) / (x₂ - x₁)
    have hdx : 0 < x₂ - x₁ := sub_pos.mpr hxlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle2) hdx.le
    have h1mθ : 1 - θ = (p.1 - x₁) / (x₂ - x₁) := by
      rw [eq_div_iff hdx.ne']
      calc (1 - θ) * (x₂ - x₁) = (x₂ - x₁) - θ * (x₂ - x₁) := by ring
        _ = (x₂ - x₁) - (x₂ - p.1) := by simp only [θ]; rw [div_mul_cancel₀ _ hdx.ne']
        _ = p.1 - x₁ := by ring
    have hθ1 : 0 ≤ 1 - θ := by
      rw [h1mθ]; exact div_nonneg (sub_nonneg.mpr hge1) hdx.le
    have hcomb : θ • p₁ + (1 - θ) • p₂ = p := by
      ext
      · simp only [p₁, p₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1mθ, θ]
        calc (x₂ - p.1) / (x₂ - x₁) * x₁ + (p.1 - x₁) / (x₂ - x₁) * x₂
            = ((x₂ - p.1) * x₁ + (p.1 - x₁) * x₂) / (x₂ - x₁) := by
                rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
          _ = p.1 := by rw [div_eq_iff hdx.ne']; ring
      · simp only [p₁, p₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy, h1mθ, θ]
        calc (x₂ - p.1) / (x₂ - x₁) * (m * x₁ + b) + (p.1 - x₁) / (x₂ - x₁) * (m * x₂ + b)
            = ((x₂ - p.1) * (m * x₁ + b) + (p.1 - x₁) * (m * x₂ + b)) / (x₂ - x₁) := by
                rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
          _ = m * p.1 + b := by rw [div_eq_iff hdx.ne']; ring
    rw [← hcomb]
    exact mem_convexHull_two hp₁_mem hp₂_mem hθ0 hθ1 (by ring)
  · by_cases h1 : x₁ < 0
    · by_cases h2 : x₂ ≤ 0
      · refine ⟨{(0, 1), (1, (x₁ - 1) + b₁)}, by simp,
          (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
        apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
        intro p hp
        simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
          rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
        have hp1 := hp (1, (x₁ - 1) + b₁) (Or.inr rfl)
        have hle := hsign_outer (x₁ - 1) (Or.inl (by linarith)) (Or.inl (by linarith)) p hp1 hp0
        have hp_ge : 0 ≤ (p.1 - x₁) * (p.1 - x₂) :=
          mul_nonneg (by linarith [hp0.1.1.1]) (by linarith [hp0.1.1.1])
        have hzero : (p.1 - x₁) * (p.1 - x₂) = 0 := le_antisymm hle hp_ge
        refine subset_convexHull ℝ _ (mem_set2D_of_P_zero hp0 ?_)
        rw [hPfac, mul_assoc, hzero, mul_zero]
      · push Not at h2
        exact hpair_from_roots (x₁ - 1) (x₁ / 2) (Or.inl (by linarith)) (Or.inl (by linarith))
          (Or.inl (by linarith)) ⟨by linarith, by linarith⟩
    · push Not at h1
      have h2 : 1 < x₂ := by
        rcases hout_box with h1out | h2out
        · simp only [Set.mem_Icc, not_and_or, not_le] at h1out
          rcases h1out with hlt | hgt <;> linarith
        · simp only [Set.mem_Icc, not_and_or, not_le] at h2out
          rcases h2out with hlt | hgt <;> linarith
      by_cases h1lt : 1 ≤ x₁
      · refine ⟨{(0, 1), (1, -1 + b₁)}, by simp,
          (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
        apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
        intro p hp
        simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
          rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
        have hp1 := hp (1, -1 + b₁) (Or.inr rfl)
        have hle := hsign_outer (-1) (Or.inl (by norm_num)) (Or.inl (by linarith)) p hp1 hp0
        have hp_ge : 0 ≤ (p.1 - x₁) * (p.1 - x₂) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hp0.1.1.2]) (by linarith [hp0.1.1.2])
        have hzero : (p.1 - x₁) * (p.1 - x₂) = 0 := le_antisymm hle hp_ge
        refine subset_convexHull ℝ _ (mem_set2D_of_P_zero hp0 ?_)
        rw [hPfac, mul_assoc, hzero, mul_zero]
      · push Not at h1lt
        exact hpair_from_roots (-1) ((1 + x₂) / 2) (Or.inl (by norm_num)) (Or.inr (by linarith))
          (Or.inl (by linarith)) ⟨by linarith, by linarith⟩

/-- Normalized system $f_1 = xy + a_1 x + b_1 y + c_1$, $f_2 = m x - y + b$ when $m \neq 0$. -/
private theorem exists_agg2D_normalized_m_ne_zero (a₁ b₁ c₁ m b : ℝ) (hm : m ≠ 0) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D 1 a₁ b₁ c₁ 0 m (-1) b) =
        closure2D 1 a₁ b₁ c₁ 0 m (-1) b T := by
  set B : ℝ := a₁ + b₁ * m + b
  set C : ℝ := c₁ + b₁ * b
  set Δ : ℝ := B ^ 2 - 4 * m * C
  by_cases hΔ : Δ ≤ 0
  · have hmsq : ∀ x, m * (m * x ^ 2 + B * x + C) = (m * x + B / 2) ^ 2 + (-Δ) / 4 := by
      intro x; simp only [Δ]; ring
    have hu_ex : ∃ u : ℝ, u < 0 ∧ m * u + B / 2 ≠ 0 := by
      by_cases h1 : m * (-1) + B / 2 ≠ 0
      · exact ⟨-1, by norm_num, h1⟩
      · push Not at h1
        exact ⟨-2, by norm_num, by intro h2; apply hm; linarith⟩
    rcases hu_ex with ⟨u, hu0, hune⟩
    have hmPu : 0 < m * (m * u ^ 2 + B * u + C) := by
      rw [hmsq]
      have hsq : 0 < (m * u + B / 2) ^ 2 := sq_pos_of_ne_zero hune
      linarith
    refine ⟨{(0, 1), (1, u + b₁)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
    apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
    intro p hp
    simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hp0 : p ∈ agg2D 1 a₁ b₁ c₁ 0 m (-1) b (0, 1) := by
      rw [← agg2D_line_convex]; exact hp (0, 1) (Or.inl rfl)
    have hp1 := hp (1, u + b₁) (Or.inr rfl)
    have hmPx_ge : 0 ≤ m * (m * p.1 ^ 2 + B * p.1 + C) := by
      rw [hmsq]
      nlinarith [sq_nonneg (m * p.1 + B / 2)]
    have hmPx_le : m * (m * p.1 ^ 2 + B * p.1 + C) ≤ 0 := by
      have hBdef : B = a₁ + b₁ * m + b := rfl
      have hCdef : C = c₁ + b₁ * b := rfl
      rcases lt_or_gt_of_ne hm with hmneg | hmpos
      · have hPu : m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) < 0 := by
          nlinarith [hmPu, hBdef, hCdef]
        have hge := (hyperbola_sign_inversion a₁ b₁ c₁ m b u (Or.inl hu0)).2 hPu p hp1 hp0
        nlinarith [hBdef, hCdef]
      · have hPu : 0 < m * u ^ 2 + (a₁ + b₁ * m + b) * u + (c₁ + b₁ * b) := by
          nlinarith [hmPu, hBdef, hCdef]
        have hle := (hyperbola_sign_inversion a₁ b₁ c₁ m b u (Or.inl hu0)).1 hPu p hp1 hp0
        nlinarith [hBdef, hCdef]
    have hP0 : m * p.1 ^ 2 + (a₁ + b₁ * m + b) * p.1 + (c₁ + b₁ * b) = 0 := by
      have hmul0 : m * (m * p.1 ^ 2 + B * p.1 + C) = 0 := le_antisymm hmPx_le hmPx_ge
      exact (mul_eq_zero.mp hmul0).resolve_left hm
    exact subset_convexHull ℝ _ (mem_set2D_of_P_zero hp0 hP0)
  · push Not at hΔ
    set s : ℝ := Real.sqrt Δ
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
    set r₁ : ℝ := (-B - s) / (2 * m)
    set r₂ : ℝ := (-B + s) / (2 * m)
    set x₁ : ℝ := min r₁ r₂
    set x₂ : ℝ := max r₁ r₂
    have h2m : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
    have hr_ne : r₁ ≠ r₂ := by
      intro heq
      have : -B - s = -B + s := by
        have := congrArg (fun t ↦ t * (2 * m)) heq
        simp only [r₁, r₂] at this
        rwa [div_mul_cancel₀ _ h2m, div_mul_cancel₀ _ h2m] at this
      linarith
    have hxlt : x₁ < x₂ := by
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · simp [x₁, x₂, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [x₁, x₂, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have hPfac : ∀ x, m * x ^ 2 + (a₁ + b₁ * m + b) * x + (c₁ + b₁ * b) =
        m * (x - x₁) * (x - x₂) := by
      intro x
      have hmin_max : (x - x₁) * (x - x₂) = (x - r₁) * (x - r₂) := by
        rcases le_total r₁ r₂ with hle | hle
        · simp [x₁, x₂, min_eq_left hle, max_eq_right hle]
        · simp [x₁, x₂, min_eq_right hle, max_eq_left hle]; ring
      rw [mul_assoc, hmin_max]
      have h4m : 4 * m ≠ 0 := mul_ne_zero (by norm_num) hm
      apply mul_left_cancel₀ h4m
      have hr1_mul : 2 * m * (x - r₁) = 2 * m * x + B + s := by
        simp only [r₁]
        calc 2 * m * (x - (-B - s) / (2 * m))
            = 2 * m * x - (-B - s) / (2 * m) * (2 * m) := by ring
          _ = 2 * m * x + B + s := by rw [div_mul_cancel₀ _ h2m]; ring
      have hr2_mul : 2 * m * (x - r₂) = 2 * m * x + B - s := by
        simp only [r₂]
        calc 2 * m * (x - (-B + s) / (2 * m))
            = 2 * m * x - (-B + s) / (2 * m) * (2 * m) := by ring
          _ = 2 * m * x + B - s := by rw [div_mul_cancel₀ _ h2m]; ring
      calc 4 * m * (m * x ^ 2 + (a₁ + b₁ * m + b) * x + (c₁ + b₁ * b))
          = (2 * m * x + B) ^ 2 - Δ := by simp only [Δ, B, C]; ring
        _ = (2 * m * x + B) ^ 2 - s ^ 2 := by rw [hs_sq]
        _ = (2 * m * x + B + s) * (2 * m * x + B - s) := by ring
        _ = (2 * m * (x - r₁)) * (2 * m * (x - r₂)) := by rw [← hr1_mul, ← hr2_mul]
        _ = 4 * m * (m * ((x - r₁) * (x - r₂))) := by ring
    by_cases hboth :
        ((x₁ ∈ Set.Icc (0 : ℝ) 1 ∧ m * x₁ + b ∈ Set.Icc (0 : ℝ) 1) ∧
         (x₂ ∈ Set.Icc (0 : ℝ) 1 ∧ m * x₂ + b ∈ Set.Icc (0 : ℝ) 1)) ∨
        (x₁ ∉ Set.Icc (0 : ℝ) 1 ∨ x₂ ∉ Set.Icc (0 : ℝ) 1)
    · exact exists_agg2D_quad_root_cases a₁ b₁ c₁ m b x₁ x₂ hm hxlt hPfac hboth
    · rcases not_or.mp hboth with ⟨hnotboth, hnotout⟩
      rcases not_or.mp hnotout with ⟨hx1in, hx2in⟩
      rw [not_not] at hx1in hx2in
      have hyout : m * x₁ + b ∉ Set.Icc (0 : ℝ) 1 ∨ m * x₂ + b ∉ Set.Icc (0 : ℝ) 1 := by
        by_contra hall
        rcases not_or.mp hall with ⟨hy1, hy2⟩
        rw [not_not] at hy1 hy2
        exact hnotboth ⟨⟨hx1in, hy1⟩, ⟨hx2in, hy2⟩⟩
      apply transfer_swap_xy
      have hdet : (1 : ℝ) * (-m⁻¹) - 0 * 0 ≠ 0 := by
        simp [hm]
      apply transfer_linear_combo (r₁₁ := 1) (r₁₂ := 0) (r₂₁ := 0) (r₂₂ := -m⁻¹) hdet
      have hcoef7 : 0 * a₁ + (-m⁻¹) * m = -1 := by
        rw [zero_mul, zero_add, neg_mul, inv_mul_cancel₀ hm]
      have hcoef :
          (1 * (1 : ℝ) + 0 * 0 = 1) ∧
          (1 * b₁ + 0 * (-1) = b₁) ∧
          (1 * a₁ + 0 * m = a₁) ∧
          (1 * c₁ + 0 * b = c₁) ∧
          (0 * (1 : ℝ) + (-m⁻¹) * 0 = 0) ∧
          (0 * b₁ + (-m⁻¹) * (-1) = m⁻¹) ∧
          (0 * c₁ + (-m⁻¹) * b = -b / m) :=
        ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      rw [hcoef.1, hcoef.2.1, hcoef.2.2.1, hcoef.2.2.2.1,
        hcoef.2.2.2.2.1, hcoef.2.2.2.2.2.1, hcoef7, hcoef.2.2.2.2.2.2]
      set y₁ : ℝ := m * x₁ + b
      set y₂ : ℝ := m * x₂ + b
      set w₁ : ℝ := min y₁ y₂
      set w₂ : ℝ := max y₁ y₂
      have hy_ne : y₁ ≠ y₂ := by
        intro heq
        have : m * (x₁ - x₂) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hm h0
        · linarith
      have hwlt : w₁ < w₂ := by
        rcases lt_or_gt_of_ne hy_ne with hlt | hgt
        · simp [w₁, w₂, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
        · simp [w₁, w₂, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
      have hQfac : ∀ y,
          m⁻¹ * y ^ 2 + (b₁ + a₁ * m⁻¹ + -b / m) * y + (c₁ + a₁ * (-b / m)) =
            m⁻¹ * (y - w₁) * (y - w₂) := by
        intro y
        have hmin_max : (y - w₁) * (y - w₂) = (y - y₁) * (y - y₂) := by
          rcases le_total y₁ y₂ with hle | hle
          · simp [w₁, w₂, min_eq_left hle, max_eq_right hle]
          · simp [w₁, w₂, min_eq_right hle, max_eq_left hle]; ring
        rw [mul_assoc, hmin_max]
        apply mul_left_cancel₀ hm
        have hPx := hPfac ((y - b) / m)
        have h1 : m * ((y - b) / m - x₁) = y - y₁ := by
          simp only [y₁]
          calc m * ((y - b) / m - x₁) = (y - b) / m * m - m * x₁ := by ring
            _ = y - (m * x₁ + b) := by rw [div_mul_cancel₀ _ hm]; ring
        have h2 : m * ((y - b) / m - x₂) = y - y₂ := by
          simp only [y₂]
          calc m * ((y - b) / m - x₂) = (y - b) / m * m - m * x₂ := by ring
            _ = y - (m * x₂ + b) := by rw [div_mul_cancel₀ _ hm]; ring
        have hlhs :
            m * (m⁻¹ * y ^ 2 + (b₁ + a₁ * m⁻¹ + -b / m) * y + (c₁ + a₁ * (-b / m))) =
              m * (m * ((y - b) / m) ^ 2 + (a₁ + b₁ * m + b) * ((y - b) / m) +
                (c₁ + b₁ * b)) := by
          have hm_inv : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
          have hm_div : ∀ z : ℝ, m * (z / m) = z := fun z ↦ mul_div_cancel₀ z hm
          calc m * (m⁻¹ * y ^ 2 + (b₁ + a₁ * m⁻¹ + -b / m) * y + (c₁ + a₁ * (-b / m)))
              = (m * m⁻¹) * y ^ 2 + m * b₁ * y + a₁ * (m * m⁻¹) * y + (m * (-b / m)) * y +
                  m * c₁ + a₁ * (m * (-b / m)) := by ring
            _ = y ^ 2 + m * b₁ * y + a₁ * y - b * y + m * c₁ - a₁ * b := by
                rw [hm_inv, hm_div]; ring
            _ = (m * ((y - b) / m)) ^ 2 + (a₁ + b₁ * m + b) * (m * ((y - b) / m)) +
                  m * (c₁ + b₁ * b) := by
                rw [hm_div]; ring
            _ = m * (m * ((y - b) / m) ^ 2 + (a₁ + b₁ * m + b) * ((y - b) / m) +
                  (c₁ + b₁ * b)) := by ring
        calc m * (m⁻¹ * y ^ 2 + (b₁ + a₁ * m⁻¹ + -b / m) * y + (c₁ + a₁ * (-b / m)))
            = m * (m * ((y - b) / m) ^ 2 + (a₁ + b₁ * m + b) * ((y - b) / m) +
                (c₁ + b₁ * b)) := hlhs
          _ = m * (m * (((y - b) / m - x₁) * ((y - b) / m - x₂))) := by
              rw [hPx, mul_assoc]
          _ = (m * ((y - b) / m - x₁)) * (m * ((y - b) / m - x₂)) := by ring
          _ = (y - y₁) * (y - y₂) := by rw [h1, h2]
          _ = (m * m⁻¹) * ((y - y₁) * (y - y₂)) := by rw [mul_inv_cancel₀ hm, one_mul]
          _ = m * (m⁻¹ * ((y - y₁) * (y - y₂))) := by ring
      have hwout : w₁ ∉ Set.Icc (0 : ℝ) 1 ∨ w₂ ∉ Set.Icc (0 : ℝ) 1 := by
        rcases le_total y₁ y₂ with hle | hle
        · simpa [w₁, w₂, min_eq_left hle, max_eq_right hle] using hyout
        · simpa [w₁, w₂, min_eq_right hle, max_eq_left hle] using hyout.symm
      exact exists_agg2D_quad_root_cases b₁ a₁ c₁ m⁻¹ (-b / m) w₁ w₂ (inv_ne_zero hm) hwlt
        hQfac (Or.inr hwout)

/-- Complete 2D aggregation theorem for any two bilinear bipartite constraints in
$(x, y) \in [0, 1]^2$. -/
private theorem exists_agg2D (q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ : ℝ) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (set2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂) =
        closure2D q₁ a₁ b₁ c₁ q₂ a₂ b₂ c₂ T := by
  by_cases hq12 : q₁ = 0 ∧ q₂ = 0
  · rcases hq12 with ⟨rfl, rfl⟩
    refine ⟨{(1, 0), (0, 1)}, by simp, (ncard_le_two_pair _ _).trans (by norm_num), ?_⟩
    apply Set.Subset.antisymm (convexHull_set2D_subset_closure2D _ _ _ _ _ _ _ _ _)
    intro p hp
    simp only [closure2D, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hc1 : convexHull ℝ (agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (1, 0)) =
        agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (1, 0) := by
      refine Convex.convexHull_eq ?_
      have heq : agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (1, 0) =
          {q : ℝ × ℝ | q ∈ box2D ∧ a₁ * q.1 + b₁ * q.2 + c₁ = 0} := by
        ext q; simp only [agg2D, eval2D, Set.mem_ofPred]
        constructor <;> rintro ⟨hbox, h⟩ <;> exact ⟨hbox, by linarith⟩
      rw [heq]; exact convex_linear_slice a₁ b₁ c₁
    have hc2 : convexHull ℝ (agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (0, 1)) =
        agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (0, 1) := by
      refine Convex.convexHull_eq ?_
      have heq : agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (0, 1) =
          {q : ℝ × ℝ | q ∈ box2D ∧ a₂ * q.1 + b₂ * q.2 + c₂ = 0} := by
        ext q; simp only [agg2D, eval2D, Set.mem_ofPred]
        constructor <;> rintro ⟨hbox, h⟩ <;> exact ⟨hbox, by linarith⟩
      rw [heq]; exact convex_linear_slice a₂ b₂ c₂
    have h1 : p ∈ agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (1, 0) := by
      rw [← hc1]; exact hp (1, 0) (Or.inl rfl)
    have h2 : p ∈ agg2D 0 a₁ b₁ c₁ 0 a₂ b₂ c₂ (0, 1) := by
      rw [← hc2]; exact hp (0, 1) (Or.inr rfl)
    refine subset_convexHull ℝ _ ⟨h1.1, ?_, ?_⟩
    · have := h1.2; linarith
    · have := h2.2; linarith
  · have hred : ∀ a₁' b₁' c₁' α β γ : ℝ,
        ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
          convexHull ℝ (set2D 1 a₁' b₁' c₁' 0 α β γ) =
            closure2D 1 a₁' b₁' c₁' 0 α β γ T := by
      intro a₁' b₁' c₁' α β γ
      by_cases hβ : β ≠ 0
      · have hdet : (1 : ℝ) * (-β⁻¹) - 0 * 0 ≠ 0 := by simp [hβ]
        apply transfer_linear_combo (r₁₁ := 1) (r₁₂ := 0) (r₂₁ := 0) (r₂₂ := -β⁻¹) hdet
        have hcoef7 : 0 * b₁' + (-β⁻¹) * β = -1 := by
          rw [zero_mul, zero_add, neg_mul, inv_mul_cancel₀ hβ]
        have hcoef :
            (1 * (1 : ℝ) + 0 * 0 = 1) ∧
            (1 * a₁' + 0 * α = a₁') ∧
            (1 * b₁' + 0 * β = b₁') ∧
            (1 * c₁' + 0 * γ = c₁') ∧
            (0 * (1 : ℝ) + (-β⁻¹) * 0 = 0) ∧
            (0 * a₁' + (-β⁻¹) * α = -α / β) ∧
            (0 * c₁' + (-β⁻¹) * γ = -γ / β) :=
          ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
        rw [hcoef.1, hcoef.2.1, hcoef.2.2.1, hcoef.2.2.2.1,
          hcoef.2.2.2.2.1, hcoef.2.2.2.2.2.1, hcoef7, hcoef.2.2.2.2.2.2]
        by_cases hm : -α / β = 0
        · rw [hm]; exact exists_agg2D_normalized_m_zero a₁' b₁' c₁' (-γ / β)
        · exact exists_agg2D_normalized_m_ne_zero a₁' b₁' c₁' (-α / β) (-γ / β) hm
      · push Not at hβ
        subst hβ
        by_cases hα : α ≠ 0
        · apply transfer_swap_xy
          have hdet : (1 : ℝ) * (-α⁻¹) - 0 * 0 ≠ 0 := by simp [hα]
          apply transfer_linear_combo (r₁₁ := 1) (r₁₂ := 0) (r₂₁ := 0) (r₂₂ := -α⁻¹) hdet
          have hcoef7 : 0 * a₁' + (-α⁻¹) * α = -1 := by
            rw [zero_mul, zero_add, neg_mul, inv_mul_cancel₀ hα]
          have hcoef :
              (1 * (1 : ℝ) + 0 * 0 = 1) ∧
              (1 * b₁' + 0 * 0 = b₁') ∧
              (1 * a₁' + 0 * α = a₁') ∧
              (1 * c₁' + 0 * γ = c₁') ∧
              (0 * (1 : ℝ) + (-α⁻¹) * 0 = 0) ∧
              (0 * b₁' + (-α⁻¹) * 0 = 0) ∧
              (0 * c₁' + (-α⁻¹) * γ = -γ / α) :=
            ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
          rw [hcoef.1, hcoef.2.1, hcoef.2.2.1, hcoef.2.2.2.1,
            hcoef.2.2.2.2.1, hcoef.2.2.2.2.2.1, hcoef7, hcoef.2.2.2.2.2.2]
          exact exists_agg2D_normalized_m_zero b₁' a₁' c₁' (-γ / α)
        · push Not at hα
          subst hα
          by_cases hγ : γ = 0
          · subst hγ
            refine ⟨{(1, 0)}, by simp, (ncard_le_one_singleton _).trans (by norm_num), ?_⟩
            have hset_eq : set2D 1 a₁' b₁' c₁' 0 0 0 0 =
                agg2D 1 a₁' b₁' c₁' 0 0 0 0 (1, 0) := by
              ext p; simp [set2D, agg2D, eval2D]
            rw [hset_eq]
            ext p; simp [closure2D]
          · refine ⟨{(0, 1)}, by simp, (ncard_le_one_singleton _).trans (by norm_num), ?_⟩
            have hagg_empty : agg2D 1 a₁' b₁' c₁' 0 0 0 γ (0, 1) = ∅ := by
              ext p
              simp only [agg2D, eval2D, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, h⟩
              apply hγ
              linarith
            have hset_empty : set2D 1 a₁' b₁' c₁' 0 0 0 γ = ∅ := by
              ext p
              simp only [set2D, eval2D, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, _, h⟩
              apply hγ
              linarith
            rw [hset_empty]
            ext p
            simp [closure2D, hagg_empty]
    by_cases hq1 : q₁ ≠ 0
    · have hdet : q₁⁻¹ * 1 - 0 * (-q₂ / q₁) ≠ 0 := by simp [hq1]
      apply transfer_linear_combo (r₁₁ := q₁⁻¹) (r₁₂ := 0) (r₂₁ := -q₂ / q₁) (r₂₂ := 1) hdet
      have h1 : q₁⁻¹ * q₁ + 0 * q₂ = 1 := by rw [inv_mul_cancel₀ hq1, zero_mul, add_zero]
      have h2 : (-q₂ / q₁) * q₁ + 1 * q₂ = 0 := by rw [div_mul_cancel₀ _ hq1]; ring
      rw [h1, h2]
      exact hred _ _ _ _ _ _
    · push Not at hq1
      have hq2 : q₂ ≠ 0 := fun h ↦ hq12 ⟨hq1, h⟩
      subst hq1
      have hdet : 0 * 0 - q₂⁻¹ * 1 ≠ 0 := by simp [hq2]
      apply transfer_linear_combo (r₁₁ := 0) (r₁₂ := q₂⁻¹) (r₂₁ := 1) (r₂₂ := 0) hdet
      have h1 : 0 * (0 : ℝ) + q₂⁻¹ * q₂ = 1 := by rw [zero_mul, zero_add, inv_mul_cancel₀ hq2]
      have h2 : (1 : ℝ) * 0 + 0 * q₂ = 0 := by ring
      rw [h1, h2]
      exact hred _ _ _ _ _ _

private def equivOneOne : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 0, p.2 0)
  invFun q := (fun _ ↦ q.1, fun _ ↦ q.2)
  left_inv p := by
    ext i <;> fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bbEval_one_one (Q : Matrix (Fin 1) (Fin 1) ℝ) (a b : Fin 1 → ℝ) (c : ℝ)
    (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bbEval Q a b c p = eval2D (Q 0 0) (a 0) (b 0) c (equivOneOne p) := by
  simp only [bbEval_apply, eval2D, equivOneOne, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
  ring

private theorem mem_unitBox_one_one_iff (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ unitBox 1 1 ↔ equivOneOne p ∈ box2D := by
  simp only [mem_unitBox_iff, box2D, Set.mem_prod, equivOneOne, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1 0, h2 0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by fin_cases i; exact h1, fun j ↦ by fin_cases j; exact h2⟩

/-- For any two bilinear bipartite equality constraints in two variables ($n_1 = n_2 = 1$), there
exists a finite set $T \subseteq \mathbb{R}^2$ of cardinality at most $3$ whose aggregation closure
equals $\mathrm{conv}(S)$. -/
theorem exists_finite_aggClosure_eq_convexHull_one_one
    (Q₁ Q₂ : Matrix (Fin 1) (Fin 1) ℝ) (a₁ a₂ : Fin 1 → ℝ)
    (b₁ b₂ : Fin 1 → ℝ) (c₁ c₂ : ℝ) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧ T.ncard ≤ 3 ∧
      convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) =
        aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T := by
  rcases exists_agg2D (Q₁ 0 0) (a₁ 0) (b₁ 0) c₁ (Q₂ 0 0) (a₂ 0) (b₂ 0) c₂ with
    ⟨T, hTfin, hTcard, hTeq⟩
  refine ⟨T, hTfin, hTcard, ?_⟩
  have hbb_eq :
      bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ =
        equivOneOne.symm.toLinearMap ''
          set2D (Q₁ 0 0) (a₁ 0) (b₁ 0) c₁ (Q₂ 0 0) (a₂ 0) (b₂ 0) c₂ := by
    ext p
    simp only [mem_bbSet_iff, mem_unitBox_one_one_iff, bbEval_one_one, set2D, Set.mem_image,
      Set.mem_ofPred, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hp
      exact ⟨equivOneOne p, hp, equivOneOne.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      simpa [equivOneOne.apply_symm_apply] using hq
  have hagg_eq : ∀ lam : ℝ × ℝ,
      aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam =
        equivOneOne.symm.toLinearMap ''
          agg2D (Q₁ 0 0) (a₁ 0) (b₁ 0) c₁ (Q₂ 0 0) (a₂ 0) (b₂ 0) c₂ lam := by
    intro lam
    ext p
    simp only [mem_aggSet_iff, mem_unitBox_one_one_iff, bbEval_one_one, agg2D, Set.mem_image,
      Set.mem_ofPred, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hp
      exact ⟨equivOneOne p, hp, equivOneOne.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      simpa [equivOneOne.apply_symm_apply] using hq
  rw [hbb_eq, ← LinearMap.image_convexHull equivOneOne.symm.toLinearMap, hTeq]
  ext p
  simp only [mem_aggClosure_iff, closure2D, Set.mem_image, Set.mem_iInter]
  constructor
  · rintro ⟨q, hq, rfl⟩ lam hlam
    rw [hagg_eq lam, ← LinearMap.image_convexHull equivOneOne.symm.toLinearMap]
    exact ⟨q, hq lam hlam, rfl⟩
  · intro hp
    refine ⟨equivOneOne p, fun lam hlam ↦ ?_, equivOneOne.symm_apply_apply p⟩
    have hplam := hp lam hlam
    rw [hagg_eq lam, ← LinearMap.image_convexHull equivOneOne.symm.toLinearMap] at hplam
    rcases hplam with ⟨q, hq, hqp⟩
    have : q = equivOneOne p := by
      rw [← hqp]; exact (equivOneOne.apply_symm_apply q).symm
    rwa [← this]

end

end Papers.arxiv_2410_14163
