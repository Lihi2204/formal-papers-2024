module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Shiguang Feng, Lvzhou Li,
   "Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma",
   arXiv:2403.02057, https://arxiv.org/abs/2403.02057, DOI:
   https://doi.org/10.1007/s11704-025-50626-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fixed-Point Quantum Search and Quasi-Chebyshev Polynomials

This module defines the mathematical objects of Guanzhong Li, Shiguang Feng, and Lvzhou Li,
*Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma* (`arXiv:2403.02057`):

## Main definitions

* `Papers.arxiv_2403_02057.arccot`: the inverse cotangent function $\mathrm{arccot}(x) =
  \pi/2 - \arctan(x)$.
* `Papers.arxiv_2403_02057.tanTerm`: the periodic tangent sequence $t(n) = \tan(n\pi/L)$
  indexed by `ZMod L`.
* `Papers.arxiv_2403_02057.quasiChebyshevAngle`, `quasiChebyshevPoly`, `quasiChebyshevNum`,
  `quasiChebyshevDen`: the angles $\phi_n$, recursive quasi-Chebyshev polynomials $a_n(x)$,
  numerators $N_n^\gamma(x)$, and denominators $D_n(\gamma)$ (Section 3.1, Section 4.1).
* `Papers.arxiv_2403_02057.StarTiling`, `LineTiling`: square-and-domino tilings of the cyclic
  $L$-star and the $n$-line, together with their weights, rotation, and reflection (Section 4.2).
* `Papers.arxiv_2403_02057.phaseShiftState`, `phaseShiftMarked`, `generalizedGrover`,
  `groverProcedure`, `fixedPointAlpha`, `fixedPointBeta`, `markedSubspace`: the generalized
  Grover iteration $G(\alpha, \beta) = S_0(\beta) S_M(\alpha)$ and fixed-point quantum search
  angle schedule (Section 2, Eqs. (1)–(2)).
-/

public section

namespace Papers.arxiv_2403_02057

open Polynomial
open scoped InnerProductSpace

/-! ### Trigonometric and Quasi-Chebyshev Definitions -/

/-- The principal inverse cotangent $\mathrm{arccot}(x) = \pi / 2 - \arctan(x) \in (0, \pi)$,
matching the convention $\pi - 2\,\mathrm{arccot}(y) = 2\arctan(y)$ and
$-2\,\mathrm{arccot}(y) + \pi = 2\arctan(y)$ in `arXiv:2403.02057` Eq. (17). -/
noncomputable def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

/-- Reflection identity $\pi - 2\,\mathrm{arccot}(x) = 2\arctan(x)$. -/
theorem pi_sub_two_mul_arccot (x : ℝ) :
    Real.pi - 2 * arccot x = 2 * Real.arctan x := by
  rw [arccot]; ring

/-- Complementary reflection identity $-2\,\mathrm{arccot}(x) + \pi = 2\arctan(x)$. -/
theorem neg_two_mul_arccot_add_pi (x : ℝ) :
    -2 * arccot x + Real.pi = 2 * Real.arctan x := by
  rw [arccot]; ring

/-- The periodic tangent term $t(n) = \tan(n \pi / L)$ indexed by `n : ZMod L`. -/
noncomputable def tanTerm (L : ℕ) (n : ZMod L) : ℝ :=
  Real.tan ((n.val : ℝ) * Real.pi / L)

/-- Value of `tanTerm L n` in terms of `Real.tan`. -/
theorem tanTerm_eq_tan (L : ℕ) (n : ZMod L) :
    tanTerm L n = Real.tan ((n.val : ℝ) * Real.pi / L) := by
  rfl

/-- The scaled tangent parameter $t_n = \sqrt{1 - \gamma^2} \tan(n\pi / (2l+1))$. -/
noncomputable def scaledTan (l : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1))

/-- Expansion of `scaledTan` in terms of `Real.sqrt` and `Real.tan`. -/
theorem scaledTan_eq (l : ℕ) (γ : ℝ) (n : ℕ) :
    scaledTan l γ n = Real.sqrt (1 - γ ^ 2) * Real.tan ((n : ℝ) * Real.pi / (2 * l + 1)) := by
  rfl

/-- Zero value $t_0 = 0$. -/
@[simp]
theorem scaledTan_zero (l : ℕ) (γ : ℝ) : scaledTan l γ 0 = 0 := by
  simp [scaledTan]

/-- At $\gamma = 1$, all scaled tangents vanish. -/
@[simp]
theorem scaledTan_one (l : ℕ) (n : ℕ) : scaledTan l 1 n = 0 := by
  simp [scaledTan]

/-- The scaled tangent parameter indexed by `ZMod (2 * l + 1)`. -/
noncomputable def scaledTanZMod (l : ℕ) (γ : ℝ) (n : ZMod (2 * l + 1)) : ℝ :=
  Real.sqrt (1 - γ ^ 2) * tanTerm (2 * l + 1) n

/-- Expansion of `scaledTanZMod` in terms of `tanTerm`. -/
theorem scaledTanZMod_eq (l : ℕ) (γ : ℝ) (n : ZMod (2 * l + 1)) :
    scaledTanZMod l γ n = Real.sqrt (1 - γ ^ 2) * tanTerm (2 * l + 1) n := by
  rfl

/-- At $\gamma = 1$, `scaledTanZMod` vanishes identically. -/
@[simp]
theorem scaledTanZMod_one (l : ℕ) (n : ZMod (2 * l + 1)) : scaledTanZMod l 1 n = 0 := by
  simp [scaledTanZMod]

/-- The quasi-Chebyshev angles
$\phi_n = 2 \arctan(\sqrt{1 - \gamma^2} \tan(n \pi / (2l+1)))$ from `arXiv:2403.02057`
Eq. `eq:phi_n_def`. -/
noncomputable def quasiChebyshevAngle (l : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  2 * Real.arctan (scaledTan l γ n)

/-- Formula for `quasiChebyshevAngle` in terms of `scaledTan`. -/
theorem quasiChebyshevAngle_eq (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevAngle l γ n = 2 * Real.arctan (scaledTan l γ n) := by
  rfl

/-- The general recursive quasi-Chebyshev polynomial sequence $a_n(X) \in \mathbb{C}[X]$ defined
for arbitrary angles $\phi : \mathbb{N} \to \mathbb{R}$ by $a_0(X) = 1$, $a_1(X) = X$, and
$a_{n+1}(X) = X(1 + e^{-i\phi_n}) a_n(X) - e^{-i\phi_n} a_{n-1}(X)$ for $n \ge 1$
(`arXiv:2403.02057` Lemma 1 and Lemma 2). -/
noncomputable def quasiChebyshevPoly (φ : ℕ → ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | n + 2 =>
    X * C (1 + Complex.exp (-Complex.I * (φ (n + 1) : ℂ))) * quasiChebyshevPoly φ (n + 1) -
      C (Complex.exp (-Complex.I * (φ (n + 1) : ℂ))) * quasiChebyshevPoly φ n

/-- Base value $a_0(X) = 1$. -/
@[simp]
theorem quasiChebyshevPoly_zero (φ : ℕ → ℝ) : quasiChebyshevPoly φ 0 = 1 := by
  rfl

/-- Base value $a_1(X) = X$. -/
@[simp]
theorem quasiChebyshevPoly_one (φ : ℕ → ℝ) : quasiChebyshevPoly φ 1 = X := by
  rfl

/-- Recurrence step for `quasiChebyshevPoly`. -/
@[simp]
theorem quasiChebyshevPoly_succ_succ (φ : ℕ → ℝ) (n : ℕ) :
    quasiChebyshevPoly φ (n + 2) =
      X * C (1 + Complex.exp (-Complex.I * (φ (n + 1) : ℂ))) * quasiChebyshevPoly φ (n + 1) -
        C (Complex.exp (-Complex.I * (φ (n + 1) : ℂ))) * quasiChebyshevPoly φ n := by
  rfl

/-- Congruence of `quasiChebyshevPoly` when angle sequences agree on indices $1, \dots, n - 1$. -/
theorem quasiChebyshevPoly_congr {φ ψ : ℕ → ℝ} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k < n → φ k = ψ k) :
    quasiChebyshevPoly φ n = quasiChebyshevPoly ψ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      rw [quasiChebyshevPoly_succ_succ, quasiChebyshevPoly_succ_succ]
      rw [h (m + 1) (by omega) (by omega)]
      rw [ih (m + 1) (by omega) (fun k hk1 hk2 ↦ h k hk1 (by omega))]
      rw [ih m (by omega) (fun k hk1 hk2 ↦ h k hk1 (by omega))]

/-- The denominator $D_n(\gamma) = \prod_{k=0}^{n-1} (1 + i t_k)$ from Section 4.1 of
`arXiv:2403.02057`. -/
noncomputable def quasiChebyshevDen (l : ℕ) (γ : ℝ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 + Complex.I * (scaledTan l γ k : ℂ))

/-- Product formula for `quasiChebyshevDen`. -/
theorem quasiChebyshevDen_eq_prod (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevDen l γ n = ∏ k ∈ Finset.range n, (1 + Complex.I * (scaledTan l γ k : ℂ)) := by
  rfl

/-- Base value $D_0(\gamma) = 1$. -/
@[simp]
theorem quasiChebyshevDen_zero (l : ℕ) (γ : ℝ) : quasiChebyshevDen l γ 0 = 1 := by
  simp [quasiChebyshevDen]

/-- Value $D_1(\gamma) = 1$ since $t_0 = 0$. -/
@[simp]
theorem quasiChebyshevDen_one (l : ℕ) (γ : ℝ) : quasiChebyshevDen l γ 1 = 1 := by
  simp [quasiChebyshevDen]

/-- Step relation $D_{n+1}(\gamma) = D_n(\gamma) (1 + i t_n)$. -/
theorem quasiChebyshevDen_succ (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevDen l γ (n + 1) =
      quasiChebyshevDen l γ n * (1 + Complex.I * (scaledTan l γ n : ℂ)) := by
  simp [quasiChebyshevDen, Finset.prod_range_succ]

/-- The recursive numerator polynomial $N_n^\gamma(X) \in \mathbb{C}[X]$ defined by
$N_0^\gamma(X) = 1$, $N_1^\gamma(X) = X$, and
$N_{n+1}^\gamma(X) = 2 X N_n^\gamma(X) - (1 - i t_n)(1 + i t_{n-1}) N_{n-1}^\gamma(X)$
(`arXiv:2403.02057` Eq. `eq:N_recur`). -/
noncomputable def quasiChebyshevNum (l : ℕ) (γ : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | n + 2 =>
    C 2 * X * quasiChebyshevNum l γ (n + 1) -
      C ((1 - Complex.I * (scaledTan l γ (n + 1) : ℂ)) *
        (1 + Complex.I * (scaledTan l γ n : ℂ))) *
        quasiChebyshevNum l γ n

/-- Base value $N_0^\gamma(X) = 1$. -/
@[simp]
theorem quasiChebyshevNum_zero (l : ℕ) (γ : ℝ) : quasiChebyshevNum l γ 0 = 1 := by
  rfl

/-- Base value $N_1^\gamma(X) = X$. -/
@[simp]
theorem quasiChebyshevNum_one (l : ℕ) (γ : ℝ) : quasiChebyshevNum l γ 1 = X := by
  rfl

/-- Recurrence step for `quasiChebyshevNum`. -/
@[simp]
theorem quasiChebyshevNum_succ_succ (l : ℕ) (γ : ℝ) (n : ℕ) :
    quasiChebyshevNum l γ (n + 2) =
      C 2 * X * quasiChebyshevNum l γ (n + 1) -
        C ((1 - Complex.I * (scaledTan l γ (n + 1) : ℂ)) *
          (1 + Complex.I * (scaledTan l γ n : ℂ))) *
          quasiChebyshevNum l γ n := by
  rfl

/-! ### Tilings of the Cyclic $L$-Star and the $n$-Line -/

/-- A square-and-domino tiling on the cyclic $L$-star with positions `ZMod L`.
Each domino covering consecutive positions $\langle d, d - 1 \rangle$ is recorded by its upper
endpoint $d \in \text{dominos}$. The condition `∀ d ∈ dominos, d - 1 ∉ dominos` ensures that
domino pairs are pairwise disjoint and each domino covers two distinct positions. -/
@[ext]
structure StarTiling (L : ℕ) where
  /-- The set of upper endpoints $d$ of dominos $\langle d, d - 1 \rangle$ in the tiling. -/
  dominos : Finset (ZMod L)
  /-- No two consecutive positions are both upper endpoints of dominos. -/
  disjoint_pred : ∀ d ∈ dominos, d - 1 ∉ dominos

instance instDecidableEqStarTiling (L : ℕ) : DecidableEq (StarTiling L) :=
  fun T₁ T₂ ↦
    if h : T₁.dominos = T₂.dominos then
      isTrue (StarTiling.ext h)
    else
      isFalse (fun heq ↦ h (congrArg StarTiling.dominos heq))

/-- Embedding of `StarTiling L` into the finite subtype of valid domino subsets. -/
def StarTiling.equivSubtype (L : ℕ) :
    StarTiling L ≃ { D : Finset (ZMod L) // ∀ d ∈ D, d - 1 ∉ D } where
  toFun T := ⟨T.dominos, T.disjoint_pred⟩
  invFun D := ⟨D.1, D.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeStarTiling (L : ℕ) [NeZero L] : Fintype (StarTiling L) :=
  Fintype.ofEquiv _ (StarTiling.equivSubtype L).symm

/-- The set of positions on the $L$-star covered by squares (single-position tiles), i.e.,
positions belonging to neither endpoint of any domino. -/
def StarTiling.squares {L : ℕ} [NeZero L] (T : StarTiling L) : Finset (ZMod L) :=
  Finset.univ.filter fun p ↦ p ∉ T.dominos ∧ p + 1 ∉ T.dominos

/-- Membership characterization for `StarTiling.squares`. -/
theorem StarTiling.mem_squares_iff {L : ℕ} [NeZero L] (T : StarTiling L) (p : ZMod L) :
    p ∈ T.squares ↔ p ∉ T.dominos ∧ p + 1 ∉ T.dominos := by
  simp [StarTiling.squares]

/-- Cyclic shift (rotation) of a tiling on the $L$-star by $j \in \mathbb{Z}/L\mathbb{Z}$,
corresponding to $T(j)$ in Lemma 7 of `arXiv:2403.02057`. -/
def StarTiling.rotate {L : ℕ} (j : ZMod L) (T : StarTiling L) : StarTiling L where
  dominos := T.dominos.image (· + j)
  disjoint_pred := by
    intro d hd hpred
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpred with ⟨b, hb, hba⟩
    have hEq : b = a - 1 := by
      have : b + j = (a - 1) + j := by
        calc b + j = a + j - 1 := hba
          _ = (a - 1) + j := by ring
      exact add_right_cancel this
    exact T.disjoint_pred a ha (hEq ▸ hb)

/-- Domino set of a rotated star tiling. -/
theorem StarTiling.rotate_dominos {L : ℕ} (j : ZMod L) (T : StarTiling L) :
    (T.rotate j).dominos = T.dominos.image (· + j) := by
  rfl

/-- Rotation by `0` is the identity. -/
@[simp]
theorem StarTiling.rotate_zero {L : ℕ} (T : StarTiling L) :
    T.rotate 0 = T := by
  ext d
  simp [StarTiling.rotate_dominos]

/-- Composition law for rotations of a star tiling. -/
theorem StarTiling.rotate_rotate {L : ℕ} (i j : ZMod L) (T : StarTiling L) :
    (T.rotate i).rotate j = T.rotate (i + j) := by
  ext d
  simp only [StarTiling.rotate_dominos, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + i, ⟨a, ha, rfl⟩, by ring⟩

/-- Rotation preserves the number of dominos. -/
@[simp]
theorem StarTiling.card_rotate_dominos {L : ℕ} (j : ZMod L) (T : StarTiling L) :
    (T.rotate j).dominos.card = T.dominos.card := by
  rw [StarTiling.rotate_dominos, Finset.card_image_of_injective _ (add_left_injective j)]

/-- Reflection $g(T)$ of a tiling on the $L$-star across the axis through $\langle 0 \rangle$
(Lemma 4 of `arXiv:2403.02057`): a domino $\langle d, d-1 \rangle$ maps to
$\langle 1 - d, -d \rangle$, whose upper endpoint is $1 - d$. -/
def StarTiling.reflect {L : ℕ} (T : StarTiling L) : StarTiling L where
  dominos := T.dominos.image (fun d ↦ 1 - d)
  disjoint_pred := by
    intro d hd hpred
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpred with ⟨b, hb, hba⟩
    have hEq : a = b - 1 := by
      have h1 : -a = 1 - b := by
        calc -a = 1 - a - 1 := by ring
          _ = 1 - b := hba.symm
      calc a = -(-a) := (neg_neg a).symm
        _ = -(1 - b) := by rw [h1]
        _ = b - 1 := by ring
    exact T.disjoint_pred b hb (hEq ▸ ha)

/-- Domino set of a reflected star tiling. -/
theorem StarTiling.reflect_dominos {L : ℕ} (T : StarTiling L) :
    T.reflect.dominos = T.dominos.image (fun d ↦ 1 - d) := by
  rfl

/-- Reflection is an involution: $g(g(T)) = T$. -/
@[simp]
theorem StarTiling.reflect_reflect {L : ℕ} (T : StarTiling L) :
    T.reflect.reflect = T := by
  ext d
  simp only [StarTiling.reflect_dominos, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have : 1 - (1 - a) = a := by ring
    rwa [this]
  · intro hd
    exact ⟨1 - d, ⟨d, hd, rfl⟩, by ring⟩

/-- A tiling on the $L$-star is *modified* (Lemma 5 of `arXiv:2403.02057`) if no domino covers
positions $\langle 0, L - 1 \rangle$, i.e. $0 \notin T.\text{dominos}$. -/
def StarTiling.IsModified {L : ℕ} (T : StarTiling L) : Prop :=
  (0 : ZMod L) ∉ T.dominos

/-- Characterization of modified star tilings. -/
theorem StarTiling.isModified_iff {L : ℕ} (T : StarTiling L) :
    T.IsModified ↔ (0 : ZMod L) ∉ T.dominos := by
  rfl

instance instDecidablePredIsModified (L : ℕ) :
    DecidablePred (StarTiling.IsModified (L := L)) :=
  fun T ↦ decidable_of_iff ((0 : ZMod L) ∉ T.dominos) T.isModified_iff.symm

/-- The domino weight $-(1 - i t_d)(1 + i t_{d-1})$ on positions $\langle d, d-1 \rangle$ of
the $(2l+1)$-star. -/
noncomputable def starDominoWeight (l : ℕ) (γ : ℝ) (d : ZMod (2 * l + 1)) : ℂ :=
  -((1 - Complex.I * (scaledTanZMod l γ d : ℂ)) *
    (1 + Complex.I * (scaledTanZMod l γ (d - 1) : ℂ)))

/-- Formula for `starDominoWeight`. -/
theorem starDominoWeight_eq (l : ℕ) (γ : ℝ) (d : ZMod (2 * l + 1)) :
    starDominoWeight l γ d =
      -((1 - Complex.I * (scaledTanZMod l γ d : ℂ)) *
        (1 + Complex.I * (scaledTanZMod l γ (d - 1) : ℂ))) := by
  rfl

/-- The weight of a tiling $T$ on the $(2l+1)$-star (Lemma 4 of `arXiv:2403.02057`), where each
square has weight $2x$ and each domino on $\langle d, d-1 \rangle$ has weight
$-(1 - i t_d)(1 + i t_{d-1})$. -/
noncomputable def starTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ) (T : StarTiling (2 * l + 1)) : ℂ :=
  (2 * x) ^ T.squares.card * ∏ d ∈ T.dominos, starDominoWeight l γ d

/-- Formula for `starTilingWeight`. -/
theorem starTilingWeight_eq (l : ℕ) (γ : ℝ) (x : ℂ) (T : StarTiling (2 * l + 1)) :
    starTilingWeight l γ x T =
      (2 * x) ^ T.squares.card * ∏ d ∈ T.dominos, starDominoWeight l γ d := by
  rfl

/-- The modified weight of a tiling $T$ on the $(2l+1)$-star (Lemma 5 of `arXiv:2403.02057`),
where a square at $\langle 0 \rangle$ has weight $x$ instead of $2x$. -/
noncomputable def modifiedStarTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ)
    (T : StarTiling (2 * l + 1)) : ℂ :=
  (∏ p ∈ T.squares, if p = 0 then x else 2 * x) * ∏ d ∈ T.dominos, starDominoWeight l γ d

/-- Formula for `modifiedStarTilingWeight`. -/
theorem modifiedStarTilingWeight_eq (l : ℕ) (γ : ℝ) (x : ℂ) (T : StarTiling (2 * l + 1)) :
    modifiedStarTilingWeight l γ x T =
      (∏ p ∈ T.squares, if p = 0 then x else 2 * x) *
        ∏ d ∈ T.dominos, starDominoWeight l γ d := by
  rfl

/-- The Chebyshev tiling weight on the $L$-star (Lemma 6 of `arXiv:2403.02057`), where each square
has weight $2x$ and each domino has weight $-\gamma^2$. -/
noncomputable def chebyshevStarTilingWeight {L : ℕ} [NeZero L] (γ x : ℂ)
    (T : StarTiling L) : ℂ :=
  (2 * x) ^ T.squares.card * (-γ ^ 2) ^ T.dominos.card

/-- Formula for `chebyshevStarTilingWeight`. -/
theorem chebyshevStarTilingWeight_eq {L : ℕ} [NeZero L] (γ x : ℂ) (T : StarTiling L) :
    chebyshevStarTilingWeight γ x T =
      (2 * x) ^ T.squares.card * (-γ ^ 2) ^ T.dominos.card := by
  rfl

/-- Type A weight of a tiling on the $L$-star (Lemma 7 of `arXiv:2403.02057`): square weight $1$,
domino weight $(1 - i t(d) w)(1 + i t(d - 1) w)$. -/
noncomputable def typeAWeight (L : ℕ) (w : ℂ) (T : StarTiling L) : ℂ :=
  ∏ d ∈ T.dominos,
    (1 - Complex.I * (tanTerm L d : ℂ) * w) * (1 + Complex.I * (tanTerm L (d - 1) : ℂ) * w)

/-- Formula for `typeAWeight`. -/
theorem typeAWeight_eq (L : ℕ) (w : ℂ) (T : StarTiling L) :
    typeAWeight L w T =
      ∏ d ∈ T.dominos,
        (1 - Complex.I * (tanTerm L d : ℂ) * w) *
          (1 + Complex.I * (tanTerm L (d - 1) : ℂ) * w) := by
  rfl

/-- Type B weight of a tiling on the $L$-star (Lemma 7 of `arXiv:2403.02057`): square weight $1$,
domino weight $(1 - w)(1 + w)$. -/
noncomputable def typeBWeight (L : ℕ) (w : ℂ) (T : StarTiling L) : ℂ :=
  ∏ _d ∈ T.dominos, (1 - w) * (1 + w)

/-- Formula for `typeBWeight`. -/
theorem typeBWeight_eq (L : ℕ) (w : ℂ) (T : StarTiling L) :
    typeBWeight L w T = ∏ _d ∈ T.dominos, (1 - w) * (1 + w) := by
  rfl

/-- A square-and-domino tiling on the $n$-line with positions $\{0, \dots, n - 1\}$
(Claim in Section 4.2.1 of `arXiv:2403.02057`). Each domino $\langle d, d - 1 \rangle$ is recorded
by its upper endpoint $d \in \{1, \dots, n - 1\}$. -/
@[ext]
structure LineTiling (n : ℕ) where
  /-- The set of upper endpoints $d$ of dominos $\langle d, d - 1 \rangle$. -/
  dominos : Finset ℕ
  /-- Every domino upper endpoint satisfies $1 \le d < n$. -/
  mem_Ico : ∀ d ∈ dominos, 1 ≤ d ∧ d < n
  /-- No two consecutive positions are both domino upper endpoints. -/
  disjoint_pred : ∀ d ∈ dominos, d - 1 ∉ dominos

instance instDecidableEqLineTiling (n : ℕ) : DecidableEq (LineTiling n) :=
  fun T₁ T₂ ↦
    if h : T₁.dominos = T₂.dominos then
      isTrue (LineTiling.ext h)
    else
      isFalse (fun heq ↦ h (congrArg LineTiling.dominos heq))

/-- Equivalence between `LineTiling n` and the finite subtype of valid subsets of `range n`. -/
def LineTiling.equivSubtype (n : ℕ) :
    LineTiling n ≃
      { D : { S : Finset ℕ // S ∈ (Finset.range n).powerset } //
        (∀ d ∈ D.1, 1 ≤ d ∧ d < n) ∧ (∀ d ∈ D.1, d - 1 ∉ D.1) } where
  toFun T :=
    ⟨⟨T.dominos, Finset.mem_powerset.mpr fun d hd ↦
      Finset.mem_range.mpr (T.mem_Ico d hd).2⟩, T.mem_Ico, T.disjoint_pred⟩
  invFun D := ⟨D.1.1, D.2.1, D.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeLineTiling (n : ℕ) : Fintype (LineTiling n) :=
  Fintype.ofEquiv _ (LineTiling.equivSubtype n).symm

/-- The set of square positions in a tiling on the $n$-line. -/
def LineTiling.squares {n : ℕ} (T : LineTiling n) : Finset ℕ :=
  (Finset.range n).filter fun p ↦ p ∉ T.dominos ∧ p + 1 ∉ T.dominos

/-- Membership characterization for `LineTiling.squares`. -/
theorem LineTiling.mem_squares_iff {n : ℕ} (T : LineTiling n) (p : ℕ) :
    p ∈ T.squares ↔ p < n ∧ p ∉ T.dominos ∧ p + 1 ∉ T.dominos := by
  simp [LineTiling.squares]

/-- The domino weight $-(1 - i t_d)(1 + i t_{d-1})$ on positions $\langle d, d-1 \rangle$ of the
$n$-line. -/
noncomputable def lineDominoWeight (l : ℕ) (γ : ℝ) (d : ℕ) : ℂ :=
  -((1 - Complex.I * (scaledTan l γ d : ℂ)) *
    (1 + Complex.I * (scaledTan l γ (d - 1) : ℂ)))

/-- Formula for `lineDominoWeight`. -/
theorem lineDominoWeight_eq (l : ℕ) (γ : ℝ) (d : ℕ) :
    lineDominoWeight l γ d =
      -((1 - Complex.I * (scaledTan l γ d : ℂ)) *
        (1 + Complex.I * (scaledTan l γ (d - 1) : ℂ))) := by
  rfl

/-- The weight of a tiling $T$ on the $n$-line (Claim in Section 4.2.1 of `arXiv:2403.02057`):
a square has weight $x$ at position $\langle 0 \rangle$ and $2x$ at positions $\langle p \rangle$
for $p \ge 1$, and a domino at $\langle d, d - 1 \rangle$ has weight
$-(1 - i t_d)(1 + i t_{d-1})$. -/
noncomputable def lineTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ) {n : ℕ} (T : LineTiling n) : ℂ :=
  (∏ p ∈ T.squares, if p = 0 then x else 2 * x) * ∏ d ∈ T.dominos, lineDominoWeight l γ d

/-- Formula for `lineTilingWeight`. -/
theorem lineTilingWeight_eq (l : ℕ) (γ : ℝ) (x : ℂ) {n : ℕ} (T : LineTiling n) :
    lineTilingWeight l γ x T =
      (∏ p ∈ T.squares, if p = 0 then x else 2 * x) *
        ∏ d ∈ T.dominos, lineDominoWeight l γ d := by
  rfl

/-! ### Generalized Grover Iteration and Fixed-Point Quantum Search -/

section QuantumOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The initial-state phase shift operator
$S_0(\beta) = I - (1 - e^{i\beta}) |\psi_0\rangle\langle\psi_0|$
from `arXiv:2403.02057` Section 2, Eq. `eq:generalized_iter`. -/
noncomputable def phaseShiftState (ψ₀ : H) (β : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    (1 - Complex.exp (Complex.I * (β : ℂ))) • InnerProductSpace.rankOne ℂ ψ₀ ψ₀

/-- Application formula for `phaseShiftState`. -/
theorem phaseShiftState_apply (ψ₀ : H) (β : ℝ) (v : H) :
    phaseShiftState ψ₀ β v =
      v - (1 - Complex.exp (Complex.I * (β : ℂ))) • (⟪ψ₀, v⟫_ℂ • ψ₀) := by
  simp [phaseShiftState, InnerProductSpace.rankOne_apply]

/-- The marked-subspace phase oracle
$S_M(\alpha) = I - (1 - e^{i\alpha}) \Pi_M$
from `arXiv:2403.02057` Section 2, Eq. `eq:generalized_iter`. -/
noncomputable def phaseShiftMarked (M : Submodule ℂ H) [M.HasOrthogonalProjection] (α : ℝ) :
    H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - (1 - Complex.exp (Complex.I * (α : ℂ))) • M.starProjection

/-- Application formula for `phaseShiftMarked`. -/
theorem phaseShiftMarked_apply (M : Submodule ℂ H) [M.HasOrthogonalProjection] (α : ℝ) (v : H) :
    phaseShiftMarked M α v =
      v - (1 - Complex.exp (Complex.I * (α : ℂ))) • M.starProjection v := by
  simp [phaseShiftMarked]

/-- The generalized Grover iteration $G(\alpha, \beta) = S_0(\beta) S_M(\alpha)$ from
`arXiv:2403.02057` Eq. `eq:generalized_iter`. -/
noncomputable def generalizedGrover (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (ψ₀ : H) (α β : ℝ) : H →L[ℂ] H :=
  (phaseShiftState ψ₀ β).comp (phaseShiftMarked M α)

/-- Application formula for `generalizedGrover`. -/
theorem generalizedGrover_apply (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (ψ₀ : H) (α β : ℝ) (v : H) :
    generalizedGrover M ψ₀ α β v = phaseShiftState ψ₀ β (phaseShiftMarked M α v) := by
  rfl

/-- The iterated generalized Grover procedure
$|\psi_l\rangle = G(\alpha_l, \beta_l) \cdots G(\alpha_1, \beta_1) |\psi_0\rangle$
from `arXiv:2403.02057` Eq. `eq:procedure` and Lemma 2.
Here `k : Fin l` represents the 1-based iteration index $k + 1 \in \{1, \dots, l\}$. -/
noncomputable def groverProcedure (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (ψ₀ : H) {l : ℕ} (α β : Fin l → ℝ) : H :=
  (List.finRange l).foldl (fun ψ k ↦ generalizedGrover M ψ₀ (α k) (β k) ψ) ψ₀

/-- Formula for `groverProcedure` as a left fold over `List.finRange l`. -/
theorem groverProcedure_eq_foldl (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (ψ₀ : H) {l : ℕ} (α β : Fin l → ℝ) :
    groverProcedure M ψ₀ α β =
      (List.finRange l).foldl (fun ψ k ↦ generalizedGrover M ψ₀ (α k) (β k) ψ) ψ₀ := by
  rfl

end QuantumOperators

/-- The angle schedule $\alpha_k = 2\,\mathrm{arccot}(w \tan(\frac{2k-1}{2l+1}\pi))$ for
$k = 1, \dots, l$ (0-indexed as `k : Fin l`), from Theorem 1 of `arXiv:2403.02057`. -/
noncomputable def fixedPointAlpha (l : ℕ) (w : ℝ) (k : Fin l) : ℝ :=
  2 * arccot (w * Real.tan (((2 * k.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * l + 1)))

/-- Formula for `fixedPointAlpha`. -/
theorem fixedPointAlpha_eq (l : ℕ) (w : ℝ) (k : Fin l) :
    fixedPointAlpha l w k =
      2 * arccot (w * Real.tan (((2 * k.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * l + 1))) := by
  rfl

/-- The angle schedule $\beta_k = -2\,\mathrm{arccot}(w \tan(\frac{2k}{2l+1}\pi))$ for
$k = 1, \dots, l$ (0-indexed as `k : Fin l`), from Theorem 1 of `arXiv:2403.02057`. -/
noncomputable def fixedPointBeta (l : ℕ) (w : ℝ) (k : Fin l) : ℝ :=
  -2 * arccot (w * Real.tan (((2 * k.1 + 2 : ℕ) : ℝ) * Real.pi / (2 * l + 1)))

/-- Formula for `fixedPointBeta`. -/
theorem fixedPointBeta_eq (l : ℕ) (w : ℝ) (k : Fin l) :
    fixedPointBeta l w k =
      -2 * arccot (w * Real.tan (((2 * k.1 + 2 : ℕ) : ℝ) * Real.pi / (2 * l + 1))) := by
  rfl

/-- The angle sequence $\{\phi_n\}_{n=1}^{2l}$ associated to $(\alpha_k, \beta_k)_{k=1}^l$
in Lemma 2 of `arXiv:2403.02057`: $\phi_{2k-1} = \pi - \alpha_k$ and $\phi_{2k} = \beta_k + \pi$
(0-indexed: $\phi_{2k+1} = \pi - \alpha_k$, $\phi_{2k+2} = \beta_k + \pi$). -/
noncomputable def phaseAngle {l : ℕ} (α β : Fin l → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 =>
    if h : m / 2 < l then
      if m % 2 = 0 then Real.pi - α ⟨m / 2, h⟩
      else β ⟨m / 2, h⟩ + Real.pi
    else 0

/-- Evaluation of `phaseAngle` at an odd index $2k + 1$ ($k < l$). -/
@[simp]
theorem phaseAngle_odd {l : ℕ} (α β : Fin l → ℝ) (k : Fin l) :
    phaseAngle α β (2 * k.1 + 1) = Real.pi - α k := by
  unfold phaseAngle
  have hdiv : (2 * k.1) / 2 = k.1 := by omega
  have hmod : (2 * k.1) % 2 = 0 := by omega
  simp [hdiv, hmod]

/-- Evaluation of `phaseAngle` at an even index $2k + 2$ ($k < l$). -/
@[simp]
theorem phaseAngle_even {l : ℕ} (α β : Fin l → ℝ) (k : Fin l) :
    phaseAngle α β (2 * k.1 + 2) = β k + Real.pi := by
  unfold phaseAngle
  have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp [hdiv]

/-- The marked basis subspace $\mathrm{span}_{\mathbb{C}}\{|m\rangle : m \in S\} \subseteq
\mathbb{C}^\iota$ for a finite basis set `S : Finset ι`. -/
noncomputable def markedSubspace {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ ((fun m ↦ EuclideanSpace.single m (1 : ℂ)) '' (S : Set ι))

/-- The orthogonal projection onto `markedSubspace S` equals the concrete sum
$\sum_{m \in S} |m\rangle\langle m|$ from `arXiv:2403.02057` Section 2. -/
theorem starProjection_markedSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : EuclideanSpace ℂ ι) :
    (markedSubspace S).starProjection v =
      ∑ m ∈ S, ⟪EuclideanSpace.single m (1 : ℂ), v⟫_ℂ • EuclideanSpace.single m (1 : ℂ) := by
  set w : EuclideanSpace ℂ ι :=
    ∑ m ∈ S, ⟪EuclideanSpace.single m (1 : ℂ), v⟫_ℂ • EuclideanSpace.single m (1 : ℂ)
  have hw_mem : w ∈ markedSubspace S := by
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨m, hm, rfl⟩
  have hdiff_orth : v - w ∈ (markedSubspace S)ᗮ := by
    rw [markedSubspace, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, hm, rfl⟩
      rw [inner_sub_right]
      have hinner_w : ⟪EuclideanSpace.single m (1 : ℂ), w⟫_ℂ =
          ⟪EuclideanSpace.single m (1 : ℂ), v⟫_ℂ := by
        simp only [w, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_single m]
        · simp [EuclideanSpace.inner_single_left]
        · intro k _ hkm
          simp [EuclideanSpace.inner_single_left, hkm]
        · intro hm'; exact absurd hm hm'
      rw [hinner_w, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hdecomp : v = w + (v - w) := by abel
  conv_lhs => rw [hdecomp]
  have hzero : (markedSubspace S).starProjection (v - w) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := markedSubspace S)).mpr hdiff_orth
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hw_mem, hzero, add_zero]

end Papers.arxiv_2403_02057
