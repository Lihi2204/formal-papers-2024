module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Matija Kazalicki, Vinko
   Petričević, "Rational Diophantine sextuples with strong pair", arXiv:2403.17959v1,
   https://arxiv.org/abs/2403.17959v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17959.Defs
public import Papers.arxiv_2403_17959.InducedCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isomorphisms Between Induced Elliptic Curves $E_{a,b,c}$

This module characterizes when two rational Diophantine triples `{a, b, c}` and `{a', b', c'}`
with `orderThreePoly = 0` have isomorphic induced elliptic curves $E_{a,b,c} \cong E_{a',b',c'}$.

## Main declarations
- `eq_pointS_or_eq_neg_pointS_of_three_smul`: elementary uniqueness of the rational $3$-torsion
  subgroup `{O, S, -S}` on $E_{a,b,c}$ when $S(a, b, c) = 0$.
- `phiVariableChange`, `phiTriple`, `phiAddEquiv`, `phiIsogeny`: the admissible change of
  variables $\phi_W$, the induced triple `(a', b', c')`, the point-group isomorphism, and the
  degree-one isogeny $E_{a,b,c} \to E_{a',b',c'}$.
- `inducedCurve_eq_iff_triple_eq_or_neg`: two distinct nonzero triples determine the same curve
  $E_{a,b,c}$ if and only if they agree as sets up to simultaneous sign flip.
- `prop_phi_forward`, `prop_phi_forward_of_six_smul_ne_zero`, `prop_phi_converse`: the forward
  and sharp converse directions characterizing isomorphic induced curves.
- `counterexample_prop_phi_six_smul`: counterexample `{-7/4, -12/7, 15/28}` showing that
  $6W \neq \mathcal{O}$ cannot be kept in the converse when $P$ has order $6$.
- `remark2_hyperelliptic_equation`, `remark2_pointP_induces_id`: the genus-$2$ curve equation
  for $1 - x(W) = k^2$ and the identity map induced by $P = [0, abc]$.

## Axioms
Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence
- Section 5 (`main.tex:314-335`), Proposition `prop: phi` (`main.tex:327-329`), and Remark 2
  (`main.tex:330-332`) of `arXiv:2403.17959v1`.

## Formalization Notes
- Proposition `prop: phi` (`main.tex:327-329`) states $6W \neq \mathcal{O}$, whereas the proof
  uses $W \neq \pm S$ and $2W \neq \mathcal{O}$. For `{-7/4, -12/7, 15/28}`, the point $P$ has
  order $6$ and every isomorphism to itself arises from $W = \pm P$ with $6W = \mathcal{O}$
  (proved in `counterexample_prop_phi_six_smul`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

/-! ### Elementary uniqueness of rational $3$-torsion on $E_{a,b,c}$ -/

/-- When `orderThreePoly a b c = 0`, the only nonzero rational $3$-torsion points on
`inducedCurve a b c` are `pointS` and `-pointS`. -/
theorem eq_pointS_or_eq_neg_pointS_of_three_smul {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    {Q : (inducedCurve a b c).toAffine.Point} (hQ0 : Q ≠ 0) (h3Q : 3 • Q = 0) :
    Q = pointS ha hb hc hab hac hbc hr hs ht ∨ Q = -pointS ha hb hc hab hac hbc hr hs ht := by
  have hprod_ne := mul_add_one_ne_zero_of_orderThreePoly ha hb hc hab hac hbc hS
  have hrst_sq : (r * s * t) ^ 2 = (a * b + 1) * (a * c + 1) * (b * c + 1) := by
    rw [hr, hs, ht]; ring
  have hrst : r * s * t ≠ 0 := fun h0 ↦
    mul_ne_zero (mul_ne_zero hprod_ne.1 hprod_ne.2.1) hprod_ne.2.2
      (by rw [← hrst_sq, h0]; ring)
  have h2rst : 2 * (r * s * t) ≠ 0 := mul_ne_zero (by norm_num) hrst
  set sl : ℚ := (3 + 2 * (a * b + a * c + b * c) + a * b * c * (a + b + c)) / (2 * (r * s * t))
  have hsl : 2 * (r * s * t) * sl =
      3 + 2 * (a * b + a * c + b * c) + a * b * c * (a + b + c) := mul_div_cancel₀ _ h2rst
  let C : VariableChange ℚ := ⟨1, 1, sl, r * s * t⟩
  let E' := C • inducedCurve a b c
  have hE'_a₂ : E'.a₂ = 0 := by
    simp only [E', C, variableChange_a₂, Units.val_one, inv_one, inducedCurve_a₁, inducedCurve_a₂]
    have h4 : 4 * (r * s * t) ^ 2 * (a * b + a * c + b * c + 3 - sl ^ 2) =
        orderThreePoly a b c := by
      calc 4 * (r * s * t) ^ 2 * (a * b + a * c + b * c + 3 - sl ^ 2)
          = 4 * (r * s * t) ^ 2 * (a * b + a * c + b * c + 3) - (2 * (r * s * t) * sl) ^ 2 := by
            ring
        _ = 4 * ((a * b + 1) * (a * c + 1) * (b * c + 1)) * (a * b + a * c + b * c + 3) -
              (3 + 2 * (a * b + a * c + b * c) + a * b * c * (a + b + c)) ^ 2 := by
            rw [hrst_sq, hsl]
        _ = orderThreePoly a b c := by rw [orderThreePoly_def]; ring
    have h0 := (mul_eq_zero.mp (h4.trans hS)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hrst))
    linarith
  have hE'_a₄ : E'.a₄ = 0 := by
    simp only [E', C, variableChange_a₄, Units.val_one, inv_one, inducedCurve_a₁,
      inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄]
    linear_combination -hsl
  have hE'_a₆ : E'.a₆ = 0 := by
    simp only [E', C, variableChange_a₆, Units.val_one, inv_one, inducedCurve_a₁,
      inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆]
    linarith [hrst_sq]
  let e := Point.addEquivVariableChange (inducedCurve a b c) C
  set Q' : E'.toAffine.Point := e.symm Q
  have hQ'0 : Q' ≠ 0 := fun h ↦
    hQ0 (by rw [← e.apply_symm_apply Q, show e.symm Q = 0 from h, map_zero])
  have h3Q' : 3 • Q' = 0 := by rw [← map_nsmul, h3Q, map_zero]
  obtain ⟨x', y', hns', hQ'_eq⟩ := Point.exists_eq_some_of_ne_zero hQ'0
  by_cases hx' : x' = 0
  · have hQx : Q.xCoord = 1 := by
      have hQeq : Q = e Q' := (e.apply_symm_apply Q).symm
      rw [hQeq, hQ'_eq]
      simp only [e, Point.coe_addEquivVariableChange, Point.equivVariableChange_some,
        Point.xCoord_some, C, hx', Units.val_one]
      ring
    exact Point.eq_or_eq_neg_of_xCoord_eq hQ0
      (pointS_ne_zero ha hb hc hab hac hbc hr hs ht) (by rw [hQx, xCoord_pointS])
  · exfalso
    have h2Q' : 2 • Q' = -Q' := by
      rw [succ_nsmul, add_eq_zero_iff_eq_neg] at h3Q'; exact h3Q'
    have h2Q'0 : 2 • Q' ≠ 0 := by rw [h2Q']; exact neg_ne_zero.mpr hQ'0
    have hyne : y' ≠ E'.toAffine.negY x' y' := fun hy ↦ h2Q'0 (by
      rw [two_nsmul, hQ'_eq]; exact Point.add_self_of_Y_eq hy)
    have h2Q'_some : 2 • Q' = .some _ _
        (WeierstrassCurve.Affine.nonsingular_add hns' hns' (fun hxy ↦ hyne hxy.2)) := by
      rw [two_nsmul, hQ'_eq, Point.add_self_of_Y_ne hyne]
    have h2Q'x : (2 • Q').xCoord = x' := by
      rw [h2Q', Point.xCoord_neg, hQ'_eq, Point.xCoord_some]
    have haddx : x' =
        (x' ^ 4 - E'.toAffine.b₄ * x' ^ 2 - 2 * E'.toAffine.b₆ * x' - E'.toAffine.b₈) /
        (4 * x' ^ 3 + E'.toAffine.b₂ * x' ^ 2 + 2 * E'.toAffine.b₄ * x' + E'.toAffine.b₆) := by
      calc x' = (2 • Q').xCoord := h2Q'x.symm
        _ = E'.toAffine.addX x' x' (E'.toAffine.slope x' x' y' y') := by
            rw [h2Q'_some, Point.xCoord_some]
        _ = _ := WeierstrassCurve.Affine.addX_self_of_Y_ne hns'.1 hyne
    have heq' : y' ^ 2 + E'.a₁ * x' * y' + E'.a₃ * y' = x' ^ 3 := by
      have h := hns'.1
      rw [WeierstrassCurve.Affine.equation_iff] at h
      change y' ^ 2 + E'.a₁ * x' * y' + E'.a₃ * y' =
        x' ^ 3 + E'.a₂ * x' ^ 2 + E'.a₄ * x' + E'.a₆ at h
      rw [hE'_a₂, hE'_a₄, hE'_a₆] at h; linarith
    have hlin_ne : 2 * y' + E'.a₁ * x' + E'.a₃ ≠ 0 := fun h ↦ hyne (by
      change y' = -y' - E'.a₁ * x' - E'.a₃; linarith)
    have hden_eq : 4 * x' ^ 3 + E'.toAffine.b₂ * x' ^ 2 + 2 * E'.toAffine.b₄ * x' +
        E'.toAffine.b₆ = (2 * y' + E'.a₁ * x' + E'.a₃) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      change 4 * x' ^ 3 + (E'.a₁ ^ 2 + 4 * E'.a₂) * x' ^ 2 +
        2 * (2 * E'.a₄ + E'.a₁ * E'.a₃) * x' + (E'.a₃ ^ 2 + 4 * E'.a₆) = _
      rw [hE'_a₂, hE'_a₄, hE'_a₆]; linear_combination -4 * heq'
    have hden_ne : 4 * x' ^ 3 + E'.toAffine.b₂ * x' ^ 2 + 2 * E'.toAffine.b₄ * x' +
        E'.toAffine.b₆ ≠ 0 := by rw [hden_eq]; exact pow_ne_zero 2 hlin_ne
    have hmul := (eq_div_iff hden_ne).mp haddx
    have hfac : x' * (3 * x' ^ 3 + E'.a₁ ^ 2 * x' ^ 2 + 3 * E'.a₁ * E'.a₃ * x' +
        3 * E'.a₃ ^ 2) = 0 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈] at hmul
      change x' * (4 * x' ^ 3 + (E'.a₁ ^ 2 + 4 * E'.a₂) * x' ^ 2 +
          2 * (2 * E'.a₄ + E'.a₁ * E'.a₃) * x' + (E'.a₃ ^ 2 + 4 * E'.a₆)) =
        x' ^ 4 - (2 * E'.a₄ + E'.a₁ * E'.a₃) * x' ^ 2 - 2 * (E'.a₃ ^ 2 + 4 * E'.a₆) * x' -
          (E'.a₁ ^ 2 * E'.a₆ + 4 * E'.a₂ * E'.a₆ - E'.a₁ * E'.a₃ * E'.a₄ +
            E'.a₂ * E'.a₃ ^ 2 - E'.a₄ ^ 2) at hmul
      rw [hE'_a₂, hE'_a₄, hE'_a₆] at hmul; linarith
    have hcubic := (mul_eq_zero.mp hfac).resolve_left hx'
    have hsum_sq : 3 * (2 * y' + E'.a₁ * x' + E'.a₃) ^ 2 + (E'.a₁ * x' + 3 * E'.a₃) ^ 2 = 0 := by
      linear_combination 12 * heq' + 4 * hcubic
    exact hlin_ne (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (2 * y' + E'.a₁ * x' + E'.a₃), sq_nonneg (E'.a₁ * x' + 3 * E'.a₃)]))

/-! ### The change of variables `phiVariableChange` and induced triple `phiTriple` -/

/-- The admissible change of variables `(X, Y) ↦ (k² X + 1 - k², k³ Y)` with inverse
`(x, y) ↦ (x / k² + 1 - 1 / k², y / k³)`. -/
def phiVariableChange (k : ℚ) (hk : k ≠ 0) : VariableChange ℚ :=
  ⟨Units.mk0 k hk, 1 - k ^ 2, 0, 0⟩

theorem phiVariableChange_def (k : ℚ) (hk : k ≠ 0) :
    phiVariableChange k hk = ⟨Units.mk0 k hk, 1 - k ^ 2, 0, 0⟩ := by rfl

@[simp] theorem phiVariableChange_u (k : ℚ) (hk : k ≠ 0) :
    ((phiVariableChange k hk).u : ℚ) = k := by simp [phiVariableChange_def]
theorem phiVariableChange_u_inv (k : ℚ) (hk : k ≠ 0) :
    (((phiVariableChange k hk).u⁻¹ : ℚˣ) : ℚ) = k⁻¹ := by simp [phiVariableChange_def]
@[simp] theorem phiVariableChange_r (k : ℚ) (hk : k ≠ 0) :
    (phiVariableChange k hk).r = 1 - k ^ 2 := by rfl
@[simp] theorem phiVariableChange_s (k : ℚ) (hk : k ≠ 0) :
    (phiVariableChange k hk).s = 0 := by rfl
@[simp] theorem phiVariableChange_t (k : ℚ) (hk : k ≠ 0) :
    (phiVariableChange k hk).t = 0 := by rfl

@[simp] theorem phiVariableChange_inv_u (k : ℚ) (hk : k ≠ 0) :
    (((phiVariableChange k hk)⁻¹).u : ℚ) = k⁻¹ := by
  simp [phiVariableChange_def, VariableChange.inv_def]
@[simp] theorem phiVariableChange_inv_r (k : ℚ) (hk : k ≠ 0) :
    ((phiVariableChange k hk)⁻¹).r = 1 - 1 / k ^ 2 := by
  simp only [phiVariableChange_def, VariableChange.inv_def, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  field_simp [hk]; ring
@[simp] theorem phiVariableChange_inv_s (k : ℚ) (hk : k ≠ 0) :
    ((phiVariableChange k hk)⁻¹).s = 0 := by simp [phiVariableChange_def, VariableChange.inv_def]
@[simp] theorem phiVariableChange_inv_t (k : ℚ) (hk : k ≠ 0) :
    ((phiVariableChange k hk)⁻¹).t = 0 := by simp [phiVariableChange_def, VariableChange.inv_def]

/-- The triple `(a', b', c')` induced by a point `W` on `inducedCurve a b c` and a rational
square root `k` of `1 - W.xCoord`. -/
def phiTriple (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) : ℚ × ℚ × ℚ :=
  (W.yCoord / (k * (b * c + W.xCoord)),
   W.yCoord / (k * (a * c + W.xCoord)),
   W.yCoord / (k * (a * b + W.xCoord)))

theorem phiTriple_def (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) :
    phiTriple a b c W k =
      (W.yCoord / (k * (b * c + W.xCoord)),
       W.yCoord / (k * (a * c + W.xCoord)),
       W.yCoord / (k * (a * b + W.xCoord))) := by rfl

@[simp] theorem phiTriple_fst (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) :
    (phiTriple a b c W k).1 = W.yCoord / (k * (b * c + W.xCoord)) := by rfl
@[simp] theorem phiTriple_snd_fst (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) :
    (phiTriple a b c W k).2.1 = W.yCoord / (k * (a * c + W.xCoord)) := by rfl
@[simp] theorem phiTriple_snd_snd (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) :
    (phiTriple a b c W k).2.2 = W.yCoord / (k * (a * b + W.xCoord)) := by rfl

/-- Negating `k` simultaneously negates all three coordinates of `phiTriple`. -/
theorem phiTriple_neg_k (a b c : ℚ) (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) :
    phiTriple a b c W (-k) =
      (-(phiTriple a b c W k).1, -(phiTriple a b c W k).2.1, -(phiTriple a b c W k).2.2) := by
  simp only [phiTriple_def, neg_mul, div_neg]

private lemma coords_ne_zero_of_two_smul_ne_zero {a b c : ℚ}
    {W : (inducedCurve a b c).toAffine.Point} (h2W : 2 • W ≠ 0) :
    W ≠ 0 ∧ W.yCoord ≠ 0 ∧
      a * b + W.xCoord ≠ 0 ∧ a * c + W.xCoord ≠ 0 ∧ b * c + W.xCoord ≠ 0 := by
  have hW0 : W ≠ 0 := fun h0 ↦ h2W (by rw [h0, nsmul_zero])
  have hy0 : W.yCoord ≠ 0 := by
    obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hW0
    rw [Point.yCoord_some]; intro hy; subst hy
    exact h2W (by rw [two_nsmul]; exact Point.add_self_of_Y_eq (by
      simp [WeierstrassCurve.Affine.negY]))
  have heq : W.yCoord ^ 2 = (W.xCoord + a * b) * (W.xCoord + a * c) * (W.xCoord + b * c) :=
    (inducedCurve_equation_iff a b c W.xCoord W.yCoord).mp (Point.nonsingular_coords hW0).1
  have hprod : (W.xCoord + a * b) * (W.xCoord + a * c) * (W.xCoord + b * c) ≠ 0 := by
    rw [← heq]; exact pow_ne_zero 2 hy0
  exact ⟨hW0, hy0,
    fun h ↦ hprod (by rw [show W.xCoord + a * b = 0 by linarith]; ring),
    fun h ↦ hprod (by rw [show W.xCoord + a * c = 0 by linarith]; ring),
    fun h ↦ hprod (by rw [show W.xCoord + b * c = 0 by linarith]; ring)⟩

/-- Pairwise products and triple product of `phiTriple a b c W k`. -/
theorem phiTriple_products {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) :
    let T := phiTriple a b c W k
    T.1 * T.2.1 = (a * b + W.xCoord) / k ^ 2 ∧
    T.1 * T.2.2 = (a * c + W.xCoord) / k ^ 2 ∧
    T.2.1 * T.2.2 = (b * c + W.xCoord) / k ^ 2 ∧
    T.1 * T.2.1 * T.2.2 = W.yCoord / k ^ 3 := by
  dsimp only
  obtain ⟨hW0, _, habW, hacW, hbcW⟩ := coords_ne_zero_of_two_smul_ne_zero h2W
  have heq : W.yCoord ^ 2 = (a * b + W.xCoord) * (a * c + W.xCoord) * (b * c + W.xCoord) := by
    have h :=
      (inducedCurve_equation_iff a b c W.xCoord W.yCoord).mp (Point.nonsingular_coords hW0).1
    linarith [h, show (W.xCoord + a * b) * (W.xCoord + a * c) * (W.xCoord + b * c) =
      (a * b + W.xCoord) * (a * c + W.xCoord) * (b * c + W.xCoord) by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phiTriple_fst, phiTriple_snd_fst, div_mul_div_comm, ← sq, heq]
    field_simp [hk, hacW, hbcW]
  · rw [phiTriple_fst, phiTriple_snd_snd, div_mul_div_comm, ← sq, heq]
    field_simp [hk, habW, hbcW]
  · rw [phiTriple_snd_fst, phiTriple_snd_snd, div_mul_div_comm, ← sq, heq]
    field_simp [hk, habW, hacW]
  · rw [phiTriple_fst, phiTriple_snd_fst, phiTriple_snd_snd, div_mul_div_comm, div_mul_div_comm,
      show W.yCoord * W.yCoord * W.yCoord = W.yCoord * W.yCoord ^ 2 by ring, heq]
    field_simp [hk, habW, hacW, hbcW]

/-- When `a, b, c` are distinct and nonzero, `2 • W ≠ 0`, and `k ≠ 0`, the three entries of
`phiTriple a b c W k` are distinct and nonzero. -/
theorem phiTriple_distinct_nonzero {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) :
    TripleDistinctNonzero (phiTriple a b c W k) := by
  obtain ⟨_, hy0, habW, hacW, hbcW⟩ := coords_ne_zero_of_two_smul_ne_zero h2W
  have hcancel : ∀ {u v : ℚ}, u ≠ 0 → v ≠ 0 → W.yCoord / (k * u) = W.yCoord / (k * v) → u = v := by
    intro u v hu hv h
    have h' := (div_eq_div_iff (mul_ne_zero hk hu) (mul_ne_zero hk hv)).mp h
    exact (mul_left_cancel₀ hk (mul_left_cancel₀ hy0 h')).symm
  rw [tripleDistinctNonzero_iff]
  simp only [phiTriple_fst, phiTriple_snd_fst, phiTriple_snd_snd]
  exact ⟨div_ne_zero hy0 (mul_ne_zero hk hbcW), div_ne_zero hy0 (mul_ne_zero hk hacW),
    div_ne_zero hy0 (mul_ne_zero hk habW),
    fun h ↦ hab (mul_right_cancel₀ hc (by linarith [hcancel hbcW hacW h])).symm,
    fun h ↦ hac (mul_right_cancel₀ hb (by linarith [hcancel hbcW habW h])).symm,
    fun h ↦ hbc (mul_left_cancel₀ ha (by linarith [hcancel hacW habW h])).symm⟩

/-- Acting on `inducedCurve a b c` by `phiVariableChange k hk` yields the induced elliptic curve
of `phiTriple a b c W k`. -/
theorem phiVariableChange_smul_inducedCurve {a b c : ℚ}
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    phiVariableChange k hk • inducedCurve a b c =
      inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
        (phiTriple a b c W k).2.2 := by
  obtain ⟨hW0, _, _, _, _⟩ := coords_ne_zero_of_two_smul_ne_zero h2W
  obtain ⟨h12, h13, h23, h123⟩ := phiTriple_products h2W hk
  have heq : W.yCoord ^ 2 = (W.xCoord + a * b) * (W.xCoord + a * c) * (W.xCoord + b * c) :=
    (inducedCurve_equation_iff a b c W.xCoord W.yCoord).mp (Point.nonsingular_coords hW0).1
  have hr : (1 - k ^ 2 : ℚ) = W.xCoord := by linarith
  set a' := (phiTriple a b c W k).1
  set b' := (phiTriple a b c W k).2.1
  set c' := (phiTriple a b c W k).2.2
  have ha4_id : a' * b' * c' * (a' + b' + c') =
      (a' * b') * (a' * c') + (a' * b') * (b' * c') + (a' * c') * (b' * c') := by ring
  ext
  · simp [variableChange_a₁, inducedCurve_a₁]
  · simp only [variableChange_a₂, phiVariableChange_u_inv, phiVariableChange_r,
      phiVariableChange_s, inducedCurve_a₁, inducedCurve_a₂]
    rw [hr, h12, h13, h23]; field_simp [hk]; ring
  · simp [variableChange_a₃, inducedCurve_a₁, inducedCurve_a₃]
  · simp only [variableChange_a₄, phiVariableChange_u_inv, phiVariableChange_r,
      phiVariableChange_s, phiVariableChange_t, inducedCurve_a₁, inducedCurve_a₂,
      inducedCurve_a₃, inducedCurve_a₄]
    rw [hr, ha4_id, h12, h13, h23]; field_simp [hk]; ring
  · simp only [variableChange_a₆, phiVariableChange_u_inv, phiVariableChange_r,
      phiVariableChange_t, inducedCurve_a₁, inducedCurve_a₂,
      inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆]
    rw [hr, h123]; field_simp [hk]; linarith [heq]

/-- The group isomorphism between the rational points of `inducedCurve a b c` and those of
`inducedCurve a' b' c'` induced by `phiVariableChange k hk`. -/
noncomputable def phiAddEquiv {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    (inducedCurve a b c).toAffine.Point ≃+
      (inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
        (phiTriple a b c W k).2.2).toAffine.Point :=
  (Point.addEquivVariableChange (inducedCurve a b c) (phiVariableChange k hk)).symm.trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
      (phiVariableChange_smul_inducedCurve h2W hk hkx))

theorem phiAddEquiv_def {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    phiAddEquiv h2W hk hkx =
      (Point.addEquivVariableChange (inducedCurve a b c) (phiVariableChange k hk)).symm.trans
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
          (phiVariableChange_smul_inducedCurve h2W hk hkx)) := by rfl

/-- The $x$-coordinate formula `(x, y) ↦ x / k² + 1 - 1 / k²` for `phiAddEquiv`. -/
theorem xCoord_phiAddEquiv_of_ne_zero {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point}
    {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    {Q : (inducedCurve a b c).toAffine.Point} (hQ : Q ≠ 0) :
    (phiAddEquiv h2W hk hkx Q).xCoord = Q.xCoord / k ^ 2 + 1 - 1 / k ^ 2 := by
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hQ
  rw [phiAddEquiv_def, AddEquiv.trans_apply, Point.coe_addEquivVariableChange_symm,
    Point.equivVariableChange_symm_some, AddEquiv.cast_apply,
    Point.cast_some (phiVariableChange_smul_inducedCurve h2W hk hkx),
    Point.xCoord_some, Point.xCoord_some, phiVariableChange_inv_u, phiVariableChange_inv_r]
  field_simp [hk]; ring

/-- The $y$-coordinate formula `(x, y) ↦ y / k³` for `phiAddEquiv`. -/
theorem yCoord_phiAddEquiv_of_ne_zero {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point}
    {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    {Q : (inducedCurve a b c).toAffine.Point} (hQ : Q ≠ 0) :
    (phiAddEquiv h2W hk hkx Q).yCoord = Q.yCoord / k ^ 3 := by
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hQ
  rw [phiAddEquiv_def, AddEquiv.trans_apply, Point.coe_addEquivVariableChange_symm,
    Point.equivVariableChange_symm_some, AddEquiv.cast_apply,
    Point.cast_some (phiVariableChange_smul_inducedCurve h2W hk hkx),
    Point.yCoord_some, Point.yCoord_some, phiVariableChange_inv_u, phiVariableChange_inv_s,
    phiVariableChange_inv_t]
  field_simp [hk]; ring

/-- The inverse $x$-coordinate formula `(X, Y) ↦ k² X + 1 - k²` for `(phiAddEquiv ...).symm`. -/
theorem xCoord_phiAddEquiv_symm_of_ne_zero {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point}
    {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    {Q' : (inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
      (phiTriple a b c W k).2.2).toAffine.Point} (hQ' : Q' ≠ 0) :
    ((phiAddEquiv h2W hk hkx).symm Q').xCoord = k ^ 2 * Q'.xCoord + 1 - k ^ 2 := by
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hQ'
  rw [phiAddEquiv_def, AddEquiv.symm_trans_apply, AddEquiv.symm_symm, AddEquiv.cast_symm_apply,
    Point.cast_some (phiVariableChange_smul_inducedCurve h2W hk hkx).symm,
    Point.coe_addEquivVariableChange, Point.equivVariableChange_some,
    Point.xCoord_some, Point.xCoord_some, phiVariableChange_u, phiVariableChange_r]
  ring

/-- The inverse $y$-coordinate formula `(X, Y) ↦ k³ Y` for `(phiAddEquiv ...).symm`. -/
theorem yCoord_phiAddEquiv_symm_of_ne_zero {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point}
    {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    {Q' : (inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
      (phiTriple a b c W k).2.2).toAffine.Point} (hQ' : Q' ≠ 0) :
    ((phiAddEquiv h2W hk hkx).symm Q').yCoord = k ^ 3 * Q'.yCoord := by
  obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hQ'
  rw [phiAddEquiv_def, AddEquiv.symm_trans_apply, AddEquiv.symm_symm, AddEquiv.cast_symm_apply,
    Point.cast_some (phiVariableChange_smul_inducedCurve h2W hk hkx).symm,
    Point.coe_addEquivVariableChange, Point.equivVariableChange_some,
    Point.yCoord_some, Point.yCoord_some, phiVariableChange_u, phiVariableChange_s,
    phiVariableChange_t]
  ring

private lemma phiAddEquiv_eq_of_coords {a b c : ℚ} {W Q : (inducedCurve a b c).toAffine.Point}
    {k : ℚ} (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2)
    {Q' : (inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
      (phiTriple a b c W k).2.2).toAffine.Point}
    (hQ : Q ≠ 0) (hQ' : Q' ≠ 0)
    (hx : Q.xCoord / k ^ 2 + 1 - 1 / k ^ 2 = Q'.xCoord)
    (hy : Q.yCoord / k ^ 3 = Q'.yCoord) :
    phiAddEquiv h2W hk hkx Q = Q' := by
  refine Point.eq_of_coords (fun h ↦ hQ ((phiAddEquiv h2W hk hkx).injective
    (h.trans (map_zero _).symm))) hQ' ?_ ?_
  · rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx hQ, hx]
  · rw [yCoord_phiAddEquiv_of_ne_zero h2W hk hkx hQ, hy]

/-- `phiAddEquiv` maps `W` to the canonical point `pointP` on the target curve. -/
theorem phiAddEquiv_W {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    have hT := (tripleDistinctNonzero_iff _ _ _).mp
      (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
    phiAddEquiv h2W hk hkx W =
      pointP hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 := by
  intro hT
  obtain ⟨hW0, _, _, _, _⟩ := coords_ne_zero_of_two_smul_ne_zero h2W
  obtain ⟨_, _, _, h123⟩ := phiTriple_products h2W hk
  refine phiAddEquiv_eq_of_coords h2W hk hkx hW0
    (pointP_ne_zero hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2) ?_ ?_
  · rw [xCoord_pointP, show W.xCoord = 1 - k ^ 2 by linarith]; field_simp [hk]; ring
  · rw [yCoord_pointP, h123]

/-- `phiAddEquiv` maps `pointT1 = [-ab, 0]` to `pointT1 = [-a'b', 0]`. -/
theorem phiAddEquiv_pointT1 {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    have hT := (tripleDistinctNonzero_iff _ _ _).mp
      (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
    phiAddEquiv h2W hk hkx (pointT1 ha hb hc hab hac hbc) =
      pointT1 hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 := by
  intro hT
  obtain ⟨h12, _, _, _⟩ := phiTriple_products h2W hk
  refine phiAddEquiv_eq_of_coords h2W hk hkx (pointT1_ne_zero ha hb hc hab hac hbc)
    (pointT1_ne_zero hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2) ?_ ?_
  · rw [xCoord_pointT1, xCoord_pointT1, h12, show W.xCoord = 1 - k ^ 2 by linarith]
    field_simp [hk]; ring
  · rw [yCoord_pointT1, yCoord_pointT1, zero_div]

/-- `phiAddEquiv` maps `pointT2 = [-ac, 0]` to `pointT2 = [-a'c', 0]`. -/
theorem phiAddEquiv_pointT2 {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    have hT := (tripleDistinctNonzero_iff _ _ _).mp
      (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
    phiAddEquiv h2W hk hkx (pointT2 ha hb hc hab hac hbc) =
      pointT2 hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 := by
  intro hT
  obtain ⟨_, h13, _, _⟩ := phiTriple_products h2W hk
  refine phiAddEquiv_eq_of_coords h2W hk hkx (pointT2_ne_zero ha hb hc hab hac hbc)
    (pointT2_ne_zero hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2) ?_ ?_
  · rw [xCoord_pointT2, xCoord_pointT2, h13, show W.xCoord = 1 - k ^ 2 by linarith]
    field_simp [hk]; ring
  · rw [yCoord_pointT2, yCoord_pointT2, zero_div]

/-- `phiAddEquiv` maps `pointT3 = [-bc, 0]` to `pointT3 = [-b'c', 0]`. -/
theorem phiAddEquiv_pointT3 {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    have hT := (tripleDistinctNonzero_iff _ _ _).mp
      (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
    phiAddEquiv h2W hk hkx (pointT3 ha hb hc hab hac hbc) =
      pointT3 hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 := by
  intro hT
  obtain ⟨_, _, h23, _⟩ := phiTriple_products h2W hk
  refine phiAddEquiv_eq_of_coords h2W hk hkx (pointT3_ne_zero ha hb hc hab hac hbc)
    (pointT3_ne_zero hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2) ?_ ?_
  · rw [xCoord_pointT3, xCoord_pointT3, h23, show W.xCoord = 1 - k ^ 2 by linarith]
    field_simp [hk]; ring
  · rw [yCoord_pointT3, yCoord_pointT3, zero_div]

/-- `phiAddEquiv` preserves the $x$-coordinate `1` of `pointS`. -/
theorem xCoord_phiAddEquiv_pointS {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    (phiAddEquiv h2W hk hkx (pointS ha hb hc hab hac hbc hr hs ht)).xCoord = 1 := by
  rw [xCoord_phiAddEquiv_of_ne_zero h2W hk hkx
    (pointS_ne_zero ha hb hc hab hac hbc hr hs ht), xCoord_pointS]
  field_simp [hk]; ring

/-- The degree-one isogeny `inducedCurve a b c ⟶ inducedCurve a' b' c'` induced by
`phiVariableChange k hk`. -/
noncomputable def phiIsogeny {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    TauCeti.Isogeny (inducedCurve a b c)
      (inducedCurve (phiTriple a b c W k).1 (phiTriple a b c W k).2.1
        (phiTriple a b c W k).2.2) :=
  TauCeti.Isogeny.variableChangeIsogeny (phiVariableChange k hk)
    (phiVariableChange_smul_inducedCurve h2W hk hkx)

theorem phiIsogeny_def {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    phiIsogeny h2W hk hkx =
      TauCeti.Isogeny.variableChangeIsogeny (phiVariableChange k hk)
        (phiVariableChange_smul_inducedCurve h2W hk hkx) := by rfl

/-- `phiIsogeny` has degree `1`. -/
@[simp] theorem degree_phiIsogeny {a b c : ℚ} {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h2W : 2 • W ≠ 0) (hk : k ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    (phiIsogeny h2W hk hkx).degree = 1 := by
  rw [phiIsogeny_def]
  exact TauCeti.Isogeny.degree_variableChangeIsogeny _ _

/-! ### Uniqueness of the triple up to simultaneous sign -/

private lemma card_triple_eq_three {x y z : ℚ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset ℚ).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using hyz
  · simp [hxy, hxz]

private lemma inducedCurve_eq_of_finset_eq {a b c a' b' c' : ℚ}
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (hset : ({a', b', c'} : Finset ℚ) = {a, b, c}) :
    inducedCurve a b c = inducedCurve a' b' c' := by
  have hmem : ∀ x ∈ ({a', b', c'} : Finset ℚ), x = a ∨ x = b ∨ x = c := fun x hx ↦ by
    rw [hset] at hx; simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hmem a' (by simp) with rfl | rfl | rfl <;>
    rcases hmem b' (by simp) with h1 | h1 | h1 <;>
    rcases hmem c' (by simp) with h2 | h2 | h2 <;>
    first
    | exact absurd h1.symm hab' | exact absurd h2.symm hac'
    | exact absurd (h1.trans h2.symm) hbc'
    | (subst h1; subst h2; ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
        inducedCurve_a₄, inducedCurve_a₆] <;> ring)

/-- Two distinct nonzero triples determine the same Weierstrass curve `inducedCurve` if and only
if their underlying `Finset`s are equal or negatives of each other. -/
theorem inducedCurve_eq_iff_triple_eq_or_neg {a b c a' b' c' : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    inducedCurve a b c = inducedCurve a' b' c' ↔
      ({a', b', c'} : Finset ℚ) = {a, b, c} ∨ ({a', b', c'} : Finset ℚ) = {-a, -b, -c} := by
  constructor
  · intro hE
    have h2 : a * b + a * c + b * c = a' * b' + a' * c' + b' * c' := by
      simpa [inducedCurve_a₂] using congrArg WeierstrassCurve.a₂ hE
    have h4 : a * b * c * (a + b + c) = a' * b' * c' * (a' + b' + c') := by
      simpa [inducedCurve_a₄] using congrArg WeierstrassCurve.a₄ hE
    have h6 : (a * b * c) ^ 2 = (a' * b' * c') ^ 2 := by
      simpa [inducedCurve_a₆] using congrArg WeierstrassCurve.a₆ hE
    have hmem_pair : ∀ u : ℚ, (u = a' * b' ∨ u = a' * c' ∨ u = b' * c') →
        u = a * b ∨ u = a * c ∨ u = b * c := fun u hu ↦ by
      have hz : (-u + a * b) * (-u + a * c) * (-u + b * c) = 0 := by
        have hpoly : (-u + a * b) * (-u + a * c) * (-u + b * c) =
            (-u + a' * b') * (-u + a' * c') * (-u + b' * c') := by
          linear_combination u ^ 2 * h2 - u * h4 + h6
        rw [hpoly]; rcases hu with rfl | rfl | rfl <;> ring
      rcases mul_eq_zero.mp hz with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2'
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hsub_of_prod : ∀ ε : ℚ, a' * b' * c' = ε * (a * b * c) →
        ({a', b', c'} : Finset ℚ) ⊆ {ε * a, ε * b, ε * c} := fun ε hε x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      have hdiv : ∀ {y z : ℚ}, x * (y * z) = a' * b' * c' →
          y * z = a * b ∨ y * z = a * c ∨ y * z = b * c →
          x = ε * a ∨ x = ε * b ∨ x = ε * c := by
        intro y z hxyz hyz
        rcases hyz with h' | h' | h'
        · exact Or.inr (Or.inr (mul_right_cancel₀ (mul_ne_zero ha hb)
            (by linear_combination hxyz + hε - x * h')))
        · exact Or.inr (Or.inl (mul_right_cancel₀ (mul_ne_zero ha hc)
            (by linear_combination hxyz + hε - x * h')))
        · exact Or.inl (mul_right_cancel₀ (mul_ne_zero hb hc)
            (by linear_combination hxyz + hε - x * h'))
      rcases hx with rfl | rfl | rfl
      · exact hdiv (by ring) (hmem_pair (b' * c') (Or.inr (Or.inr rfl)))
      · exact hdiv (by ring) (hmem_pair (a' * c') (Or.inr (Or.inl rfl)))
      · exact hdiv (by ring) (hmem_pair (a' * b') (Or.inl rfl))
    have hcard' : ({a', b', c'} : Finset ℚ).card = 3 := card_triple_eq_three hab' hac' hbc'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h6.symm with hpos | hneg
    · exact Or.inl (Finset.eq_of_subset_of_card_le
        (by simpa [one_mul] using hsub_of_prod 1 (by linarith))
        (by rw [hcard', card_triple_eq_three hab hac hbc]))
    · exact Or.inr (Finset.eq_of_subset_of_card_le
        (by simpa [neg_one_mul] using hsub_of_prod (-1) (by linarith))
        (by rw [hcard', card_triple_eq_three (fun h ↦ hab (neg_inj.mp h))
              (fun h ↦ hac (neg_inj.mp h)) (fun h ↦ hbc (neg_inj.mp h))]))
  · rintro (hpos | hneg)
    · exact inducedCurve_eq_of_finset_eq hab' hac' hbc' hpos
    · have hneg_eq : inducedCurve a b c = inducedCurve (-a) (-b) (-c) := by
        ext <;> simp [inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄,
          inducedCurve_a₆]; ring
      rw [hneg_eq]; exact inducedCurve_eq_of_finset_eq hab' hac' hbc' hneg

/-! ### Characterization of isomorphic induced curves and Erratum #6 counterexample -/

/-- If `W ≠ 0`, `W ≠ ±S`, and `1 - W.xCoord = k ^ 2`, then `k ≠ 0`. -/
theorem ne_zero_of_one_sub_xCoord_eq_sq {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (hW0 : W ≠ 0)
    (hWS : W ≠ pointS ha hb hc hab hac hbc hr hs ht)
    (hWnegS : W ≠ -pointS ha hb hc hab hac hbc hr hs ht)
    (hkx : 1 - W.xCoord = k ^ 2) : k ≠ 0 := fun hk0 ↦ by
  have hx1 : W.xCoord = (pointS ha hb hc hab hac hbc hr hs ht).xCoord := by
    rw [xCoord_pointS]; rw [hk0] at hkx; linarith
  rcases Point.eq_or_eq_neg_of_xCoord_eq hW0
      (pointS_ne_zero ha hb hc hab hac hbc hr hs ht) hx1 with h | h
  · exact hWS h
  · exact hWnegS h

/-- Forward characterization of isomorphic induced curves under the sharp hypotheses
`W ≠ ±S`, `2 • W ≠ 0`, and `1 - W.xCoord = k ^ 2`. -/
theorem prop_phi_forward {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (hWS : W ≠ pointS ha hb hc hab hac hbc hr hs ht)
    (hWnegS : W ≠ -pointS ha hb hc hab hac hbc hr hs ht)
    (h2W : 2 • W ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    let T := phiTriple a b c W k
    ∃ hk : k ≠ 0,
      IsRatDiophantineTriple T.1 T.2.1 T.2.2 ∧
      orderThreePoly T.1 T.2.1 T.2.2 = 0 ∧
      phiVariableChange k hk • inducedCurve a b c = inducedCurve T.1 T.2.1 T.2.2 ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve T.1 T.2.1 T.2.2),
        φ.degree = 1 := by
  dsimp only
  have hW0 : W ≠ 0 := (coords_ne_zero_of_two_smul_ne_zero h2W).1
  have hk : k ≠ 0 :=
    ne_zero_of_one_sub_xCoord_eq_sq ha hb hc hab hac hbc hr hs ht hW0 hWS hWnegS hkx
  set a' := (phiTriple a b c W k).1
  set b' := (phiTriple a b c W k).2.1
  set c' := (phiTriple a b c W k).2.2
  obtain ⟨ha', hb', hc', hab', hac', hbc'⟩ := (tripleDistinctNonzero_iff a' b' c').mp
    (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
  set φE := phiAddEquiv h2W hk hkx
  set S := pointS ha hb hc hab hac hbc hr hs ht
  set R := pointR ha hb hc hab hac hbc hr hs ht
  have hφS0 : φE S ≠ 0 := fun h ↦
    pointS_ne_zero ha hb hc hab hac hbc hr hs ht (φE.injective (h.trans (map_zero φE).symm))
  have h2φR : 2 • φE R = φE S := by
    rw [← map_nsmul, two_smul_pointR ha hb hc hab hac hbc hr hs ht]
  have hφSx : (φE S).xCoord = 1 :=
    xCoord_phiAddEquiv_pointS ha hb hc hab hac hbc hr hs ht h2W hk hkx
  obtain ⟨hsq1, hsq2, hsq3⟩ := isSquare_xCoord_two_smul_add (by rwa [h2φR] : 2 • φE R ≠ 0)
  rw [h2φR, hφSx] at hsq1 hsq2 hsq3
  obtain ⟨r', hr'⟩ := (by rwa [add_comm] at hsq1 : IsSquare (a' * b' + 1))
  obtain ⟨s', hs'⟩ := (by rwa [add_comm] at hsq2 : IsSquare (a' * c' + 1))
  obtain ⟨t', ht'⟩ := (by rwa [add_comm] at hsq3 : IsSquare (b' * c' + 1))
  have hr'' : a' * b' + 1 = r' ^ 2 := by rw [hr']; ring
  have hs'' : a' * c' + 1 = s' ^ 2 := by rw [hs']; ring
  have ht'' : b' * c' + 1 = t' ^ 2 := by rw [ht']; ring
  set S' := pointS ha' hb' hc' hab' hac' hbc' hr'' hs'' ht''
  have h3φS : 3 • φE S = 0 := by
    rw [← map_nsmul, (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS,
      map_zero]
  have h3S' : 3 • S' = 0 := by
    dsimp only [S']
    rcases Point.eq_or_eq_neg_of_xCoord_eq hφS0
        (pointS_ne_zero ha' hb' hc' hab' hac' hbc' hr'' hs'' ht'')
        (by rw [hφSx, xCoord_pointS]) with h | h
    · rwa [← h]
    · exact neg_eq_zero.mp (by rw [← smul_neg, ← h, h3φS])
  refine ⟨hk, ?_, (three_smul_pointS_eq_zero_iff ha' hb' hc' hab' hac' hbc' hr'' hs'' ht'').mp h3S',
    phiVariableChange_smul_inducedCurve h2W hk hkx,
    ⟨phiIsogeny h2W hk hkx, degree_phiIsogeny h2W hk hkx⟩⟩
  rw [isRatDiophantineTriple_iff]
  exact ⟨ha', hb', hc', hab', hac', hbc', ⟨r', hr'⟩, ⟨s', hs'⟩, ⟨t', ht'⟩⟩

/-- Forward characterization of isomorphic induced curves under the stronger condition
`6 • W ≠ 0`. -/
theorem prop_phi_forward_of_six_smul_ne_zero {a b c r s t : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    {W : (inducedCurve a b c).toAffine.Point} {k : ℚ}
    (h6W : 6 • W ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    let T := phiTriple a b c W k
    ∃ hk : k ≠ 0,
      IsRatDiophantineTriple T.1 T.2.1 T.2.2 ∧
      orderThreePoly T.1 T.2.1 T.2.2 = 0 ∧
      phiVariableChange k hk • inducedCurve a b c = inducedCurve T.1 T.2.1 T.2.2 ∧
      ∃ φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve T.1 T.2.1 T.2.2),
        φ.degree = 1 := by
  have h3S : 3 • pointS ha hb hc hab hac hbc hr hs ht = 0 :=
    (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS
  have h2W : 2 • W ≠ 0 := fun h ↦ h6W (by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_nsmul, h, nsmul_zero])
  have hWS : W ≠ pointS ha hb hc hab hac hbc hr hs ht := fun h ↦ h6W (by
    rw [h, show (6 : ℕ) = 3 * 2 by norm_num, mul_nsmul, h3S, nsmul_zero])
  have hWnegS : W ≠ -pointS ha hb hc hab hac hbc hr hs ht := fun h ↦ h6W (by
    rw [h, show (6 : ℕ) = 3 * 2 by norm_num, mul_nsmul, smul_neg, h3S, neg_zero, nsmul_zero])
  exact prop_phi_forward ha hb hc hab hac hbc hr hs ht hS hWS hWnegS h2W hkx

/-- Sharp converse characterization: every degree-one isogeny between induced elliptic curves of
rational Diophantine triples with `orderThreePoly = 0` arises from `phiVariableChange` for a
point `W` with `W ≠ ±S`, `2 • W ≠ 0`, and `1 - W.xCoord = k ^ 2`, and the target triple agrees
with `phiTriple a b c W k` up to simultaneous sign. -/
theorem prop_phi_converse {a b c r s t a' b' c' : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hS : orderThreePoly a b c = 0)
    (htriple' : IsRatDiophantineTriple a' b' c') (hS' : orderThreePoly a' b' c' = 0)
    (φ : TauCeti.Isogeny (inducedCurve a b c) (inducedCurve a' b' c'))
    (hφ : φ.degree = 1) :
    ∃ (W : (inducedCurve a b c).toAffine.Point) (k : ℚ) (hk : k ≠ 0),
      W ≠ pointS ha hb hc hab hac hbc hr hs ht ∧
      W ≠ -pointS ha hb hc hab hac hbc hr hs ht ∧
      2 • W ≠ 0 ∧ 1 - W.xCoord = k ^ 2 ∧
      ∃ hC : phiVariableChange k hk • inducedCurve a b c = inducedCurve a' b' c',
        TauCeti.Isogeny.variableChangeIsogeny (phiVariableChange k hk) hC = φ ∧
        let T := phiTriple a b c W k
        (({a', b', c'} : Finset ℚ) = {T.1, T.2.1, T.2.2} ∨
         ({a', b', c'} : Finset ℚ) = {-T.1, -T.2.1, -T.2.2}) := by
  rw [isRatDiophantineTriple_iff] at htriple'
  obtain ⟨ha', hb', hc', hab', hac', hbc', ⟨r', hr'⟩, ⟨s', hs'⟩, ⟨t', ht'⟩⟩ := htriple'
  have hr'' : a' * b' + 1 = r' ^ 2 := by rw [hr']; ring
  have hs'' : a' * c' + 1 = s' ^ 2 := by rw [hs']; ring
  have ht'' : b' * c' + 1 = t' ^ 2 := by rw [ht']; ring
  have _ : (inducedCurve a b c).IsElliptic := inducedCurve_isElliptic ha hb hc hab hac hbc
  have _ : (inducedCurve a' b' c').IsElliptic := inducedCurve_isElliptic ha' hb' hc' hab' hac' hbc'
  obtain ⟨C, hCE, hφC⟩ := TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one φ hφ
  have hCs : C.s = 0 := by
    have h1 := congrArg WeierstrassCurve.a₁ hCE
    simp only [variableChange_a₁, inducedCurve_a₁, zero_add] at h1
    linarith [(mul_eq_zero.mp h1).resolve_left C.u⁻¹.ne_zero]
  have hCt : C.t = 0 := by
    have h3 := congrArg WeierstrassCurve.a₃ hCE
    simp only [variableChange_a₃, inducedCurve_a₁, inducedCurve_a₃, mul_zero, add_zero,
      zero_add] at h3
    linarith [(mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 C.u⁻¹.ne_zero)]
  let ψ : (inducedCurve a' b' c').toAffine.Point ≃+ (inducedCurve a b c).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hCE.symm).trans
      (Point.addEquivVariableChange (inducedCurve a b c) C)
  have hψ_coords : ∀ Q' : (inducedCurve a' b' c').toAffine.Point, Q' ≠ 0 →
      (ψ Q').xCoord = (C.u : ℚ) ^ 2 * Q'.xCoord + C.r ∧
      (ψ Q').yCoord = (C.u : ℚ) ^ 3 * Q'.yCoord := by
    intro Q' hQ'
    obtain ⟨x, y, hns, rfl⟩ := Point.exists_eq_some_of_ne_zero hQ'
    simp only [ψ, AddEquiv.trans_apply, AddEquiv.cast_apply, Point.cast_some hCE.symm,
      Point.coe_addEquivVariableChange, Point.equivVariableChange_some, Point.xCoord_some,
      Point.yCoord_some, hCs, hCt, zero_mul, mul_zero, add_zero, and_self]
  set S' := pointS ha' hb' hc' hab' hac' hbc' hr'' hs'' ht''
  have hS'0 : S' ≠ 0 := pointS_ne_zero ha' hb' hc' hab' hac' hbc' hr'' hs'' ht''
  have h3S' : 3 • S' = 0 :=
    (three_smul_pointS_eq_zero_iff ha' hb' hc' hab' hac' hbc' hr'' hs'' ht'').mpr hS'
  have hψS'x : (ψ S').xCoord = 1 := by
    rcases eq_pointS_or_eq_neg_pointS_of_three_smul ha hb hc hab hac hbc hr hs ht hS
        (fun h ↦ hS'0 (ψ.injective (h.trans (map_zero ψ).symm)))
        (by rw [← map_nsmul, h3S', map_zero]) with h | h
    · rw [h, xCoord_pointS]
    · rw [h, Point.xCoord_neg, xCoord_pointS]
  have hCr : C.r = 1 - (C.u : ℚ) ^ 2 := by
    have hx := (hψ_coords S' hS'0).1
    rw [hψS'x, xCoord_pointS, mul_one] at hx; linarith
  set k : ℚ := (C.u : ℚ)
  have hk : k ≠ 0 := C.u.ne_zero
  have hC_eq : phiVariableChange k hk = C := by
    ext
    · simp [phiVariableChange_u, k]
    · rw [phiVariableChange_r, hCr]
    · rw [phiVariableChange_s, hCs]
    · rw [phiVariableChange_t, hCt]
  set P' := pointP ha' hb' hc' hab' hac' hbc'
  have hP'0 : P' ≠ 0 := pointP_ne_zero ha' hb' hc' hab' hac' hbc'
  set W : (inducedCurve a b c).toAffine.Point := ψ P'
  have hW_coords := hψ_coords P' hP'0
  have hWx : W.xCoord = 1 - k ^ 2 := by
    rw [hW_coords.1, xCoord_pointP, mul_zero, zero_add, hCr]
  have hWy : W.yCoord = k ^ 3 * (a' * b' * c') := by rw [hW_coords.2, yCoord_pointP]
  have hkx : 1 - W.xCoord = k ^ 2 := by linarith
  have hW0 : W ≠ 0 := fun h ↦ hP'0 (ψ.injective (h.trans (map_zero ψ).symm))
  have h2W : 2 • W ≠ 0 := by
    obtain ⟨x, y, hns, hW_some⟩ := Point.exists_eq_some_of_ne_zero hW0
    have hy0 : y ≠ 0 := by
      have : y = W.yCoord := by rw [hW_some, Point.yCoord_some]
      rw [this, hWy]; exact mul_ne_zero (pow_ne_zero 3 hk) (mul_ne_zero (mul_ne_zero ha' hb') hc')
    have hyne : y ≠ (inducedCurve a b c).toAffine.negY x y := fun h ↦ hy0 (by
      simp only [WeierstrassCurve.Affine.negY, inducedCurve_a₁, inducedCurve_a₃] at h; linarith)
    rw [two_nsmul, hW_some, Point.add_self_of_Y_ne hyne]; exact Point.some_ne_zero _
  have hWS : W ≠ pointS ha hb hc hab hac hbc hr hs ht := fun h ↦
    hk (sq_eq_zero_iff.mp (by linarith [show W.xCoord = 1 by rw [h, xCoord_pointS]]))
  have hWnegS : W ≠ -pointS ha hb hc hab hac hbc hr hs ht := fun h ↦
    hk (sq_eq_zero_iff.mp (by
      linarith [show W.xCoord = 1 by rw [h, Point.xCoord_neg, xCoord_pointS]]))
  have hC : phiVariableChange k hk • inducedCurve a b c = inducedCurve a' b' c' := by
    rw [hC_eq]; exact hCE
  have hφ_eq : TauCeti.Isogeny.variableChangeIsogeny (phiVariableChange k hk) hC = φ := by
    rw [← hφC]
    have key : ∀ (C₁ C₂ : VariableChange ℚ)
        (h₁ : C₁ • inducedCurve a b c = inducedCurve a' b' c')
        (h₂ : C₂ • inducedCurve a b c = inducedCurve a' b' c'), C₁ = C₂ →
        TauCeti.Isogeny.variableChangeIsogeny C₁ h₁ =
          TauCeti.Isogeny.variableChangeIsogeny C₂ h₂ := by
      rintro C₁ _ h₁ h₂ rfl; rfl
    exact key _ _ hC hCE hC_eq
  have hT := (tripleDistinctNonzero_iff _ _ _).mp
    (phiTriple_distinct_nonzero ha hb hc hab hac hbc h2W hk)
  have hE_eq := (phiVariableChange_smul_inducedCurve h2W hk hkx).symm.trans hC
  exact ⟨W, k, hk, hWS, hWnegS, h2W, hkx, hC, hφ_eq,
    (inducedCurve_eq_iff_triple_eq_or_neg hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1
      hT.2.2.2.2.1 hT.2.2.2.2.2 ha' hb' hc' hab' hac' hbc').mp hE_eq⟩

/-- Counterexample showing that `6 • W ≠ 0` is too strong for the converse characterization: for
`{-7/4, -12/7, 15/28}`, `orderThreePoly = 0`, every self-change of variables has `r = 0` and
`u² = 1`, and every point `W` with `1 - W.xCoord = k²` inducing the curve satisfies `6 • W = 0`. -/
theorem counterexample_prop_phi_six_smul :
    IsRatDiophantineTriple (-7 / 4) (-12 / 7) (15 / 28) ∧
    orderThreePoly (-7 / 4) (-12 / 7) (15 / 28) = 0 ∧
    (∀ C : VariableChange ℚ,
      C • inducedCurve (-7 / 4) (-12 / 7) (15 / 28) =
        inducedCurve (-7 / 4) (-12 / 7) (15 / 28) →
      C.r = 0 ∧ (C.u : ℚ) ^ 2 = 1) ∧
    (∀ (W : (inducedCurve (-7 / 4) (-12 / 7) (15 / 28)).toAffine.Point)
        (k : ℚ) (hk : k ≠ 0),
      1 - W.xCoord = k ^ 2 →
      phiVariableChange k hk • inducedCurve (-7 / 4) (-12 / 7) (15 / 28) =
        inducedCurve (-7 / 4) (-12 / 7) (15 / 28) →
      6 • W = 0) := by
  set a : ℚ := -7 / 4
  set b : ℚ := -12 / 7
  set c : ℚ := 15 / 28
  have ha : a ≠ 0 := by norm_num [a]
  have hb : b ≠ 0 := by norm_num [b]
  have hc : c ≠ 0 := by norm_num [c]
  have hab : a ≠ b := by norm_num [a, b]
  have hac : a ≠ c := by norm_num [a, c]
  have hbc : b ≠ c := by norm_num [b, c]
  have hr : a * b + 1 = (2 : ℚ) ^ 2 := by norm_num [a, b]
  have hs : a * c + 1 = (1 / 4 : ℚ) ^ 2 := by norm_num [a, c]
  have ht : b * c + 1 = (2 / 7 : ℚ) ^ 2 := by norm_num [b, c]
  have htriple : IsRatDiophantineTriple a b c := by
    rw [isRatDiophantineTriple_iff]
    exact ⟨ha, hb, hc, hab, hac, hbc, ⟨2, by linarith⟩, ⟨1 / 4, by linarith⟩, ⟨2 / 7, by linarith⟩⟩
  have hS : orderThreePoly a b c = 0 := by rw [orderThreePoly_def]; norm_num [a, b, c]
  have hc4 : (inducedCurve a b c).c₄ ≠ 0 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, inducedCurve_a₄]
    norm_num [a, b, c]
  have hc6 : (inducedCurve a b c).c₆ ≠ 0 := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃,
      inducedCurve_a₄, inducedCurve_a₆]
    norm_num [a, b, c]
  have haut : ∀ C : VariableChange ℚ,
      C • inducedCurve a b c = inducedCurve a b c → C.r = 0 ∧ (C.u : ℚ) ^ 2 = 1 := by
    intro C hC
    have hu4_inv : (↑C.u⁻¹ : ℚ) ^ 4 = 1 := mul_right_cancel₀ hc4 (by
      have h4 := congrArg WeierstrassCurve.c₄ hC
      rw [variableChange_c₄] at h4; rw [one_mul]; exact h4)
    have hu6_inv : (↑C.u⁻¹ : ℚ) ^ 6 = 1 := mul_right_cancel₀ hc6 (by
      have h6 := congrArg WeierstrassCurve.c₆ hC
      rw [variableChange_c₆] at h6; rw [one_mul]; exact h6)
    have hu2_inv : (↑C.u⁻¹ : ℚ) ^ 2 = 1 := by
      have : (↑C.u⁻¹ : ℚ) ^ 6 = (↑C.u⁻¹ : ℚ) ^ 4 * (↑C.u⁻¹ : ℚ) ^ 2 := by ring
      rw [hu6_inv, hu4_inv, one_mul] at this; exact this.symm
    have hu2 : (C.u : ℚ) ^ 2 = 1 := by
      have hprod : (C.u : ℚ) ^ 2 * (↑C.u⁻¹ : ℚ) ^ 2 = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [hu2_inv, mul_one] at hprod; exact hprod
    have hCs : C.s = 0 := by
      have h1 := congrArg WeierstrassCurve.a₁ hC
      simp only [variableChange_a₁, inducedCurve_a₁, zero_add] at h1
      linarith [(mul_eq_zero.mp h1).resolve_left C.u⁻¹.ne_zero]
    have hCr : C.r = 0 := by
      have h2 := congrArg WeierstrassCurve.a₂ hC
      simp only [variableChange_a₂, inducedCurve_a₁, inducedCurve_a₂, hCs, hu2_inv] at h2
      linarith
    exact ⟨hCr, hu2⟩
  refine ⟨htriple, hS, haut, ?_⟩
  intro W k hk hkx hC
  by_cases hW0 : W = 0
  · rw [hW0, nsmul_zero]
  · have hr0 : (phiVariableChange k hk).r = 0 := (haut (phiVariableChange k hk) hC).1
    rw [phiVariableChange_r] at hr0
    have hWx : W.xCoord = 0 := by linarith
    have h3S : 3 • pointS ha hb hc hab hac hbc hr hs ht = 0 :=
      (three_smul_pointS_eq_zero_iff ha hb hc hab hac hbc hr hs ht).mpr hS
    have h2Px : (2 • pointP ha hb hc hab hac hbc).xCoord = 1 := by
      rw [xCoord_two_smul_pointP ha hb hc hab hac hbc]; norm_num [a, b, c]
    have h2P0 : 2 • pointP ha hb hc hab hac hbc ≠ 0 := by
      have hyne : a * b * c ≠ (inducedCurve a b c).toAffine.negY 0 (a * b * c) := by
        simp only [WeierstrassCurve.Affine.negY, inducedCurve_a₁, inducedCurve_a₃]
        change a * b * c ≠ -(a * b * c) - 0 * 0 - 0; norm_num [a, b, c]
      rw [two_nsmul, pointP_def, Point.add_self_of_Y_ne hyne]; exact Point.some_ne_zero _
    have h6P : 6 • pointP ha hb hc hab hac hbc = 0 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_nsmul]
      rcases Point.eq_or_eq_neg_of_xCoord_eq h2P0
          (pointS_ne_zero ha hb hc hab hac hbc hr hs ht)
          (by rw [h2Px, xCoord_pointS]) with h | h
      · rw [h, h3S]
      · rw [h, smul_neg, h3S, neg_zero]
    rcases Point.eq_or_eq_neg_of_xCoord_eq hW0
        (pointP_ne_zero ha hb hc hab hac hbc) (by rw [hWx, xCoord_pointP]) with h | h
    · rw [h, h6P]
    · rw [h, smul_neg, h6P, neg_zero]

/-! ### Genus-$2$ curve equation and the identity map from `pointP` -/

/-- For a nonzero point `W` on `inducedCurve a b c` with `1 - W.xCoord = k ^ 2`, its coordinates
satisfy the hyperelliptic equation `y² = (1 - k² + ab)(1 - k² + ac)(1 - k² + bc)`. -/
theorem remark2_hyperelliptic_equation {a b c k : ℚ}
    {W : (inducedCurve a b c).toAffine.Point} (hW : W ≠ 0) (hkx : 1 - W.xCoord = k ^ 2) :
    W.yCoord ^ 2 = (1 - k ^ 2 + a * b) * (1 - k ^ 2 + a * c) * (1 - k ^ 2 + b * c) := by
  have heq := (inducedCurve_equation_iff a b c W.xCoord W.yCoord).mp (Point.nonsingular_coords hW).1
  rw [show W.xCoord = 1 - k ^ 2 by linarith] at heq
  exact heq

/-- Choosing `W = pointP` and `k = 1` gives the identity change of variables and recovers
`(a, b, c)` as `phiTriple`. -/
theorem remark2_pointP_induces_id {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    phiVariableChange 1 one_ne_zero = 1 ∧
    phiTriple a b c (pointP ha hb hc hab hac hbc) 1 = (a, b, c) := by
  constructor
  · ext <;> simp [phiVariableChange_def, VariableChange.one_def]
  · simp only [phiTriple_def, xCoord_pointP, yCoord_pointP, add_zero, one_mul, Prod.mk.injEq]
    exact ⟨by field_simp [hb, hc], by field_simp [ha, hc], by field_simp [ha, hb]⟩

end Papers.arxiv_2403_17959

end
