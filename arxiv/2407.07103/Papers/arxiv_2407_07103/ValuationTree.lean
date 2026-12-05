module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubham, "The p-adic valuation of the
   general degree-2 and degree-3 polynomial in 2 variables", arXiv:2407.07103 (v1),
   https://arxiv.org/abs/2407.07103. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Univariate and Bivariate $p$-adic Valuation Trees

Core definitions and finite-field linear congruence counting API for the formalization of
Shubham, *The $p$-adic valuation of the general degree-$2$ and degree-$3$ polynomial in $2$
variables* (`arXiv:2407.07103v1`).

## Main declarations

* `Papers.arxiv_2407_07103.univTwoAdicClass`: the univariate $2$-adic residue class
  $C_{m, j} = \{2^m i + j : i \in \mathbb{N}\}$.
* `Papers.arxiv_2407_07103.IsTerminalUnivTwoAdic`: terminality predicate for $C_{m, j}$ with
  respect to a univariate integer polynomial $f \in \mathbb{Z}[X]$.
* `Papers.arxiv_2407_07103.ValuationLabel`: vertex label in a $p$-adic valuation tree,
  distinguishing non-terminating nodes (`*`) from terminating nodes labelled by valuation $m$.
* `Papers.arxiv_2407_07103.ValuationNode`: vertex at level $l$ in the $p$-adic valuation tree
  of a bivariate integer polynomial $f \in \mathbb{Z}[X_0, X_1]$, represented by its canonical
  residue class modulo $p^l$.
* `Papers.arxiv_2407_07103.nodeLabel`: label assigned to a vertex at level $l$.
* `Papers.arxiv_2407_07103.childNode`: the $p^2$ children at level $k + 1$ of a non-terminating
  vertex at level $k$.
* `Papers.arxiv_2407_07103.HasClosedForm`: absence of an infinite branch in the $p$-adic
  valuation tree of $f$.
* `Papers.arxiv_2407_07103.affineCongruence_trichotomy`: solution-count trichotomy ($p^2$, $0$,
  or $p$) for an affine linear congruence $\alpha + A i + B j \equiv 0 \pmod p$ over
  $\mathrm{Fin}\ p \times \mathrm{Fin}\ p$.

## Source correspondence

* Section 1 (`main.tex:59`): `HasInfiniteBranch`, `HasClosedForm`.
* Definition 2.1 (`main.tex:78`): `univTwoAdicClass`, `IsTerminalUnivTwoAdic`.
* Definition 2.2 (`main.tex:130-138`): `ValuationLabel`, `ValuationNode`, `nodeLabel`, `childNode`.
-/

public section

namespace Papers.arxiv_2407_07103

/-- Helper linking divisibility by consecutive prime powers to `padicValInt`. -/
theorem padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd {p k : ℕ} {z : ℤ}
    (hp : p.Prime) (hdvd : (p : ℤ) ^ k ∣ z) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ z) :
    padicValInt p z = k := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero _)
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hz⟩
  rw [padicValInt.of_ne_one_ne_zero]
  have hge : k ≤ multiplicity (p : ℤ) z :=
    hfin.pow_dvd_iff_le_multiplicity.mp hdvd
  have hlt : multiplicity (p : ℤ) z < k + 1 := by
    by_contra! hle
    exact hndvd (hfin.pow_dvd_iff_le_multiplicity.mpr hle)
  omega

/-- Divisibility by `p ^ padicValInt p z` for any natural `p` and integer `z`. -/
theorem pow_padicValInt_dvd (p : ℕ) (z : ℤ) :
    (p : ℤ) ^ padicValInt p z ∣ z := by
  rw [padicValInt.of_ne_one_ne_zero]
  exact pow_multiplicity_dvd (p : ℤ) z

/-- Non-divisibility by `p ^ (padicValInt p z + 1)` for nonzero integers `z`. -/
theorem not_pow_succ_padicValInt_dvd {p : ℕ} {z : ℤ} (hp : p.Prime) (hz : z ≠ 0) :
    ¬ (p : ℤ) ^ (padicValInt p z + 1) ∣ z := by
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hz⟩
  rw [padicValInt.of_ne_one_ne_zero]
  intro hdvd
  have hle := hfin.pow_dvd_iff_le_multiplicity.mp hdvd
  omega

/-! ### Univariate $2$-adic Residue Classes (Definition 2.1) -/

/-- The univariate $2$-adic residue class $C_{m, j} = \{2^m i + j : i \in \mathbb{N}\}$
(Definition 2.1, `main.tex:77`). -/
@[expose] def univTwoAdicClass (m j : ℕ) : Set ℕ :=
  {n : ℕ | ∃ i : ℕ, n = 2 ^ m * i + j}

theorem univTwoAdicClass_def (m j : ℕ) :
    univTwoAdicClass m j = {n : ℕ | ∃ i : ℕ, n = 2 ^ m * i + j} :=
  rfl

@[simp]
theorem mem_univTwoAdicClass_iff {m j n : ℕ} :
    n ∈ univTwoAdicClass m j ↔ ∃ i : ℕ, n = 2 ^ m * i + j :=
  Iff.rfl

/-- A univariate residue class $C_{m, j}$ is *terminal* for $f \in \mathbb{Z}[X]$ if
$\nu_2(f(2^m i + j))$ is independent of $i \in \mathbb{N}$ (Definition 2.1, `main.tex:78`). -/
@[expose] def IsTerminalUnivTwoAdic (f : Polynomial ℤ) (m j : ℕ) : Prop :=
  ∀ i₁ i₂ : ℕ,
    padicValInt 2 (f.eval ((2 ^ m * i₁ + j : ℕ) : ℤ)) =
      padicValInt 2 (f.eval ((2 ^ m * i₂ + j : ℕ) : ℤ))

theorem isTerminalUnivTwoAdic_def (f : Polynomial ℤ) (m j : ℕ) :
    IsTerminalUnivTwoAdic f m j ↔
      ∀ i₁ i₂ : ℕ,
        padicValInt 2 (f.eval ((2 ^ m * i₁ + j : ℕ) : ℤ)) =
          padicValInt 2 (f.eval ((2 ^ m * i₂ + j : ℕ) : ℤ)) :=
  Iff.rfl

/-- Equivalent characterization of `IsTerminalUnivTwoAdic` by comparison with `i = 0`. -/
theorem isTerminalUnivTwoAdic_iff_eq_zero {f : Polynomial ℤ} {m j : ℕ} :
    IsTerminalUnivTwoAdic f m j ↔
      ∀ i : ℕ,
        padicValInt 2 (f.eval ((2 ^ m * i + j : ℕ) : ℤ)) =
          padicValInt 2 (f.eval (j : ℤ)) := by
  constructor
  · intro h i
    simpa using h i 0
  · intro h i₁ i₂
    rw [h i₁, h i₂]

/-! ### Bivariate $p$-adic Valuation Trees (Definition 2.2) -/

/-- Vertex label in a $p$-adic valuation tree: `star` denotes a non-terminating node (`*`),
while `terminal val` denotes a terminating leaf with exact $p$-adic valuation `val`
(Definition 2.2, `main.tex:134-138`). -/
inductive ValuationLabel : Type
  | star : ValuationLabel
  | terminal (val : ℕ) : ValuationLabel
  deriving DecidableEq

@[simp]
theorem ValuationLabel.star_ne_terminal (m : ℕ) :
    ValuationLabel.star ≠ ValuationLabel.terminal m := by
  intro h
  cases h

@[simp]
theorem ValuationLabel.terminal_ne_star (m : ℕ) :
    ValuationLabel.terminal m ≠ ValuationLabel.star := by
  intro h
  cases h

theorem ValuationLabel.terminal_inj {m₁ m₂ : ℕ} :
    ValuationLabel.terminal m₁ = ValuationLabel.terminal m₂ ↔ m₁ = m₂ :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-- Two-variable assignment `(x, y) : Fin 2 → ℤ` for evaluating bivariate polynomials. -/
@[expose] def bivarVec (x y : ℤ) : Fin 2 → ℤ :=
  fun i => if i = 0 then x else y

@[simp]
theorem bivarVec_zero (x y : ℤ) : bivarVec x y 0 = x :=
  rfl

@[simp]
theorem bivarVec_one (x y : ℤ) : bivarVec x y 1 = y :=
  rfl

/-- Evaluate a bivariate polynomial $f \in \mathbb{Z}[X_0, X_1]$ at integer coordinates `(x, y)`. -/
@[expose] noncomputable def evalBivar (f : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ :=
  MvPolynomial.eval (bivarVec x y) f

theorem evalBivar_def (f : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    evalBivar f x y = MvPolynomial.eval (bivarVec x y) f :=
  rfl

/-- Polynomial evaluation preserves congruences modulo any integer `M`. -/
theorem evalBivar_modEq (f : MvPolynomial (Fin 2) ℤ) {M x₁ x₂ y₁ y₂ : ℤ}
    (hx : M ∣ x₁ - x₂) (hy : M ∣ y₁ - y₂) :
    M ∣ evalBivar f x₁ y₁ - evalBivar f x₂ y₂ := by
  rw [evalBivar_def, evalBivar_def]
  have hcoord : ∀ i : Fin 2, M ∣ bivarVec x₁ y₁ i - bivarVec x₂ y₂ i := by
    intro i
    fin_cases i
    · simpa using hx
    · simpa using hy
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add]
    have hrew :
        (MvPolynomial.eval (bivarVec x₁ y₁) p + MvPolynomial.eval (bivarVec x₁ y₁) q) -
          (MvPolynomial.eval (bivarVec x₂ y₂) p + MvPolynomial.eval (bivarVec x₂ y₂) q) =
        (MvPolynomial.eval (bivarVec x₁ y₁) p - MvPolynomial.eval (bivarVec x₂ y₂) p) +
          (MvPolynomial.eval (bivarVec x₁ y₁) q - MvPolynomial.eval (bivarVec x₂ y₂) q) := by ring
    rw [hrew]
    exact dvd_add hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have hrew :
        MvPolynomial.eval (bivarVec x₁ y₁) p * bivarVec x₁ y₁ i -
          MvPolynomial.eval (bivarVec x₂ y₂) p * bivarVec x₂ y₂ i =
        (MvPolynomial.eval (bivarVec x₁ y₁) p - MvPolynomial.eval (bivarVec x₂ y₂) p) *
          bivarVec x₁ y₁ i +
        MvPolynomial.eval (bivarVec x₂ y₂) p *
          (bivarVec x₁ y₁ i - bivarVec x₂ y₂ i) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hcoord i) _)

/-- A vertex at level $l$ in the $p$-adic valuation tree of $f \in \mathbb{Z}[X_0, X_1]$
(Definition 2.2, `main.tex:130-138`): a residue class $(b, c) \bmod p^l$ whose ancestor
classes at every level $1 \le r < l$ are non-terminating ($p^r \mid f(b, c)$). -/
@[ext]
structure ValuationNode (f : MvPolynomial (Fin 2) ℤ) (p l : ℕ) : Type where
  /-- Canonical representative modulo $p^l$ for the first variable. -/
  fst : Fin (p ^ l)
  /-- Canonical representative modulo $p^l$ for the second variable. -/
  snd : Fin (p ^ l)
  /-- Every strict ancestor at level $1 \le r < l$ satisfies $f(b, c) \equiv 0 \pmod{p^r}$. -/
  parent_dvd : ∀ r : ℕ, 1 ≤ r → r < l →
    (p : ℤ) ^ r ∣ evalBivar f ((fst : ℕ) : ℤ) ((snd : ℕ) : ℤ)

/-- The unique root vertex $v_0$ at level $0$ of the $p$-adic valuation tree. -/
@[expose] def ValuationNode.root (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) : ValuationNode f p 0 where
  fst := ⟨0, Nat.one_pos⟩
  snd := ⟨0, Nat.one_pos⟩
  parent_dvd := fun _ _ hr => by omega

/-- Any residue class $(i_0, j_0) \in \mathrm{Fin}\ p \times \mathrm{Fin}\ p$ defines a level-$1$
vertex in the $p$-adic valuation tree. -/
def ValuationNode.levelOne (f : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    (i₀ j₀ : Fin p) : ValuationNode f p 1 where
  fst := ⟨i₀.1, by simp⟩
  snd := ⟨j₀.1, by simp⟩
  parent_dvd := fun _ h1 hr => by omega

/-- First coordinate value of a level-$1$ vertex. -/
@[simp] theorem ValuationNode.levelOne_fst_val (f : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    (i₀ j₀ : Fin p) :
    ((ValuationNode.levelOne f p i₀ j₀).fst : ℕ) = (i₀ : ℕ) := by
  rfl

/-- Second coordinate value of a level-$1$ vertex. -/
@[simp] theorem ValuationNode.levelOne_snd_val (f : MvPolynomial (Fin 2) ℤ) (p : ℕ)
    (i₀ j₀ : Fin p) :
    ((ValuationNode.levelOne f p i₀ j₀).snd : ℕ) = (j₀ : ℕ) := by
  rfl

/-- At level $l \ge 1$, the ancestor condition for `ValuationNode f p l` is equivalent to
divisibility at level $l - 1$. -/
theorem ValuationNode.parent_dvd_pred_iff {f : MvPolynomial (Fin 2) ℤ} {p l : ℕ}
    (hl : 1 ≤ l) (b c : Fin (p ^ l)) :
    (∀ r : ℕ, 1 ≤ r → r < l → (p : ℤ) ^ r ∣ evalBivar f ((b : ℕ) : ℤ) ((c : ℕ) : ℤ)) ↔
      (p : ℤ) ^ (l - 1) ∣ evalBivar f ((b : ℕ) : ℤ) ((c : ℕ) : ℤ) := by
  constructor
  · intro h
    by_cases hl1 : l = 1
    · subst hl1
      simp
    · exact h (l - 1) (by omega) (by omega)
  · intro h r _ hrl
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h

/-- The label of a vertex `v` at level `l` in the $p$-adic valuation tree of `f`:
the root (`l = 0`) is non-terminating (`star`), while a level-$l$ vertex (`l ≥ 1`) has label
`star` if $p^l \mid f(v_1, v_2)$ and `terminal (l - 1)` otherwise (Definition 2.2). -/
@[expose] noncomputable def nodeLabel (f : MvPolynomial (Fin 2) ℤ) {p l : ℕ}
    (v : ValuationNode f p l) : ValuationLabel :=
  if l = 0 then
    .star
  else if (p : ℤ) ^ l ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) then
    .star
  else
    .terminal (l - 1)

theorem nodeLabel_def (f : MvPolynomial (Fin 2) ℤ) {p l : ℕ}
    (v : ValuationNode f p l) :
    nodeLabel f v =
      if l = 0 then .star
      else if (p : ℤ) ^ l ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) then .star
      else .terminal (l - 1) :=
  rfl

@[simp]
theorem nodeLabel_root (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :
    nodeLabel f (ValuationNode.root f p) = .star := by
  simp [nodeLabel_def]

theorem nodeLabel_eq_star_iff {f : MvPolynomial (Fin 2) ℤ} {p l : ℕ}
    (hl : 1 ≤ l) (v : ValuationNode f p l) :
    nodeLabel f v = .star ↔
      (p : ℤ) ^ l ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) := by
  have hl0 : l ≠ 0 := by omega
  rw [nodeLabel_def]
  split_ifs with h0 hdvd
  · exact absurd h0 hl0
  · exact iff_of_true rfl hdvd
  · exact iff_of_false not_false hdvd

theorem nodeLabel_eq_terminal_iff {f : MvPolynomial (Fin 2) ℤ} {p l : ℕ}
    (hl : 1 ≤ l) (v : ValuationNode f p l) :
    nodeLabel f v = .terminal (l - 1) ↔
      ¬ (p : ℤ) ^ l ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) := by
  have hl0 : l ≠ 0 := by omega
  rw [nodeLabel_def]
  split_ifs with h0 hdvd
  · exact absurd h0 hl0
  · exact iff_of_false not_false (not_not.mpr hdvd)
  · exact iff_of_true rfl hdvd

/-- A vertex at level `l ≥ 1` has label either `star` or `terminal (l - 1)`. -/
theorem nodeLabel_eq_star_or_terminal {f : MvPolynomial (Fin 2) ℤ} {p l : ℕ}
    (hl : 1 ≤ l) (v : ValuationNode f p l) :
    nodeLabel f v = .star ∨ nodeLabel f v = .terminal (l - 1) := by
  by_cases hdvd : (p : ℤ) ^ l ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ)
  · left
    exact (nodeLabel_eq_star_iff hl v).mpr hdvd
  · right
    exact (nodeLabel_eq_terminal_iff hl v).mpr hdvd

/-- If a vertex `v` at level `l ≥ 1` terminates, its $p$-adic valuation equals `l - 1`. -/
theorem ValuationNode.padicValInt_eq_of_terminal {f : MvPolynomial (Fin 2) ℤ} {p l : ℕ}
    (hp : p.Prime) (hl : 1 ≤ l) (v : ValuationNode f p l)
    (hterm : nodeLabel f v = .terminal (l - 1)) :
    padicValInt p (evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ)) = l - 1 := by
  have hndvd := (nodeLabel_eq_terminal_iff hl v).mp hterm
  have hdvd : (p : ℤ) ^ (l - 1) ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) :=
    (ValuationNode.parent_dvd_pred_iff hl v.fst v.snd).mp v.parent_dvd
  have hsucc : l - 1 + 1 = l := by omega
  apply padicValInt_eq_of_pow_dvd_of_not_pow_succ_dvd hp hdvd
  rwa [hsucc]

/-- The child vertex at level `k + 1` corresponding to digits `(i_k, j_k) ∈ Fin p × Fin p`
above a non-terminating vertex `v` at level `k` (Definition 2.2, `main.tex:136-138`). -/
@[expose] def childNode {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    (ij : Fin p × Fin p) : ValuationNode f p (k + 1) where
  fst := ⟨(v.fst : ℕ) + p ^ k * (ij.1 : ℕ), by
    have hb : (v.fst : ℕ) < p ^ k := v.fst.isLt
    have hi : (ij.1 : ℕ) + 1 ≤ p := ij.1.isLt
    calc (v.fst : ℕ) + p ^ k * (ij.1 : ℕ)
        < p ^ k + p ^ k * (ij.1 : ℕ) := by omega
      _ = p ^ k * ((ij.1 : ℕ) + 1) := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hi
      _ = p ^ (k + 1) := (pow_succ p k).symm⟩
  snd := ⟨(v.snd : ℕ) + p ^ k * (ij.2 : ℕ), by
    have hc : (v.snd : ℕ) < p ^ k := v.snd.isLt
    have hj : (ij.2 : ℕ) + 1 ≤ p := ij.2.isLt
    calc (v.snd : ℕ) + p ^ k * (ij.2 : ℕ)
        < p ^ k + p ^ k * (ij.2 : ℕ) := by omega
      _ = p ^ k * ((ij.2 : ℕ) + 1) := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hj
      _ = p ^ (k + 1) := (pow_succ p k).symm⟩
  parent_dvd := by
    rw [ValuationNode.parent_dvd_pred_iff (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      have hvdvd : (p : ℤ) ^ k ∣ evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) :=
        (nodeLabel_eq_star_iff hk1 v).mp hv
      have hdiff :
          (p : ℤ) ^ k ∣
            evalBivar f (((v.fst : ℕ) : ℤ) + (p : ℤ) ^ k * ((ij.1 : ℕ) : ℤ))
              (((v.snd : ℕ) : ℤ) + (p : ℤ) ^ k * ((ij.2 : ℕ) : ℤ)) -
            evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) := by
        apply evalBivar_modEq
        · exact ⟨((ij.1 : ℕ) : ℤ), by ring⟩
        · exact ⟨((ij.2 : ℕ) : ℤ), by ring⟩
      have hsum := dvd_add hdiff hvdvd
      simpa using hsum

@[simp]
theorem childNode_fst_val {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) (ij : Fin p × Fin p) :
    ((childNode v hv ij).fst : ℕ) = (v.fst : ℕ) + p ^ k * (ij.1 : ℕ) :=
  rfl

@[simp]
theorem childNode_snd_val {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) (ij : Fin p × Fin p) :
    ((childNode v hv ij).snd : ℕ) = (v.snd : ℕ) + p ^ k * (ij.2 : ℕ) :=
  rfl

/-- Distinct pairs `(i_k, j_k) ∈ Fin p × Fin p` produce distinct children at level `k + 1`. -/
theorem childNode_injective {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    Function.Injective (childNode v hv) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hp : 0 < p ^ k := pow_pos (Nat.pos_of_ne_zero (Fin.pos i₁).ne') k
  have h1 : (v.fst : ℕ) + p ^ k * (i₁ : ℕ) = (v.fst : ℕ) + p ^ k * (i₂ : ℕ) :=
    congrArg (fun u => (u.fst : ℕ)) h
  have h2 : (v.snd : ℕ) + p ^ k * (j₁ : ℕ) = (v.snd : ℕ) + p ^ k * (j₂ : ℕ) :=
    congrArg (fun u => (u.snd : ℕ)) h
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h1)
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h2)
  ext
  · exact hi
  · exact hj

/-- Existence of an infinite branch in the $p$-adic valuation tree of $f$ (Section 1,
`main.tex:59`). -/
@[expose] def HasInfiniteBranch (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) : Prop :=
  ∃ (x y : ℕ → Fin p), ∀ l : ℕ, 1 ≤ l →
    (p : ℤ) ^ l ∣ evalBivar f
      ((∑ r ∈ Finset.range l, (x r : ℕ) * p ^ r : ℕ) : ℤ)
      ((∑ r ∈ Finset.range l, (y r : ℕ) * p ^ r : ℕ) : ℤ)

/-- The $p$-adic valuation $\nu_p(f(x, y))$ admits a *closed-form* if its $p$-adic valuation
tree has no infinite branch (Section 1, `main.tex:59`). -/
@[expose] def HasClosedForm (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) : Prop :=
  ¬ HasInfiniteBranch f p

theorem hasClosedForm_def (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :
    HasClosedForm f p ↔ ¬ HasInfiniteBranch f p :=
  Iff.rfl

/-! ### Solution-Count Trichotomy for Linear Congruences Modulo $p$ -/

private theorem zmod_intCast_eq_zero_iff_dvd (p : ℕ) (a : ℤ) :
    (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a p

private theorem affine_card_eq_p_of_left_ne_zero {p : ℕ} [Fact p.Prime]
    (α A B : ZMod p) (hA : A ≠ 0) :
    (Finset.univ.filter (fun ij : ZMod p × ZMod p => α + A * ij.1 + B * ij.2 = 0)).card = p := by
  let g : ZMod p → ZMod p × ZMod p := fun j => (-A⁻¹ * (α + B * j), j)
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ h
    exact congrArg Prod.snd h
  have hset :
      Finset.univ.filter (fun ij : ZMod p × ZMod p => α + A * ij.1 + B * ij.2 = 0) =
        Finset.univ.image g := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨j, ?_, rfl⟩
      have hi : A * i = -(α + B * j) := by
        linear_combination h
      calc -A⁻¹ * (α + B * j) = A⁻¹ * -(α + B * j) := by ring
        _ = A⁻¹ * (A * i) := by rw [hi]
        _ = (A⁻¹ * A) * i := by ring
        _ = 1 * i := by rw [inv_mul_cancel₀ hA]
        _ = i := one_mul i
    · rintro ⟨j', rfl, rfl⟩
      calc α + A * (-A⁻¹ * (α + B * j')) + B * j'
          = α - (A * A⁻¹) * (α + B * j') + B * j' := by ring
        _ = α - 1 * (α + B * j') + B * j' := by rw [mul_inv_cancel₀ hA]
        _ = 0 := by ring
  rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ZMod.card]

private theorem affine_card_eq_p_of_right_ne_zero {p : ℕ} [Fact p.Prime]
    (α A B : ZMod p) (hB : B ≠ 0) :
    (Finset.univ.filter (fun ij : ZMod p × ZMod p => α + A * ij.1 + B * ij.2 = 0)).card = p := by
  let g : ZMod p → ZMod p × ZMod p := fun i => (i, -B⁻¹ * (α + A * i))
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    exact congrArg Prod.fst h
  have hset :
      Finset.univ.filter (fun ij : ZMod p × ZMod p => α + A * ij.1 + B * ij.2 = 0) =
        Finset.univ.image g := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨i, rfl, ?_⟩
      have hj : B * j = -(α + A * i) := by
        linear_combination h
      calc -B⁻¹ * (α + A * i) = B⁻¹ * -(α + A * i) := by ring
        _ = B⁻¹ * (B * j) := by rw [hj]
        _ = (B⁻¹ * B) * j := by ring
        _ = 1 * j := by rw [inv_mul_cancel₀ hB]
        _ = j := one_mul j
    · rintro ⟨i', rfl, rfl⟩
      calc α + A * i' + B * (-B⁻¹ * (α + A * i'))
          = α + A * i' - (B * B⁻¹) * (α + A * i') := by ring
        _ = α + A * i' - 1 * (α + A * i') := by rw [mul_inv_cancel₀ hB]
        _ = 0 := by ring
  rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ZMod.card]

private def finProdEquivZModProd (p : ℕ) [NeZero p] :
    Fin p × Fin p ≃ ZMod p × ZMod p where
  toFun ij := (((ij.1 : ℕ) : ZMod p), ((ij.2 : ℕ) : ZMod p))
  invFun uv := (⟨uv.1.val, ZMod.val_lt uv.1⟩, ⟨uv.2.val, ZMod.val_lt uv.2⟩)
  left_inv ij := by
    ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt]
  right_inv uv := by
    ext <;> simp

private theorem card_filter_not_eq_sub {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x => ¬ P x)).card =
      Fintype.card α - (Finset.univ.filter P).card := by
  classical
  have hdiff :
      Finset.univ.filter (fun x => ¬ P x) = Finset.univ \ Finset.univ.filter P := by
    ext x
    simp
  rw [hdiff, Finset.card_sdiff]
  simp

/-- Counting solutions in `Fin p × Fin p` to $\alpha + A i + B j \equiv 0 \pmod p$ for a prime `p`:
- If $p \mid A$, $p \mid B$, and $p \mid \alpha$, all $p^2$ pairs satisfy the congruence.
- If $p \mid A$, $p \mid B$, and $p \nmid \alpha$, no pair satisfies the congruence.
- If $p \nmid A$ or $p \nmid B$, exactly $p$ pairs satisfy the congruence and $p^2 - p$ do not. -/
theorem affineCongruence_trichotomy {p : ℕ} (hp : p.Prime) (α A B : ℤ) :
    (∀ ij : Fin p × Fin p, (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ)) ∨
    (∀ ij : Fin p × Fin p, ¬ (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ)) ∨
    ((Finset.univ.filter
        (fun ij : Fin p × Fin p => (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ))).card = p ∧
     (Finset.univ.filter
        (fun ij : Fin p × Fin p => ¬ (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ))).card =
        p ^ 2 - p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hA : (p : ℤ) ∣ A
  · by_cases hB : (p : ℤ) ∣ B
    · by_cases hα : (p : ℤ) ∣ α
      · left
        intro ij
        exact dvd_add (dvd_add hα (dvd_mul_of_dvd_left hA _)) (dvd_mul_of_dvd_left hB _)
      · right; left
        intro ij hsum
        have hAB : (p : ℤ) ∣ A * (ij.1 : ℤ) + B * (ij.2 : ℤ) :=
          dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)
        have hα' : (p : ℤ) ∣ α := by
          have := dvd_sub hsum hAB
          simpa using this
        exact hα hα'
    · right; right
      have hB_zmod : (B : ZMod p) ≠ 0 := by
        rwa [ne_eq, zmod_intCast_eq_zero_iff_dvd]
      let e := finProdEquivZModProd p
      have hcard_sat :
          (Finset.univ.filter
            (fun ij : Fin p × Fin p =>
              (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ))).card = p := by
        have hiff : ∀ ij : Fin p × Fin p,
            ((p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ)) ↔
              ((α : ZMod p) + (A : ZMod p) * (e ij).1 + (B : ZMod p) * (e ij).2 = 0) := by
          intro ij
          rw [← zmod_intCast_eq_zero_iff_dvd]
          push_cast
          rfl
        simp_rw [hiff]
        rw [← Finset.card_map e.toEmbedding]
        have hmap :
            (Finset.univ.filter (fun ij : Fin p × Fin p =>
              (α : ZMod p) + (A : ZMod p) * (e ij).1 + (B : ZMod p) * (e ij).2 = 0)).map
              e.toEmbedding =
            Finset.univ.filter (fun uv : ZMod p × ZMod p =>
              (α : ZMod p) + (A : ZMod p) * uv.1 + (B : ZMod p) * uv.2 = 0) := by
          ext uv
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨ij, hij, rfl⟩
            exact hij
          · intro huv
            refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
            simpa using huv
        rw [hmap]
        exact affine_card_eq_p_of_right_ne_zero (α : ZMod p) (A : ZMod p) (B : ZMod p) hB_zmod
      refine ⟨hcard_sat, ?_⟩
      rw [card_filter_not_eq_sub, hcard_sat, Fintype.card_prod, Fintype.card_fin, ← sq]
  · right; right
    have hA_zmod : (A : ZMod p) ≠ 0 := by
      rwa [ne_eq, zmod_intCast_eq_zero_iff_dvd]
    let e := finProdEquivZModProd p
    have hcard_sat :
        (Finset.univ.filter
          (fun ij : Fin p × Fin p => (p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ))).card = p := by
      have hiff : ∀ ij : Fin p × Fin p,
          ((p : ℤ) ∣ α + A * (ij.1 : ℤ) + B * (ij.2 : ℤ)) ↔
            ((α : ZMod p) + (A : ZMod p) * (e ij).1 + (B : ZMod p) * (e ij).2 = 0) := by
        intro ij
        rw [← zmod_intCast_eq_zero_iff_dvd]
        push_cast
        rfl
      simp_rw [hiff]
      rw [← Finset.card_map e.toEmbedding]
      have hmap :
          (Finset.univ.filter (fun ij : Fin p × Fin p =>
            (α : ZMod p) + (A : ZMod p) * (e ij).1 + (B : ZMod p) * (e ij).2 = 0)).map
            e.toEmbedding =
          Finset.univ.filter (fun uv : ZMod p × ZMod p =>
            (α : ZMod p) + (A : ZMod p) * uv.1 + (B : ZMod p) * uv.2 = 0) := by
        ext uv
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨ij, hij, rfl⟩
          exact hij
        · intro huv
          refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
          simpa using huv
      rw [hmap]
      exact affine_card_eq_p_of_left_ne_zero (α : ZMod p) (A : ZMod p) (B : ZMod p) hA_zmod
    refine ⟨hcard_sat, ?_⟩
    rw [card_filter_not_eq_sub, hcard_sat, Fintype.card_prod, Fintype.card_fin, ← sq]

/-! ### First-Order Taylor Expansion Modulo $p^{k+1}$ and Child Label Trichotomy -/

/-- First-order Taylor expansion modulo $p^{k+1}$ ($k \ge 1$) for any bivariate integer
polynomial $f \in \mathbb{Z}[X_0, X_1]$:
$$f(b + p^k i, c + p^k j) \equiv
  f(b, c) + p^k (\partial_0 f(b, c) \cdot i + \partial_1 f(b, c) \cdot j) \pmod{p^{k+1}}.$$ -/
theorem evalBivar_taylor_mod_pow_succ (f : MvPolynomial (Fin 2) ℤ) (b c i j : ℤ)
    {p k : ℕ} (hk : 1 ≤ k) :
    (p : ℤ) ^ (k + 1) ∣
      evalBivar f (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j) -
        (evalBivar f b c +
          (p : ℤ) ^ k *
            (evalBivar (MvPolynomial.pderiv 0 f) b c * i +
              evalBivar (MvPolynomial.pderiv 1 f) b c * j)) := by
  have hp2k : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) :=
    pow_dvd_pow (p : ℤ) (by omega)
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [evalBivar_def]
  | add g h hg hh =>
    simp only [evalBivar_def, map_add]
    have hrew :
        (MvPolynomial.eval (bivarVec (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j)) g +
          MvPolynomial.eval (bivarVec (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j)) h) -
        (MvPolynomial.eval (bivarVec b c) g + MvPolynomial.eval (bivarVec b c) h +
          (p : ℤ) ^ k *
            ((MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 0 g) +
              MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 0 h)) * i +
             (MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 1 g) +
              MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 1 h)) * j)) =
        (MvPolynomial.eval (bivarVec (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j)) g -
          (MvPolynomial.eval (bivarVec b c) g +
            (p : ℤ) ^ k *
              (MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 0 g) * i +
                MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 1 g) * j))) +
        (MvPolynomial.eval (bivarVec (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j)) h -
          (MvPolynomial.eval (bivarVec b c) h +
            (p : ℤ) ^ k *
              (MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 0 h) * i +
                MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 1 h) * j))) := by
      ring
    rw [hrew]
    exact dvd_add hg hh
  | mul_X g idx hg =>
    simp only [evalBivar_def, map_mul, MvPolynomial.eval_X, Derivation.leibniz]
    set E₁ := MvPolynomial.eval (bivarVec (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j)) g
    set E₀ := MvPolynomial.eval (bivarVec b c) g
    set D₀ := MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 0 g)
    set D₁ := MvPolynomial.eval (bivarVec b c) (MvPolynomial.pderiv 1 g)
    fin_cases idx
    · simp only [Fin.zero_eta, bivarVec_zero, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_add, map_mul, MvPolynomial.eval_X, map_zero, mul_one, mul_zero,
        smul_eq_mul]
      have hrew :
          E₁ * (b + (p : ℤ) ^ k * i) -
            (E₀ * b + (p : ℤ) ^ k * ((E₀ + b * D₀) * i + (0 + b * D₁) * j)) =
          (E₁ - (E₀ + (p : ℤ) ^ k * (D₀ * i + D₁ * j))) * (b + (p : ℤ) ^ k * i) +
            (p : ℤ) ^ (2 * k) * ((D₀ * i + D₁ * j) * i) := by
        rw [pow_mul', sq]
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left hp2k _)
    · simp only [Fin.mk_one, bivarVec_one, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_add, map_mul, MvPolynomial.eval_X, map_zero, mul_one, mul_zero,
        smul_eq_mul]
      have hrew :
          E₁ * (c + (p : ℤ) ^ k * j) -
            (E₀ * c + (p : ℤ) ^ k * ((0 + c * D₀) * i + (E₀ + c * D₁) * j)) =
          (E₁ - (E₀ + (p : ℤ) ^ k * (D₀ * i + D₁ * j))) * (c + (p : ℤ) ^ k * j) +
            (p : ℤ) ^ (2 * k) * ((D₀ * i + D₁ * j) * j) := by
        rw [pow_mul', sq]
        ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left hp2k _)

/-- Child-node star-divisibility equivalence via first-order partial derivatives at the base
residue class `(b mod p, c mod p)` for any level `k ≥ 1`. -/
theorem childNode_label_star_iff_pderiv {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (hk : 1 ≤ k) (v : ValuationNode f p k) (hv : nodeLabel f v = .star)
    {α : ℤ} (hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k)
    (ij : Fin p × Fin p) :
    nodeLabel f (childNode v hv ij) = .star ↔
      (p : ℤ) ∣
        α + evalBivar (MvPolynomial.pderiv 0 f) (((v.fst : ℕ) % p : ℕ) : ℤ)
              (((v.snd : ℕ) % p : ℕ) : ℤ) * ((ij.1 : ℕ) : ℤ) +
            evalBivar (MvPolynomial.pderiv 1 f) (((v.fst : ℕ) % p : ℕ) : ℤ)
              (((v.snd : ℕ) % p : ℕ) : ℤ) * ((ij.2 : ℕ) : ℤ) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (Fin.pos ij.1).ne'
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  rw [nodeLabel_eq_star_iff (by omega : 1 ≤ k + 1)]
  simp only [childNode_fst_val, childNode_snd_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  set b : ℤ := ((v.fst : ℕ) : ℤ)
  set c : ℤ := ((v.snd : ℕ) : ℤ)
  set i : ℤ := ((ij.1 : ℕ) : ℤ)
  set j : ℤ := ((ij.2 : ℕ) : ℤ)
  set i₀ : ℤ := (((v.fst : ℕ) % p : ℕ) : ℤ)
  set j₀ : ℤ := (((v.snd : ℕ) % p : ℕ) : ℤ)
  have htay := evalBivar_taylor_mod_pow_succ f b c i j (p := p) hk
  have hb_mod : (p : ℤ) ∣ b - i₀ := by
    refine ⟨((v.fst : ℕ) / p : ℕ), ?_⟩
    have hdivZ : ((p * ((v.fst : ℕ) / p) + (v.fst : ℕ) % p : ℕ) : ℤ) = ((v.fst : ℕ) : ℤ) :=
      congrArg Nat.cast (Nat.div_add_mod (v.fst : ℕ) p)
    push_cast at hdivZ
    change (p : ℤ) * (((v.fst : ℕ) / p : ℕ) : ℤ) + i₀ = b at hdivZ
    linarith
  have hc_mod : (p : ℤ) ∣ c - j₀ := by
    refine ⟨((v.snd : ℕ) / p : ℕ), ?_⟩
    have hdivZ : ((p * ((v.snd : ℕ) / p) + (v.snd : ℕ) % p : ℕ) : ℤ) = ((v.snd : ℕ) : ℤ) :=
      congrArg Nat.cast (Nat.div_add_mod (v.snd : ℕ) p)
    push_cast at hdivZ
    change (p : ℤ) * (((v.snd : ℕ) / p : ℕ) : ℤ) + j₀ = c at hdivZ
    linarith
  have hD₀ :
      (p : ℤ) ∣
        evalBivar (MvPolynomial.pderiv 0 f) b c - evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ :=
    evalBivar_modEq _ hb_mod hc_mod
  have hD₁ :
      (p : ℤ) ∣
        evalBivar (MvPolynomial.pderiv 1 f) b c - evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ :=
    evalBivar_modEq _ hb_mod hc_mod
  have hcong :
      (p : ℤ) ^ (k + 1) ∣
        evalBivar f (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j) -
          (p : ℤ) ^ k *
            (α + evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ * i +
              evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ * j) := by
    have h1 :
        (p : ℤ) ^ (k + 1) ∣
          (p : ℤ) ^ k *
            ((evalBivar (MvPolynomial.pderiv 0 f) b c -
              evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀) * i +
             (evalBivar (MvPolynomial.pderiv 1 f) b c -
              evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀) * j) := by
      rw [pow_succ]
      exact mul_dvd_mul_left ((p : ℤ) ^ k)
        (dvd_add (dvd_mul_of_dvd_left hD₀ i) (dvd_mul_of_dvd_left hD₁ j))
    have hsum := dvd_add htay h1
    have hrew :
        (evalBivar f (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j) -
          (evalBivar f b c +
            (p : ℤ) ^ k *
              (evalBivar (MvPolynomial.pderiv 0 f) b c * i +
                evalBivar (MvPolynomial.pderiv 1 f) b c * j))) +
        (p : ℤ) ^ k *
          ((evalBivar (MvPolynomial.pderiv 0 f) b c -
            evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀) * i +
           (evalBivar (MvPolynomial.pderiv 1 f) b c -
            evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀) * j) =
        evalBivar f (b + (p : ℤ) ^ k * i) (c + (p : ℤ) ^ k * j) -
          (p : ℤ) ^ k *
            (α + evalBivar (MvPolynomial.pderiv 0 f) i₀ j₀ * i +
              evalBivar (MvPolynomial.pderiv 1 f) i₀ j₀ * j) := by
      rw [hα]
      ring
    rwa [hrew] at hsum
  rw [dvd_iff_dvd_of_dvd_sub hcong, pow_succ, mul_dvd_mul_iff_left hpk_ne]

/-- Universal child-label trichotomy at level `k + 1` (`k ≥ 1`) for any non-terminating
level-`k` vertex `v` in the $p$-adic valuation tree of any bivariate integer polynomial `f`. -/
theorem childNode_label_trichotomy_of_pderiv {f : MvPolynomial (Fin 2) ℤ} {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (v : ValuationNode f p k) (hv : nodeLabel f v = .star) :
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .star) ∨
    (∀ ij : Fin p × Fin p, nodeLabel f (childNode v hv ij) = .terminal k) ∨
    ((Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .star)).card = p ∧
     (Finset.univ.filter (fun ij : Fin p × Fin p =>
        nodeLabel f (childNode v hv ij) = .terminal k)).card = p ^ 2 - p) := by
  obtain ⟨α, hα0⟩ := (nodeLabel_eq_star_iff hk v).mp hv
  have hα : evalBivar f ((v.fst : ℕ) : ℤ) ((v.snd : ℕ) : ℤ) = α * (p : ℤ) ^ k := by
    linarith [mul_comm ((p : ℤ) ^ k) α]
  set A := evalBivar (MvPolynomial.pderiv 0 f)
    (((v.fst : ℕ) % p : ℕ) : ℤ) (((v.snd : ℕ) % p : ℕ) : ℤ)
  set B := evalBivar (MvPolynomial.pderiv 1 f)
    (((v.fst : ℕ) % p : ℕ) : ℤ) (((v.snd : ℕ) % p : ℕ) : ℤ)
  have hiff_star : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .star ↔
        (p : ℤ) ∣ α + A * ((ij.1 : ℕ) : ℤ) + B * ((ij.2 : ℕ) : ℤ) :=
    fun ij => childNode_label_star_iff_pderiv hk v hv hα ij
  have hiff_term : ∀ ij : Fin p × Fin p,
      nodeLabel f (childNode v hv ij) = .terminal k ↔
        ¬ (p : ℤ) ∣ α + A * ((ij.1 : ℕ) : ℤ) + B * ((ij.2 : ℕ) : ℤ) := by
    intro ij
    have h1 := nodeLabel_eq_terminal_iff (by omega : 1 ≤ k + 1) (childNode v hv ij)
    have h2 := nodeLabel_eq_star_iff (by omega : 1 ≤ k + 1) (childNode v hv ij)
    rw [Nat.add_sub_cancel] at h1
    rw [h1, ← h2, hiff_star ij]
  rcases affineCongruence_trichotomy hp α A B with hall | hnone | ⟨hsat, hnsat⟩
  · left
    intro ij
    exact (hiff_star ij).mpr (hall ij)
  · right; left
    intro ij
    exact (hiff_term ij).mpr (hnone ij)
  · right; right
    constructor
    · convert hsat using 2
      ext ij
      simp [hiff_star ij]
    · convert hnsat using 2
      ext ij
      simp [hiff_term ij]

end Papers.arxiv_2407_07103
