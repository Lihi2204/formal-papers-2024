module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Low-Degree Polynomial PRGs (`arXiv:2402.11915`)

This module defines the fundamental objects from *Optimal Pseudorandom Generators for Low-Degree
Polynomials Over Moderately Large Fields* (`arXiv:2402.11915`, Dwivedi–Guo–Volk):

* Pseudorandom generators (`IsPolyPRG`, `IsPrimeDegPolyPRG`) and hitting set generators
  (`IsPolyHSG`) for low-degree multivariate polynomials over fields, together with base-2 seed
  length (`seedLength`) (`def:PRG`, `def:HSG`, `main.tex:184-206`).
* Polynomial decomposability and indecomposability (`IsDecomposable`, `IsIndecomposable`)
  (`main.tex:230-233`).
* Distinguished-variable representation (`finLastEquiv`, `evalZeroY`), Lecerf's Hypothesis (H)
  (`SatisfiesHypH`, `defn:hypH`, `main.tex:303-309`), and shear automorphisms (`shearAut`,
  `main.tex:313-316`).
* Plane/line restriction (`restrictLine`), Bertinian good and bad points (`IsBertinianGood`,
  `IsBertinianBad`, `main.tex:491-494`), and covering numbers `N(d, D, K)` and `N*(d, D, F)`
  (`bertinianBadCoverNum`, `bertinianBadCoverNumStar`, `defn:N`, `main.tex:524-542`).
* The main PRG construction from an HSG (`prgOfHSG`, `construction:prg`, `main.tex:578-589`).
-/

public section

namespace Papers.arxiv_2402_11915

open scoped Cslib.Probability.PMF

/-! ### 1. Seed Length, PRGs, and HSGs -/

/-- Base-2 seed length $\log_2 |S|$ of a generator with finite seed space `S`
(`def:PRG`, `def:HSG`, `main.tex:167,194,205`). -/
@[expose] noncomputable def seedLength (S : Type*) [Fintype S] : ℝ :=
  Real.logb 2 (Fintype.card S : ℝ)

/-- Formula expressing `seedLength S` as the base-2 logarithm of `Fintype.card S`. -/
theorem seedLength_eq_logb (S : Type*) [Fintype S] :
    seedLength S = Real.logb 2 (Fintype.card S : ℝ) := rfl

/-- Seed length of a product seed space is the sum of the component seed lengths. -/
theorem seedLength_prod (S T : Type*) [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] :
    seedLength (S × T) = seedLength S + seedLength T := by
  unfold seedLength
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A map $G : S \to \mathbb{F}_q^n$ from a nonempty finite set $S$ is an $\varepsilon$-PRG for
$n$-variate polynomials of total degree at most $d$ over $\mathbb{F}_q$ if for every such
polynomial $f$, the output distributions $f(G(\mathbf{U}_S))$ and $f(\mathbf{U}_{\mathbb{F}_q^n})$
have statistical distance at most $\varepsilon$ (`def:PRG`, `main.tex:184-195`). -/
@[expose] def IsPolyPRG {F : Type*} [Field F] [Fintype F] {S : Type*} [Fintype S] [Nonempty S]
    (n d : ℕ) (ε : ℝ) (G : S → (Fin n → F)) : Prop :=
  ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
    dist (((Cslib.Probability.PMF.uniformOfFintype S).map G).map (fun x ↦ MvPolynomial.eval x f))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map (fun x ↦ MvPolynomial.eval x f)) ≤
      ε

/-- Explicit half-$L^1$ sum characterization of `IsPolyPRG`, matching the displayed statistical
distance formula in `def:PRG` (`main.tex:188-192`). -/
theorem isPolyPRG_iff_sum_abs {F : Type*} [Field F] [Fintype F]
    {S : Type*} [Fintype S] [Nonempty S] (n d : ℕ) (ε : ℝ) (G : S → (Fin n → F)) :
    IsPolyPRG n d ε G ↔
      ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
        (1 / 2 : ℝ) * ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| ≤
          ε := by
  constructor <;> intro h f hf <;> specialize h f hf
  · rw [Cslib.Probability.PMF.dist_eq] at h
    have hcomm :
        ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| =
        ∑ a : F,
          |((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| :=
      Finset.sum_congr rfl fun a _ ↦ abs_sub_comm _ _
    rw [hcomm]
    linarith
  · rw [Cslib.Probability.PMF.dist_eq]
    have hcomm :
        ∑ a : F,
          |((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| =
        ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| :=
      Finset.sum_congr rfl fun a _ ↦ abs_sub_comm _ _
    rw [hcomm]
    linarith

/-- A map $G : S \to \mathbb{F}_q^n$ is an $\varepsilon$-PRG for $n$-variate polynomials of prime
degree at most $d$ over $\mathbb{F}_q$ (`thm:prime-degree-intro`, `thm:prime-degree`,
`main.tex:128-130,670-674`). -/
@[expose] def IsPrimeDegPolyPRG {F : Type*} [Field F] [Fintype F] {S : Type*} [Fintype S]
    [Nonempty S] (n d : ℕ) (ε : ℝ) (G : S → (Fin n → F)) : Prop :=
  ∀ f : MvPolynomial (Fin n) F, f.totalDegree.Prime → f.totalDegree ≤ d →
    dist (((Cslib.Probability.PMF.uniformOfFintype S).map G).map (fun x ↦ MvPolynomial.eval x f))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map (fun x ↦ MvPolynomial.eval x f)) ≤
      ε

/-- A map $H : S \to \mathbb{F}^n$ from a nonempty finite set $S$ is a hitting set generator (HSG)
with density $1 - \delta$ for $n$-variate polynomials of degree at most $d$ over $\mathbb{F}$ if
every nonzero polynomial of total degree at most $d$ vanishes on at most a $\delta$-fraction of
$S$ (`def:HSG`, `main.tex:199-206`). -/
@[expose] def IsPolyHSG {F : Type*} [CommSemiring F] {S : Type*} [Fintype S]
    (n d : ℕ) (δ : ℝ) (H : S → (Fin n → F)) : Prop :=
  ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → f.totalDegree ≤ d →
    (Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} : ℝ) / (Fintype.card S : ℝ) ≤ δ

/-- Monotonicity of `IsPolyHSG` in the degree bound and error parameter. -/
theorem IsPolyHSG.mono {F : Type*} [CommSemiring F] {S : Type*} [Fintype S]
    {n d₁ d₂ : ℕ} {δ₁ δ₂ : ℝ} {H : S → (Fin n → F)} (hH : IsPolyHSG n d₂ δ₁ H)
    (hd : d₁ ≤ d₂) (hδ : δ₁ ≤ δ₂) : IsPolyHSG n d₁ δ₂ H :=
  fun f hf hdeg ↦ (hH f hf (hdeg.trans hd)).trans hδ

/-- Finset cardinality form of the HSG vanishing probability bound. -/
theorem IsPolyHSG.card_filter_div_le {F : Type*} [CommSemiring F] [DecidableEq F]
    {S : Type*} [Fintype S] {n d : ℕ} {δ : ℝ} {H : S → (Fin n → F)}
    (hH : IsPolyHSG n d δ H) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (hdeg : f.totalDegree ≤ d) :
    ((Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
      (Fintype.card S : ℝ) ≤ δ := by
  have hcard :
      Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} =
        (Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [← hcard]
  exact hH f hf hdeg

/-- An HSG over `F` is equivalently characterized by the finset filter vanishing fraction. -/
theorem isPolyHSG_iff_card_filter {F : Type*} [CommSemiring F] [DecidableEq F]
    {S : Type*} [Fintype S] (n d : ℕ) (δ : ℝ) (H : S → (Fin n → F)) :
    IsPolyHSG n d δ H ↔
      ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → f.totalDegree ≤ d →
        ((Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
          (Fintype.card S : ℝ) ≤ δ := by
  refine ⟨fun h _ hf hdeg ↦ h.card_filter_div_le hf hdeg, fun h f hf hdeg ↦ ?_⟩
  have hcard :
      Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} =
        (Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [hcard]
  exact h f hf hdeg

/-! ### 2. Indecomposability of Multivariate Polynomials -/

/-- A multivariate polynomial $f \in \mathbb{F}[\mathbf{x}]$ is *decomposable* over $\mathbb{F}$ if
there exist $h \in \mathbb{F}[\mathbf{x}]$ and a univariate polynomial $g \in \mathbb{F}[y]$ with
$\deg(g) \ge 2$ such that $f = g(h)$ (`Definition (Indecomposability)`, `main.tex:230-233`). -/
@[expose] def IsDecomposable {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  ∃ (h : MvPolynomial σ F) (g : Polynomial F), 2 ≤ g.natDegree ∧ f = Polynomial.aeval h g

/-- A multivariate polynomial $f \in \mathbb{F}[\mathbf{x}]$ is *indecomposable* over $\mathbb{F}$
if it is non-constant ($\deg(f) \ge 1$) and not decomposable over $\mathbb{F}$
(`Definition (Indecomposability)`, `main.tex:230-233`). -/
@[expose] def IsIndecomposable {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  1 ≤ f.totalDegree ∧ ¬ IsDecomposable f

/-- Characterization of `IsIndecomposable f` as positive total degree and non-decomposability. -/
theorem isIndecomposable_iff {σ F : Type*} [CommSemiring F] {f : MvPolynomial σ F} :
    IsIndecomposable f ↔ 1 ≤ f.totalDegree ∧ ¬ IsDecomposable f := Iff.rfl

/-- Every indecomposable polynomial is nonzero. -/
theorem IsIndecomposable.ne_zero {σ F : Type*} [CommSemiring F] {f : MvPolynomial σ F}
    (hf : IsIndecomposable f) : f ≠ 0 := by
  intro h0
  have := hf.1
  simp [h0] at this

/-- An `F`-algebra automorphism of `MvPolynomial σ F` preserves decomposability. -/
theorem isDecomposable_algEquiv_iff {σ F : Type*} [CommSemiring F]
    (e : MvPolynomial σ F ≃ₐ[F] MvPolynomial σ F) (f : MvPolynomial σ F) :
    IsDecomposable (e f) ↔ IsDecomposable f := by
  constructor
  · rintro ⟨h, g, hg, heq⟩
    refine ⟨e.symm h, g, hg, ?_⟩
    have h1 := congr_arg e.symm heq
    simp only [AlgEquiv.symm_apply_apply] at h1
    rw [h1, ← Polynomial.aeval_algHom_apply]
  · rintro ⟨h, g, hg, rfl⟩
    refine ⟨e h, g, hg, ?_⟩
    rw [← Polynomial.aeval_algHom_apply]

/-! ### 3. Distinguished Variable $y$, Hypothesis (H), and Shear Automorphisms -/

/-- Reindexing `MvPolynomial (Fin (n + 1)) R` as a univariate polynomial in the last variable
$y = X_{\text{last}}$ over `MvPolynomial (Fin n) R`, where $x_i = X_{\text{castSucc } i}$. -/
@[expose] noncomputable def finLastEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finRotate (n + 1))).trans (MvPolynomial.finSuccEquiv R n)

@[simp]
theorem finLastEquiv_X_last (R : Type*) [CommSemiring R] (n : ℕ) :
    finLastEquiv R n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [finLastEquiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
theorem finLastEquiv_X_castSucc (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin n) :
    finLastEquiv R n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [finLastEquiv, MvPolynomial.finSuccEquiv_X_succ]

/-- The $y$-degree `degreeOf (Fin.last n) f` equals the univariate `natDegree` of
`finLastEquiv R n f`. -/
theorem natDegree_finLastEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    (finLastEquiv R n f).natDegree = MvPolynomial.degreeOf (Fin.last n) f := by
  classical
  simp only [finLastEquiv, AlgEquiv.trans_apply, MvPolynomial.natDegree_finSuccEquiv,
    MvPolynomial.renameEquiv_apply]
  have h0 : (0 : Fin (n + 1)) = finRotate (n + 1) (Fin.last n) := by simp
  rw [h0, MvPolynomial.degreeOf_rename_of_injective (finRotate (n + 1)).injective]

/-- Evaluation at `Fin.snoc a y` factors through `finLastEquiv`. -/
theorem eval_snoc_eq_eval_map_finLastEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (y : R) (f : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.snoc a y) f =
      Polynomial.eval y (Polynomial.map (MvPolynomial.eval a) (finLastEquiv R n f)) := by
  have hcomp : Fin.snoc a y = (Fin.cons y a) ∘ (finRotate (n + 1)) := by
    ext j
    exact congr_fun (Fin.snoc_eq_cons_rotate a y) j
  rw [hcomp, ← MvPolynomial.eval_rename, MvPolynomial.eval_eq_eval_mv_eval']
  rfl

/-- Total degree bound on the `y^i`-coefficient of `finLastEquiv R n f`. -/
theorem totalDegree_coeff_finLastEquiv_add_le {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (i : ℕ) (hi : (finLastEquiv R n f).coeff i ≠ 0) :
    ((finLastEquiv R n f).coeff i).totalDegree + i ≤ f.totalDegree := by
  have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le
    (MvPolynomial.rename (finRotate (n + 1)) f) i hi
  have hdeg : (MvPolynomial.rename (finRotate (n + 1)) f).totalDegree = f.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.totalDegree_rename_le _ _
    · have h2 := MvPolynomial.totalDegree_rename_le (finRotate (n + 1)).symm
        (MvPolynomial.rename (finRotate (n + 1)) f)
      simpa [MvPolynomial.rename_rename] using h2
  simpa [finLastEquiv, hdeg] using h

/-- The specialization $f(\mathbf{0}, y) \in R[y]$ of $f \in R[\mathbf{x}, y]$ at
$\mathbf{x} = \mathbf{0}$. -/
@[expose] noncomputable def evalZeroY {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  Polynomial.map (MvPolynomial.eval (0 : Fin n → R)) (finLastEquiv R n f)

/-- `evalZeroY f` is obtained by specializing `finLastEquiv R n f` at `0 : Fin n → R`. -/
theorem evalZeroY_eq_map_finLastEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    evalZeroY f = Polynomial.map (MvPolynomial.eval (0 : Fin n → R)) (finLastEquiv R n f) := rfl

/-- Evaluating `evalZeroY f` at `y` gives `f(0, ..., 0, y)`. -/
theorem eval_evalZeroY {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (y : R) :
    (evalZeroY f).eval y = MvPolynomial.eval (Fin.snoc (0 : Fin n → R) y) f :=
  (eval_snoc_eq_eval_map_finLastEquiv 0 y f).symm

/-- Lecerf's Hypothesis (H) for a polynomial $f \in \mathbb{F}[\mathbf{x}, y]$:
1. $f$ is non-constant, monic in $y$, and $\deg_y(f) = \deg(f)$,
2. $\mathrm{Res}(f(\mathbf{0}, y), \partial_y f(\mathbf{0}, y)) \neq 0$
(`defn:hypH`, `main.tex:303-309`). -/
structure SatisfiesHypH {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) F) : Prop where
  /-- $f$ is non-constant ($\deg(f) \ge 1$). -/
  one_le_totalDegree : 1 ≤ f.totalDegree
  /-- $f$ is monic in $y$. -/
  monic_y : (finLastEquiv F n f).Monic
  /-- $\deg_y(f) = \deg(f)$. -/
  degreeOf_y_eq_totalDegree : MvPolynomial.degreeOf (Fin.last n) f = f.totalDegree
  /-- $\mathrm{Res}(f(\mathbf{0}, y), \partial_y f(\mathbf{0}, y)) \neq 0$. -/
  resultant_ne_zero :
    Polynomial.resultant (evalZeroY f) (Polynomial.derivative (evalZeroY f)) ≠ 0

/-- For `a = (a₁, ..., aₙ) ∈ Fⁿ`, the `F`-algebra automorphism `s_a` of `F[x, y]` fixing `y`
and sending `xᵢ ↦ xᵢ + aᵢ y` (`main.tex:313-316`). -/
noncomputable def shearAut {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦
      MvPolynomial.X i.castSucc + MvPolynomial.C (a i) * MvPolynomial.X (Fin.last n))
      (MvPolynomial.X (Fin.last n))))
    (MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦
      MvPolynomial.X i.castSucc + MvPolynomial.C (-a i) * MvPolynomial.X (Fin.last n))
      (MvPolynomial.X (Fin.last n))))
    (by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Fin.snoc_castSucc, map_add, map_mul, MvPolynomial.aeval_C, Fin.snoc_last,
          MvPolynomial.algebraMap_eq]
        rw [add_assoc, ← add_mul, ← map_add, add_neg_cancel, map_zero, zero_mul, add_zero])
    (by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Fin.snoc_castSucc, map_add, map_mul, MvPolynomial.aeval_C, Fin.snoc_last,
          MvPolynomial.algebraMap_eq]
        rw [add_assoc, ← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul, add_zero])

@[simp]
theorem shearAut_X_last {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    shearAut a (MvPolynomial.X (Fin.last n)) = MvPolynomial.X (Fin.last n) := by
  simp [shearAut]

@[simp]
theorem shearAut_X_castSucc {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (i : Fin n) :
    shearAut a (MvPolynomial.X i.castSucc) =
      MvPolynomial.X i.castSucc + MvPolynomial.C (a i) * MvPolynomial.X (Fin.last n) := by
  simp [shearAut]

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_C_mul_le' {σ R : Type*} [CommSemiring R] (c : R)
    (p : MvPolynomial σ R) : (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem totalDegree_aeval_le_of_le_one {σ τ R : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  refine (totalDegree_C_mul_le' _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hle : ∑ i ∈ s.support, (g i ^ s i).totalDegree ≤ s.sum fun _ e ↦ e := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (g i ^ s i).totalDegree ≤ s i * (g i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ (hg i)
      _ = s i := mul_one _
  exact hle.trans (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs)

@[simp]
theorem shearAut_symm {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    (shearAut a).symm = shearAut (-a) := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [shearAut]

/-- `shearAut a` preserves `totalDegree`. -/
theorem totalDegree_shearAut {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    (shearAut a f).totalDegree = f.totalDegree := by
  have hle : ∀ (b : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R),
      (shearAut b p).totalDegree ≤ p.totalDegree := by
    intro b p
    refine totalDegree_aeval_le_of_le_one _ (fun j ↦ ?_) p
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using totalDegree_X_le_one (R := R) (Fin.last n)
    · simp only [Fin.snoc_castSucc]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact totalDegree_X_le_one _
      · exact (totalDegree_C_mul_le' _ _).trans (totalDegree_X_le_one _)
  refine le_antisymm (hle a f) ?_
  have h2 := hle (-a) (shearAut a f)
  rwa [← shearAut_symm, AlgEquiv.symm_apply_apply] at h2

/-- `shearAut a` preserves indecomposability. -/
theorem isIndecomposable_shearAut_iff {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (f : MvPolynomial (Fin (n + 1)) F) :
    IsIndecomposable (shearAut a f) ↔ IsIndecomposable f := by
  simp only [IsIndecomposable, totalDegree_shearAut, isDecomposable_algEquiv_iff]

/-- Evaluation of `shearAut a f` at `(x, y)` equals evaluation of `f` at `(x + y • a, y)`. -/
theorem eval_shearAut {R : Type*} [CommRing R] {n : ℕ} (a x : Fin n → R) (y : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.snoc x y) (shearAut a f) =
      MvPolynomial.eval (Fin.snoc (fun i ↦ x i + a i * y) y) f := by
  change MvPolynomial.aeval (Fin.snoc x y) (MvPolynomial.aeval _ f) =
    MvPolynomial.aeval (Fin.snoc (fun i ↦ x i + a i * y) y) f
  rw [← AlgHom.comp_apply]
  congr 1
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-! ### 4. Line Restriction, Bertinian Good/Bad Points, and Covering Numbers -/

/-- The bivariate restriction $f_{\mathbf{a}}(x, y) = f(a_1 x, \dots, a_n x, y) \in R[x, y]$
of $f \in R[x_1, \dots, x_n, y]$ at $\mathbf{a} \in R^n$, with $x = X_0$ and $y = X_1$
(`main.tex:479,492`). -/
noncomputable def restrictLine {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.C (a i) * MvPolynomial.X 0)
    (MvPolynomial.X 1))

@[simp]
theorem restrictLine_X_last {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) :
    restrictLine a (MvPolynomial.X (Fin.last n)) = MvPolynomial.X 1 := by
  simp [restrictLine]

@[simp]
theorem restrictLine_X_castSucc {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (i : Fin n) :
    restrictLine a (MvPolynomial.X i.castSucc) = MvPolynomial.C (a i) * MvPolynomial.X 0 := by
  simp [restrictLine]

/-- Evaluating `restrictLine a f` at `(u, v)` gives `f(a₁ u, ..., aₙ u, v)`. -/
theorem eval_restrictLine {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (u v : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval ![u, v] (restrictLine a f) =
      MvPolynomial.eval (Fin.snoc (fun i ↦ a i * u) v) f := by
  change MvPolynomial.aeval ![u, v] (MvPolynomial.aeval _ f) =
    MvPolynomial.aeval (Fin.snoc (fun i ↦ a i * u) v) f
  rw [← AlgHom.comp_apply]
  congr 1
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- `restrictLine a` does not increase `totalDegree`. -/
theorem totalDegree_restrictLine_le {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    (restrictLine a f).totalDegree ≤ f.totalDegree := by
  refine totalDegree_aeval_le_of_le_one _ (fun j ↦ ?_) f
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa using totalDegree_X_le_one (R := R) (1 : Fin 2)
  · simp only [Fin.snoc_castSucc]
    exact (totalDegree_C_mul_le' _ _).trans (totalDegree_X_le_one _)

/-- A point $\mathbf{a} \in \mathbb{K}^n$ is a *Bertinian good point* for
$f \in \mathbb{K}[\mathbf{x}, y]$ if for every irreducible factor $\tilde{f}$ of $f$ over
$\mathbb{K}$, the restriction $\tilde{f}_{\mathbf{a}}(x, y) = \tilde{f}(a_1 x, \dots, a_n x, y)$
is also irreducible over $\mathbb{K}$ (`Definition (Bertinian good/bad points)`,
`main.tex:491-494`). -/
@[expose] def IsBertinianGood {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (a : Fin n → K) : Prop :=
  ∀ ftilde : MvPolynomial (Fin (n + 1)) K,
    Irreducible ftilde → ftilde ∣ f → Irreducible (restrictLine a ftilde)

/-- A point $\mathbf{a} \in \mathbb{K}^n$ is a *Bertinian bad point* for $f$ if it is not a
Bertinian good point for $f$ (`main.tex:493-494`). -/
@[expose] def IsBertinianBad {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (a : Fin n → K) : Prop :=
  ¬ IsBertinianGood f a

/-- `a` is Bertinian bad for `f` iff `a` is not Bertinian good for `f`. -/
theorem isBertinianBad_iff {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} {a : Fin n → K} :
    IsBertinianBad f a ↔ ¬ IsBertinianGood f a := Iff.rfl

/-- For an irreducible polynomial `f`, `a` is Bertinian good iff `restrictLine a f` is
irreducible. -/
theorem isBertinianGood_iff_of_irreducible {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : Irreducible f) (a : Fin n → K) :
    IsBertinianGood f a ↔ Irreducible (restrictLine a f) := by
  constructor
  · intro h
    exact h f hf dvd_rfl
  · intro hirr g hg hgdvd
    obtain ⟨u, hu⟩ := (hg.associated_of_dvd hf hgdvd).symm
    have heq :
        restrictLine a g = restrictLine a f * restrictLine a (u : MvPolynomial (Fin (n + 1)) K) :=
      by rw [← map_mul, hu]
    rw [heq]
    exact (associated_mul_unit_right (restrictLine a f) _
      (u.isUnit.map (restrictLine a))).irreducible hirr

/-- Canonical embedding of `F` into `AlgebraicClosure (RatFunc F)`. -/
@[expose] noncomputable def toRatFuncAlgClosure (F : Type*) [Field F] :
    F →+* AlgebraicClosure (RatFunc F) :=
  (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).comp (algebraMap F (RatFunc F))

/-- `toRatFuncAlgClosure F` factors through `RatFunc F`. -/
theorem toRatFuncAlgClosure_eq_comp (F : Type*) [Field F] :
    toRatFuncAlgClosure F =
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).comp (algebraMap F (RatFunc F)) :=
  rfl

/-- Evaluation formula for `toRatFuncAlgClosure F`. -/
theorem toRatFuncAlgClosure_apply {F : Type*} [Field F] (c : F) :
    toRatFuncAlgClosure F c =
      algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) (algebraMap F (RatFunc F) c) := rfl

/-- Chosen embedding of `AlgebraicClosure F` into `AlgebraicClosure (RatFunc F)` extending
`toRatFuncAlgClosure F`. -/
@[expose] noncomputable def algClosureToRatFuncAlgClosure (F : Type*) [Field F] :
    AlgebraicClosure F →+* AlgebraicClosure (RatFunc F) :=
  let _ : Algebra F (AlgebraicClosure (RatFunc F)) := (toRatFuncAlgClosure F).toAlgebra
  (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F)
    (M := AlgebraicClosure (RatFunc F))).toRingHom

/-- `algClosureToRatFuncAlgClosure F` extends `toRatFuncAlgClosure F`. -/
theorem algClosureToRatFuncAlgClosure_comp_algebraMap (F : Type*) [Field F] :
    (algClosureToRatFuncAlgClosure F).comp (algebraMap F (AlgebraicClosure F)) =
      toRatFuncAlgClosure F := by
  ext c
  let _ : Algebra F (AlgebraicClosure (RatFunc F)) := (toRatFuncAlgClosure F).toAlgebra
  exact AlgHom.commutes (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F)
    (M := AlgebraicClosure (RatFunc F))) c

/-- The polynomial $f - t \in \overline{\mathbb{F}(t)}[\mathbf{x}]$ associated to
$f \in \mathbb{F}[\mathbf{x}]$, where $t = \mathrm{RatFunc.X}$. -/
@[expose] noncomputable def subTransc {σ F : Type*} [Field F] (f : MvPolynomial σ F) :
    MvPolynomial σ (AlgebraicClosure (RatFunc F)) :=
  MvPolynomial.map (toRatFuncAlgClosure F) f -
    MvPolynomial.C (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)

/-- Explicit formula for `subTransc f` as the base change of `f` minus the transcendental `t`. -/
theorem subTransc_eq_map_sub_C {σ F : Type*} [Field F] (f : MvPolynomial σ F) :
    subTransc f = MvPolynomial.map (toRatFuncAlgClosure F) f -
      MvPolynomial.C (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) := rfl

/-- The covering number $N(d, D, \mathbb{K}) \in \mathbb{N}_\infty$: the smallest $N \in \mathbb{N}$
such that for every $n$ and every irreducible $f \in \mathbb{K}[x_1, \dots, x_n, y]$ of degree at
most $d$ satisfying Hypothesis (H), there exist $N$ nonzero polynomials in $\mathbb{K}[\mathbf{z}]$
of degree at most $D$ whose zero loci cover all Bertinian bad points for $f$ in $\mathbb{K}^n$
(`defn:N`, `main.tex:524-531`). -/
@[expose] noncomputable def bertinianBadCoverNum (d D : ℕ) (K : Type*) [Field K] : ENat :=
  sInf {N : ENat | ∃ m : ℕ, N = (m : ENat) ∧
    ∀ (n : ℕ) (f : MvPolynomial (Fin (n + 1)) K),
      Irreducible f → f.totalDegree ≤ d → SatisfiesHypH f →
        ∃ Q : Fin m → MvPolynomial (Fin n) K,
          (∀ i, Q i ≠ 0 ∧ (Q i).totalDegree ≤ D) ∧
          ∀ a : Fin n → K, IsBertinianBad f a → ∃ i, MvPolynomial.eval a (Q i) = 0}

/-- Upper bound criterion for `bertinianBadCoverNum d D K` from a uniform `m`-polynomial cover. -/
theorem bertinianBadCoverNum_le_of_cover {d D m : ℕ} {K : Type*} [Field K]
    (h : ∀ (n : ℕ) (f : MvPolynomial (Fin (n + 1)) K),
      Irreducible f → f.totalDegree ≤ d → SatisfiesHypH f →
        ∃ Q : Fin m → MvPolynomial (Fin n) K,
          (∀ i, Q i ≠ 0 ∧ (Q i).totalDegree ≤ D) ∧
          ∀ a : Fin n → K, IsBertinianBad f a → ∃ i, MvPolynomial.eval a (Q i) = 0) :
    bertinianBadCoverNum d D K ≤ (m : ENat) :=
  sInf_le ⟨m, rfl, h⟩

/-- The specialized covering number $N^*(d, D, \mathbb{F}) \in \mathbb{N}_\infty$ for polynomials
of the form $f - t$ over $\overline{\mathbb{F}(t)}$ with bad points in $\overline{\mathbb{F}}^n$
(`main.tex:535-542`). -/
@[expose] noncomputable def bertinianBadCoverNumStar (d D : ℕ) (F : Type*) [Field F] : ENat :=
  sInf {N : ENat | ∃ m : ℕ, N = (m : ENat) ∧
    ∀ (n : ℕ) (f : MvPolynomial (Fin (n + 1)) F),
      f.totalDegree ≤ d → Irreducible (subTransc f) → SatisfiesHypH (subTransc f) →
        ∃ Q : Fin m → MvPolynomial (Fin n) (AlgebraicClosure (RatFunc F)),
          (∀ i, Q i ≠ 0 ∧ (Q i).totalDegree ≤ D) ∧
          ∀ a : Fin n → AlgebraicClosure F,
            IsBertinianBad (subTransc f) (fun j ↦ algClosureToRatFuncAlgClosure F (a j)) →
              ∃ i, MvPolynomial.eval (fun j ↦ algClosureToRatFuncAlgClosure F (a j)) (Q i) = 0}

/-- $N^*(d, D, \mathbb{F}) \le N(d, D, \overline{\mathbb{F}(t)})$ directly from the definitions
(`main.tex:559`). -/
theorem bertinianBadCoverNumStar_le_bertinianBadCoverNum (d D : ℕ) (F : Type*) [Field F] :
    bertinianBadCoverNumStar d D F ≤ bertinianBadCoverNum d D (AlgebraicClosure (RatFunc F)) := by
  unfold bertinianBadCoverNumStar bertinianBadCoverNum
  refine le_sInf fun N hN ↦ sInf_le ?_
  rcases hN with ⟨m, rfl, hm⟩
  refine ⟨m, rfl, fun n f hdeg hirr hH ↦ ?_⟩
  have hmap : (MvPolynomial.map (toRatFuncAlgClosure F) f).totalDegree ≤ f.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset (toRatFuncAlgClosure F) f)
  have hsubdeg : (subTransc f).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (hmap.trans hdeg)
  obtain ⟨Q, hQ, hcov⟩ := hm n (subTransc f) hirr hsubdeg hH
  exact ⟨Q, hQ, fun a ha ↦ hcov _ ha⟩

/-! ### 5. Main PRG Construction (`construction:prg`) -/

/-- The PRG $G : T \times T \times \mathbb{F}_q \times \mathbb{F}_q \to \mathbb{F}_q^{n+1}$
constructed from a hitting set generator $H : T \to \mathbb{F}_q^n$ by
$G(r, s, u, v) = (H(s)_1 u + H(r)_1 v, \dots, H(s)_n u + H(r)_n v, v)$
(`construction:prg`, `main.tex:578-589`). -/
@[expose] def prgOfHSG {F : Type*} [CommSemiring F] {T : Type*} {n : ℕ} (H : T → (Fin n → F)) :
    T × T × F × F → (Fin (n + 1) → F) :=
  fun ⟨r, s, u, v⟩ ↦ Fin.snoc (fun i : Fin n ↦ H s i * u + H r i * v) v

/-- Evaluating $f$ at `prgOfHSG H (r, s, u, v)` agrees with evaluating the plane restriction
$F(x, y) = f(H(s)_1 x + H(r)_1 y, \dots, H(s)_n x + H(r)_n y, y) = (s_{H(r)}(f))_{H(s)}(x, y)$
at $(u, v)$ (`main.tex:598,625-628,652`). -/
theorem eval_prgOfHSG {R : Type*} [CommRing R] {T : Type*} {n : ℕ} (H : T → (Fin n → R))
    (f : MvPolynomial (Fin (n + 1)) R) (r s : T) (u v : R) :
    MvPolynomial.eval (prgOfHSG H (r, s, u, v)) f =
      MvPolynomial.eval ![u, v] (restrictLine (H s) (shearAut (H r) f)) := by
  rw [eval_restrictLine, eval_shearAut, prgOfHSG]

/-- The seed length of `prgOfHSG H` is $2 \log_2 |T| + 2 \log_2 |\mathbb{F}_q|$
(`main.tex:662-664`). -/
theorem seedLength_prgOfHSG (T F : Type*) [Fintype T] [Nonempty T] [Fintype F] [Nonempty F] :
    seedLength (T × T × F × F) = 2 * seedLength T + 2 * seedLength F := by
  rw [seedLength_prod, seedLength_prod, seedLength_prod]
  ring

end Papers.arxiv_2402_11915
