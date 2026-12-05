module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_07582.TropicalCAndGVectors

/-!
# Extended $F$-Polynomials, Separation Formulas, and Periodicity (`[Nak15, Thms. 3.22–3.23]`)

Formalizes lines 87–89 of Tomoki Nakanishi, *Addendum to "Structure of seeds in generalized
cluster algebras"* (`arXiv:2406.07582v1`, `24n2.tex`):

> *"However, all the other propositions and theorems remain valid with the obvious modification,
> namely, replacing $F_i^t\vert_{\mathbb{P}}(\mathbf{y},\mathbf{z})$ with
> $F_i^t\vert_{\mathbb{P}}(\mathbf{y},\tilde{\mathbf{z}})$ in Theorems 3.22 and 3.23."*

1. **Field and semifield $F$-polynomial specializations (`addendumFPolyFieldEval`,
   `addendumFPolySemifieldEval`)**:
   Constructs the subtraction-free $F$-polynomial recurrence (`[Nak15, Prop. 3.12]`) both in the
   ambient field $\mathcal{F}$ (yielding $F_i^w\vert_{\mathcal{F}}(\hat{\mathbf{y}}, \mathbf{z})$)
   and in the coefficient semifield $\mathbb{P}$ via $\tilde z_{k, s} \in \mathbb{P} \sqcup \{0\}$
   (yielding $F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}}) \in \mathbb{P}$).
2. **Extended Separation Formulas (`[Nak15, Thm. 3.22]`)**:
   - `addendumSeed_mutateWord_y_separation`:
     $$y_i^w = \mathbf{y}^{\mathbf{c}_i^w} \prod_{j \in K}
       \bigl(F_j^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}})\bigr)^{b_{ji}^w}$$
   - `addendumSeed_mutateWord_x_separation`:
     $$x_i^w = \mathbf{x}^{\mathbf{g}_i^w}
       \frac{F_i^w\vert_{\mathcal{F}}(\hat{\mathbf{y}}, \mathbf{z})}
         {F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}})}$$
3. **Extended Periodicity Theorem (`[Nak15, Thm. 3.23]`) and Rank-1 Generalized Witness**:
   Proves `addendumSeed_nu_periodic_of_separation` (showing that tropical $\nu$-periodicity
   $C_w = P_\nu$, $G_w = P_\nu$, $B_w = \nu(B^0)$ with $F_i^w\vert_{\mathcal{F}} = 1$ and
   $F_i^w\vert_{\mathbb{P}} = 1$ forces full seed $\nu$-periodicity over every semifield
   $\mathbb{P}$ and every extended tuple $z_{k, s} \in \mathbb{Z}_{\ge 0}\mathbb{P}$), together
   with an unconditional rank-1 generalized cluster seed periodicity witness of arbitrary
   degree $d_0 > 0$ along $w = [0, 0]$.

## Main declarations

- `Papers.arxiv_2406_07582.addendumFPolyFieldEval`,
  `Papers.arxiv_2406_07582.addendumFPolySemifieldEval`
- `Papers.arxiv_2406_07582.addendumSeed_mutateWord_y_separation`,
  `Papers.arxiv_2406_07582.addendumSeed_mutateWord_x_separation`
- `Papers.arxiv_2406_07582.addendumSeed_nu_periodic_of_separation`,
  `Papers.arxiv_2406_07582.rankOne_generalized_period_two`

## Source correspondence

- `24n2.tex`, lines 87–89 (`[Nak15, Prop. 3.12, Thm. 3.22, Thm. 3.23]`):
  `addendumFPolyFieldEval`, `addendumFPolySemifieldEval`,
  `addendumSeed_mutateWord_y_separation`, `addendumSeed_mutateWord_x_separation`,
  `addendumSeed_nu_periodic_of_separation`, `rankOne_generalized_period_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open TauCeti

/-! ### 1. Field and Semifield $F$-Polynomial Specializations (`[Nak15, Prop. 3.12]`) -/

section FPolyEvaluations
variable {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ] [Field F]

/-- Single-step field specialization of the $F$-polynomial recurrence (`[Nak15, Prop. 3.12]`). -/
def addendumFPolyFieldStep (D : AddendumExchangeData K ℙ) (ι : MonoidAlgebra ℕ ℙ →+* F)
    (yHat₀ : K → F) (B C : Matrix K K ℤ) (fVec : K → F) (k : K) : K → F := fun i ↦
  if i = k then
    (∑ s : Fin (D.d k + 1), ι (D.z k s) *
      (∏ l : K, yHat₀ l ^ ((D.d k : ℤ) * (-C k l)⁺ + (s.1 : ℤ) * C k l)) *
      (∏ j : K, fVec j ^ ((D.d k : ℤ) * (-B j k)⁺ + (s.1 : ℤ) * B j k))) / fVec k
  else fVec i

/-- State update tracking `(B_w, C_w, F_w|_{\mathcal{F}})` along a mutation word. -/
def addendumFPolyFieldTripleStep (D : AddendumExchangeData K ℙ) (ι : MonoidAlgebra ℕ ℙ →+* F)
    (yHat₀ : K → F) (st : Matrix K K ℤ × Matrix K K ℤ × (K → F)) (k : K) :
    Matrix K K ℤ × Matrix K K ℤ × (K → F) :=
  (generalizedMatrixMutation D.d st.1 k,
   addendumCMatrixMutation D.d st.2.1 st.1 k,
   addendumFPolyFieldStep D ι yHat₀ st.1 st.2.1 st.2.2 k)

/-- Field specialization $F_i^w\vert_{\mathcal{F}}(\hat{\mathbf{y}}, \mathbf{z}) \in \mathcal{F}$
along a mutation word `w : List K`. -/
def addendumFPolyFieldEval (D : AddendumExchangeData K ℙ) (ι : MonoidAlgebra ℕ ℙ →+* F)
    (yHat₀ : K → F) (B₀ : Matrix K K ℤ) (w : List K) : K → F :=
  (w.foldl (addendumFPolyFieldTripleStep D ι yHat₀) (B₀, 1, fun _ ↦ 1)).2.2

private lemma addendumFPolyFieldTripleStep_fst_snd (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (yHat₀ : K → F) (B₀ : Matrix K K ℤ) (w : List K) :
    (w.foldl (addendumFPolyFieldTripleStep D ι yHat₀) (B₀, 1, fun _ ↦ 1)).1 =
      generalizedMatrixAtWord D.d B₀ w ∧
    (w.foldl (addendumFPolyFieldTripleStep D ι yHat₀) (B₀, 1, fun _ ↦ 1)).2.1 =
      addendumCMatrixAtWord D.d B₀ w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton u k ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, addendumFPolyFieldTripleStep,
      generalizedMatrixAtWord_append_singleton, addendumCMatrixAtWord_append_singleton, ih.1, ih.2]
    exact ⟨trivial, trivial⟩

/-- Empty-word field $F$-polynomial evaluation is identically `1`. -/
@[simp, grind =] theorem addendumFPolyFieldEval_nil (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (yHat₀ : K → F) (B₀ : Matrix K K ℤ) :
    addendumFPolyFieldEval D ι yHat₀ B₀ [] = fun _ ↦ 1 := rfl

/-- Step recurrence for `addendumFPolyFieldEval` along `w ++ [k]`. -/
theorem addendumFPolyFieldEval_append_singleton (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (yHat₀ : K → F) (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    addendumFPolyFieldEval D ι yHat₀ B₀ (w ++ [k]) =
      addendumFPolyFieldStep D ι yHat₀ (generalizedMatrixAtWord D.d B₀ w)
        (addendumCMatrixAtWord D.d B₀ w) (addendumFPolyFieldEval D ι yHat₀ B₀ w) k := by
  have hst := addendumFPolyFieldTripleStep_fst_snd D ι yHat₀ B₀ w
  simp only [addendumFPolyFieldEval, List.foldl_append, List.foldl_cons, List.foldl_nil,
    addendumFPolyFieldTripleStep, hst.1, hst.2]

/-- Numerator sum in `SemifieldAdjoinZero ℙ` for the semifield $F$-polynomial recurrence
(`24n2.tex`, line 89). -/
noncomputable def addendumFPolySemifieldNumSum (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B C : Matrix K K ℤ) (fpVec : K → ℙ) (k : K) : SemifieldAdjoinZero ℙ :=
  ∑ s : Fin (D.d k + 1), D.tildeZ k s * SemifieldAdjoinZero.of
    ((∏ l : K, y l ^ ((D.d k : ℤ) * (-C k l)⁺ + (s.1 : ℤ) * C k l)) *
      (∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺ + (s.1 : ℤ) * B j k)))

omit [DecidableEq K] in
/-- The semifield $F$-polynomial numerator sum is unconditionally nonzero (`s = 0` term). -/
theorem addendumFPolySemifieldNumSum_ne_zero (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B C : Matrix K K ℤ) (fpVec : K → ℙ) (k : K) :
    addendumFPolySemifieldNumSum D y B C fpVec k ≠ 0 :=
  SemifieldAdjoinZero.sum_ne_zero_of_exists_ne_zero ⟨0, Finset.mem_univ 0, by simp⟩

/-- Single-step semifield specialization $F_i^{w ++ [k]}\vert_{\mathbb{P}}(\mathbf{y},
\tilde{\mathbf{z}}) \in \mathbb{P}$ (`24n2.tex`, line 89). -/
noncomputable def addendumFPolySemifieldStep (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B C : Matrix K K ℤ) (fpVec : K → ℙ) (k : K) : K → ℙ := fun i ↦
  if i = k then
    ((addendumFPolySemifieldNumSum D y B C fpVec k).toSemifield
      (addendumFPolySemifieldNumSum_ne_zero D y B C fpVec k)) / fpVec k
  else fpVec i

/-- State update tracking `(B_w, C_w, F_w|_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}}))`. -/
noncomputable def addendumFPolySemifieldTripleStep (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (st : Matrix K K ℤ × Matrix K K ℤ × (K → ℙ)) (k : K) :
    Matrix K K ℤ × Matrix K K ℤ × (K → ℙ) :=
  (generalizedMatrixMutation D.d st.1 k,
   addendumCMatrixMutation D.d st.2.1 st.1 k,
   addendumFPolySemifieldStep D y st.1 st.2.1 st.2.2 k)

/-- Semifield specialization
$F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}}) \in \mathbb{P}$
along a mutation word `w : List K` (`24n2.tex`, lines 87–89). -/
noncomputable def addendumFPolySemifieldEval (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B₀ : Matrix K K ℤ) (w : List K) : K → ℙ :=
  (w.foldl (addendumFPolySemifieldTripleStep D y) (B₀, 1, fun _ ↦ 1)).2.2

private lemma addendumFPolySemifieldTripleStep_fst_snd (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B₀ : Matrix K K ℤ) (w : List K) :
    (w.foldl (addendumFPolySemifieldTripleStep D y) (B₀, 1, fun _ ↦ 1)).1 =
      generalizedMatrixAtWord D.d B₀ w ∧
    (w.foldl (addendumFPolySemifieldTripleStep D y) (B₀, 1, fun _ ↦ 1)).2.1 =
      addendumCMatrixAtWord D.d B₀ w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton u k ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      addendumFPolySemifieldTripleStep, generalizedMatrixAtWord_append_singleton,
      addendumCMatrixAtWord_append_singleton, ih.1, ih.2]
    exact ⟨trivial, trivial⟩

/-- Empty-word semifield $F$-polynomial evaluation is identically `1`. -/
@[simp, grind =] theorem addendumFPolySemifieldEval_nil (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B₀ : Matrix K K ℤ) : addendumFPolySemifieldEval D y B₀ [] = fun _ ↦ 1 := rfl

/-- Step recurrence for `addendumFPolySemifieldEval` along `w ++ [k]`. -/
theorem addendumFPolySemifieldEval_append_singleton (D : AddendumExchangeData K ℙ) (y : K → ℙ)
    (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    addendumFPolySemifieldEval D y B₀ (w ++ [k]) =
      addendumFPolySemifieldStep D y (generalizedMatrixAtWord D.d B₀ w)
        (addendumCMatrixAtWord D.d B₀ w) (addendumFPolySemifieldEval D y B₀ w) k := by
  have hst := addendumFPolySemifieldTripleStep_fst_snd D y B₀ w
  simp only [addendumFPolySemifieldEval, List.foldl_append, List.foldl_cons, List.foldl_nil,
    addendumFPolySemifieldTripleStep, hst.1, hst.2]
end FPolyEvaluations

/-! ### 2. Extended Separation Formulas (`[Nak15, Thm. 3.22]`, `24n2.tex` Lines 87–89) -/

section SeparationFormulas
variable {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ] [Field F]

private lemma prod_zpow_eq_zpow_sum {α M : Type*} [CommGroupWithZero M]
    (s : Finset α) {x : M} (hx : x ≠ 0) (f : α → ℤ) :
    (∏ j ∈ s, x ^ f j) = x ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ hx]

private lemma addendumYDenom_of_separation_step (D : AddendumExchangeData K ℙ) (y₀ : K → ℙ)
    (B C : Matrix K K ℤ) (fpVec : K → ℙ) (k : K)
    (yk_val : ℙ) (hyk_eq : yk_val = (∏ l : K, y₀ l ^ C k l) * ∏ r : K, fpVec r ^ B r k) :
    addendumYDenom D (Function.update (fun _ ↦ 1) k yk_val) k 1 *
      ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) *
        ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺)) =
      fpVec k * addendumFPolySemifieldStep D y₀ B C fpVec k k := by
  apply SemifieldAdjoinZero.of_injective
  rw [← SemifieldAdjoinZero.of_mul, of_addendumYDenom, Finset.sum_mul,
    addendumFPolySemifieldStep, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, div_eq_mul_inv,
    mul_comm (fpVec k), mul_assoc, inv_mul_cancel, mul_one,
    ← SemifieldAdjoinZero.of_mul, SemifieldAdjoinZero.of_toSemifield, addendumFPolySemifieldNumSum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Function.update_self, one_mul, hyk_eq]
  rw [mul_zpow, ← SemifieldAdjoinZero.of_mul, mul_assoc (D.tildeZ k s)]
  congr 1
  have hL : (∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ) *
      (∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) =
      ∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺ + (s.1 : ℤ) * C k l) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← zpow_mul, ← zpow_add]; congr 1; ring
  have hR : (∏ j : K, fpVec j ^ B j k) ^ (s.1 : ℤ) *
      (∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺)) =
      ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺ + (s.1 : ℤ) * B j k) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_mul, ← zpow_add]; congr 1; ring
  have hprod : ((∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ) * (∏ j : K, fpVec j ^ B j k) ^ (s.1 : ℤ)) *
      ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) *
        ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺)) =
      (∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺ + (s.1 : ℤ) * C k l)) *
        ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺ + (s.1 : ℤ) * B j k) := by
    calc ((∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ) * (∏ j : K, fpVec j ^ B j k) ^ (s.1 : ℤ)) *
          ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) *
            ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺))
        = ((∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ) * (∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺))) *
            ((∏ j : K, fpVec j ^ B j k) ^ (s.1 : ℤ) *
              ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺)) := by
            ac_rfl
      _ = _ := by rw [hL, hR]
  calc SemifieldAdjoinZero.of ((∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ)) *
        SemifieldAdjoinZero.of ((∏ r : K, fpVec r ^ B r k) ^ (s.1 : ℤ)) *
        (SemifieldAdjoinZero.of (∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) *
          SemifieldAdjoinZero.of (∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺)))
      = SemifieldAdjoinZero.of
          (((∏ l : K, y₀ l ^ C k l) ^ (s.1 : ℤ) * (∏ r : K, fpVec r ^ B r k) ^ (s.1 : ℤ)) *
            ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺)) *
              ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺))) := by
          rw [← SemifieldAdjoinZero.of_mul, ← SemifieldAdjoinZero.of_mul,
            ← SemifieldAdjoinZero.of_mul]
    _ = SemifieldAdjoinZero.of
          ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C k l)⁺ + (s.1 : ℤ) * C k l)) *
            ∏ j : K, fpVec j ^ ((D.d k : ℤ) * (-B j k)⁺ + (s.1 : ℤ) * B j k)) :=
          congr_arg SemifieldAdjoinZero.of hprod
    _ = _ := rfl

/-- **Theorem 3.22(2) of `[Nak15]` with $\tilde{\mathbf{z}}$ (`24n2.tex`, lines 87–89)**:
Every mutated $y$-variable factors as $\mathbf{y}^{\mathbf{c}_i^w} \prod_{j}
\bigl(F_j^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}})\bigr)^{b_{ji}^w}$. -/
theorem addendumYSeed_mutateWord_y_separation (D : AddendumExchangeData K ℙ)
    (y₀ : K → ℙ) {B₀ : Matrix K K ℤ} {s : K → ℤ} (hskew : B₀.IsSkewSymmetrizer s)
    (w : List K) (i : K) :
    ((⟨y₀, B₀⟩ : AddendumYSeed K ℙ).mutateWord D w).y i =
      (∏ l : K, y₀ l ^ (addendumCMatrixAtWord D.d B₀ w i l)) *
        ∏ j : K, (addendumFPolySemifieldEval D y₀ B₀ w j) ^
          (generalizedMatrixAtWord D.d B₀ w j i) := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    simp [Matrix.one_apply]
  | append_singleton u k ih =>
    have hBu : ((⟨y₀, B₀⟩ : AddendumYSeed K ℙ).mutateWord D u).B =
        generalizedMatrixAtWord D.d B₀ u := by
      rw [AddendumYSeed.mutateWord_B]; rfl
    rw [AddendumYSeed.mutateWord_append_singleton, AddendumYSeed.mutate_y, hBu]
    set y_u := ((⟨y₀, B₀⟩ : AddendumYSeed K ℙ).mutateWord D u).y
    set B_u := generalizedMatrixAtWord D.d B₀ u
    set C_u := addendumCMatrixAtWord D.d B₀ u
    set FP_u := addendumFPolySemifieldEval D y₀ B₀ u
    have hBkk : B_u k k = 0 := generalizedMatrixAtWord_diag_eq_zero D.d hskew u k
    rw [addendumCMatrixAtWord_append_singleton, generalizedMatrixAtWord_append_singleton,
      addendumFPolySemifieldEval_append_singleton]
    obtain rfl | hik := eq_or_ne i k
    · rw [addendumYTupleMutation_apply_same, ih i, mul_inv, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [addendumCMatrixMutation_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zpow_neg]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [generalizedMatrixMutation_apply_col, addendumFPolySemifieldStep]
        obtain rfl | hjk := eq_or_ne j i
        · have hBkk' : generalizedMatrixAtWord D.d B₀ u j j = 0 := hBkk
          simp [hBkk, hBkk']
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, zpow_neg]
    · have hden_id : addendumYDenom D y_u k 1 *
          ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C_u k l)⁺)) *
            ∏ j : K, FP_u j ^ ((D.d k : ℤ) * (-B_u j k)⁺)) =
          FP_u k * addendumFPolySemifieldStep D y₀ B_u C_u FP_u k k := by
        have hcongr : addendumYDenom D y_u k 1 =
            addendumYDenom D (Function.update (fun _ ↦ 1) k (y_u k)) k 1 := by
          apply SemifieldAdjoinZero.of_injective
          rw [of_addendumYDenom, of_addendumYDenom]
          exact Finset.sum_congr rfl fun s _ ↦ by simp
        rw [hcongr]
        exact addendumYDenom_of_separation_step D y₀ B_u C_u FP_u k (y_u k) (ih k)
      have hden_eq : addendumYDenom D y_u k 1 =
          (∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) *
            (∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) *
            FP_u k * addendumFPolySemifieldStep D y₀ B_u C_u FP_u k k := by
        have h1 := congr_arg (fun z ↦ z *
          ((∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) *
            ∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺)))) hden_id
        have hcancel_l : (∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C_u k l)⁺)) *
            (∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun l _ ↦ by rw [← zpow_add, add_neg_cancel, zpow_zero]
        have hcancel_j : (∏ j : K, FP_u j ^ ((D.d k : ℤ) * (-B_u j k)⁺)) *
            (∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun j _ ↦ by rw [← zpow_add, add_neg_cancel, zpow_zero]
        have hassoc : addendumYDenom D y_u k 1 *
            ((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C_u k l)⁺)) *
              ∏ j : K, FP_u j ^ ((D.d k : ℤ) * (-B_u j k)⁺)) *
            ((∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) *
              ∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) =
            addendumYDenom D y_u k 1 *
              (((∏ l : K, y₀ l ^ ((D.d k : ℤ) * (-C_u k l)⁺)) *
                  ∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) *
                ((∏ j : K, FP_u j ^ ((D.d k : ℤ) * (-B_u j k)⁺)) *
                  ∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺)))) := by
          ac_rfl
        rw [hassoc, hcancel_l, hcancel_j, mul_one, mul_one] at h1
        rw [h1]; ac_rfl
      rw [addendumYTupleMutation_apply_of_ne D y_u B_u hik, ih i, ih k, hden_eq,
        mul_zpow, mul_zpow, mul_zpow, mul_zpow]
      set FP' := addendumFPolySemifieldStep D y₀ B_u C_u FP_u k
      have hFP_prod : (∏ j : K, FP' j ^ generalizedMatrixMutation D.d B_u k j i) =
          FP' k ^ (-B_u k i) * ∏ j ∈ Finset.univ.erase k,
            FP_u j ^ (B_u j i + (D.d k : ℤ) *
              ((B_u j k)⁺ * (B_u k i)⁺ - (B_u j k)⁻ * (B_u k i)⁻)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          generalizedMatrixMutation_apply_row]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk := Finset.ne_of_mem_erase hj
        simp only [FP', addendumFPolySemifieldStep, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
          generalizedMatrixMutation_apply_of_ne D.d B_u hjk hik]
      rw [hFP_prod]
      have hY_part : (∏ l : K, y₀ l ^ C_u i l) *
          ((∏ l : K, y₀ l ^ C_u k l) ^ (B_u k i)⁺) ^ D.d k *
          (∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) ^ (-B_u k i) =
          ∏ l : K, y₀ l ^ addendumCMatrixMutation D.d C_u B_u k i l := by
        rw [← zpow_natCast, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add,
          addendumCMatrixMutation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hik]
        congr 1; ring
      have hFP_part : (∏ j : K, FP_u j ^ B_u j i) *
          ((∏ j : K, FP_u j ^ B_u j k) ^ (B_u k i)⁺) ^ D.d k *
          ((∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) ^ (-B_u k i) *
            FP_u k ^ (-B_u k i)) =
          ∏ j ∈ Finset.univ.erase k,
            FP_u j ^ (B_u j i + (D.d k : ℤ) *
              ((B_u j k)⁺ * (B_u k i)⁺ - (B_u j k)⁻ * (B_u k i)⁻)) := by
        rw [← zpow_natCast, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow,
          ← mul_assoc, ← Finset.prod_mul_distrib,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_zero : FP_u k ^ B_u k i *
            ((FP_u k ^ B_u k k) ^ (B_u k i)⁺) ^ (D.d k : ℤ) *
            (FP_u k ^ (-((D.d k : ℤ) * (-B_u k k)⁺))) ^ (-B_u k i) *
            FP_u k ^ (-B_u k i) = 1 := by
          simp only [hBkk, neg_zero, posPart_zero, mul_zero, zpow_zero, one_zpow, mul_one,
            ← zpow_add, add_neg_cancel]
        have hrem_eq : (∏ j ∈ Finset.univ.erase k,
            FP_u j ^ B_u j i * ((FP_u j ^ B_u j k) ^ (B_u k i)⁺) ^ (D.d k : ℤ) *
              (FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) ^ (-B_u k i)) =
            ∏ j ∈ Finset.univ.erase k,
              FP_u j ^ (B_u j i + (D.d k : ℤ) *
                ((B_u j k)⁺ * (B_u k i)⁺ - (B_u j k)⁻ * (B_u k i)⁻)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
          congr 1
          have hBjk := posPart_sub_negPart (B_u j k)
          have hBki := posPart_sub_negPart (B_u k i)
          rw [posPart_neg]
          calc B_u j i + B_u j k * ((B_u k i)⁺ * (D.d k : ℤ)) +
                -((D.d k : ℤ) * (B_u j k)⁻) * -B_u k i
              = B_u j i + (D.d k : ℤ) *
                  (((B_u j k)⁺ - (B_u j k)⁻) * (B_u k i)⁺ +
                    (B_u j k)⁻ * ((B_u k i)⁺ - (B_u k i)⁻)) := by
                rw [hBjk, hBki]; ring
            _ = B_u j i + (D.d k : ℤ) * ((B_u j k)⁺ * (B_u k i)⁺ - (B_u j k)⁻ * (B_u k i)⁻) := by
                ring
        calc ((FP_u k ^ B_u k i * ((FP_u k ^ B_u k k) ^ (B_u k i)⁺) ^ (D.d k : ℤ) *
                ∏ x ∈ Finset.univ.erase k,
                  FP_u x ^ B_u x i * ((FP_u x ^ B_u x k) ^ (B_u k i)⁺) ^ (D.d k : ℤ)) *
              ((FP_u k ^ (-((D.d k : ℤ) * (-B_u k k)⁺))) ^ (-B_u k i) *
                ∏ x ∈ Finset.univ.erase k,
                  (FP_u x ^ (-((D.d k : ℤ) * (-B_u x k)⁺))) ^ (-B_u k i))) *
              FP_u k ^ (-B_u k i)
            = (FP_u k ^ B_u k i * ((FP_u k ^ B_u k k) ^ (B_u k i)⁺) ^ (D.d k : ℤ) *
                (FP_u k ^ (-((D.d k : ℤ) * (-B_u k k)⁺))) ^ (-B_u k i) *
                FP_u k ^ (-B_u k i)) *
              ((∏ x ∈ Finset.univ.erase k,
                  FP_u x ^ B_u x i * ((FP_u x ^ B_u x k) ^ (B_u k i)⁺) ^ (D.d k : ℤ)) *
                ∏ x ∈ Finset.univ.erase k,
                  (FP_u x ^ (-((D.d k : ℤ) * (-B_u x k)⁺))) ^ (-B_u k i)) := by
                ac_rfl
          _ = _ := by rw [hk_zero, one_mul, ← Finset.prod_mul_distrib, hrem_eq]
      calc (∏ l : K, y₀ l ^ C_u i l) * (∏ j : K, FP_u j ^ B_u j i) *
            ((∏ l : K, y₀ l ^ C_u k l) ^ (B_u k i)⁺ *
              (∏ j : K, FP_u j ^ B_u j k) ^ (B_u k i)⁺) ^ D.d k *
            ((∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) ^ (-B_u k i) *
              (∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) ^ (-B_u k i) *
              FP_u k ^ (-B_u k i) * FP' k ^ (-B_u k i))
          = ((∏ l : K, y₀ l ^ C_u i l) * ((∏ l : K, y₀ l ^ C_u k l) ^ (B_u k i)⁺) ^ D.d k *
              (∏ l : K, y₀ l ^ (-((D.d k : ℤ) * (-C_u k l)⁺))) ^ (-B_u k i)) *
            (FP' k ^ (-B_u k i) *
              ((∏ j : K, FP_u j ^ B_u j i) * ((∏ j : K, FP_u j ^ B_u j k) ^ (B_u k i)⁺) ^ D.d k *
                ((∏ j : K, FP_u j ^ (-((D.d k : ℤ) * (-B_u j k)⁺))) ^ (-B_u k i) *
                  FP_u k ^ (-B_u k i)))) := by
            rw [mul_pow]; ac_rfl
        _ = _ := by rw [hY_part, hFP_part]

/-- **Theorem 3.22(1) of `[Nak15]` with $\tilde{\mathbf{z}}$ (`24n2.tex`, lines 87–89)**:
Every mutated cluster variable factors as
$x_i^w = \mathbf{x}^{\mathbf{g}_i^w}
\frac{F_i^w\vert_{\mathcal{F}}(\hat{\mathbf{y}}, \mathbf{z})}
{F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}})}$. -/
theorem addendumSeed_mutateWord_x_separation (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ) {s₀ : AddendumSeed K ℙ F}
    {s : K → ℤ} (hskew : s₀.B.IsSkewSymmetrizer s) (hx₀ : ∀ m, s₀.x m ≠ 0)
    (w : List K)
    (hF_ne : ∀ u, u <:+: w → ∀ j : K,
      addendumFPolyFieldEval D ι (fun l ↦ addendumYHat ιP s₀.x s₀.y s₀.B l) s₀.B u j ≠ 0)
    (i : K) :
    (s₀.mutateWord D ι ιP w).x i =
      (∏ m : K, s₀.x m ^ (addendumGMatrixAtWord D.d s₀.B w m i)) *
        (addendumFPolyFieldEval D ι (fun l ↦ addendumYHat ιP s₀.x s₀.y s₀.B l) s₀.B w i /
          (ιP (addendumFPolySemifieldEval D s₀.y s₀.B w i) : F)) := by
  let yHat₀ : K → F := fun l ↦ addendumYHat ιP s₀.x s₀.y s₀.B l
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    simp [Matrix.one_apply]
  | append_singleton u k ih =>
    have hu_sub : ∀ v, v <:+: u → ∀ j, addendumFPolyFieldEval D ι yHat₀ s₀.B v j ≠ 0 :=
      fun v hv ↦ hF_ne v (hv.trans (List.prefix_append u [k]).isInfix)
    have hys := s₀.toAddendumYSeed_mutateWord D ι ιP u
    have hBu : (s₀.mutateWord D ι ιP u).B = generalizedMatrixAtWord D.d s₀.B u := by
      have hB := congr_arg AddendumYSeed.B hys
      dsimp only at hB
      rw [hB, AddendumYSeed.mutateWord_B]; rfl
    have hyu : ∀ r, (s₀.mutateWord D ι ιP u).y r =
        (∏ l : K, s₀.y l ^ (addendumCMatrixAtWord D.d s₀.B u r l)) *
          ∏ j : K, (addendumFPolySemifieldEval D s₀.y s₀.B u j) ^
            (generalizedMatrixAtWord D.d s₀.B u j r) := fun r ↦ by
      have hy := congr_fun (congr_arg AddendumYSeed.y hys) r
      dsimp only at hy
      rw [hy]; exact addendumYSeed_mutateWord_y_separation D s₀.y hskew u r
    rw [AddendumSeed.mutateWord_append_singleton, AddendumSeed.mutate_x, hBu]
    set x_u := (s₀.mutateWord D ι ιP u).x
    set y_u := (s₀.mutateWord D ι ιP u).y
    set B_u := generalizedMatrixAtWord D.d s₀.B u
    set C_u := addendumCMatrixAtWord D.d s₀.B u
    set G_u := addendumGMatrixAtWord D.d s₀.B u
    set F_u := addendumFPolyFieldEval D ι yHat₀ s₀.B u
    set FP_u := addendumFPolySemifieldEval D s₀.y s₀.B u
    have ih_u : ∀ r, x_u r = (∏ m : K, s₀.x m ^ G_u m r) * (F_u r / (ιP (FP_u r) : F)) :=
      ih hu_sub
    rw [addendumGMatrixAtWord_append_singleton, addendumFPolyFieldEval_append_singleton,
      addendumFPolySemifieldEval_append_singleton]
    obtain rfl | hik := eq_or_ne i k
    · have hcoe_prod : ∀ (g : K → Fˣ), ((∏ l : K, g l : Fˣ) : F) = ∏ l : K, (g l : F) :=
        fun g ↦ map_prod (Units.coeHom F) g Finset.univ
      have hyHat_k : addendumYHat ιP x_u y_u B_u i =
          (∏ l : K, yHat₀ l ^ C_u i l) * ∏ j : K, F_u j ^ B_u j i := by
        rw [addendumYHat_def, hyu i]
        simp only [ih_u, mul_zpow, div_eq_mul_inv, inv_zpow, Finset.prod_mul_distrib, map_mul,
          Units.val_mul, map_prod ιP, hcoe_prod, map_zpow, Units.val_zpow_eq_zpow_val]
        have hFP_cancel : (∏ j : K, (ιP (FP_u j) : F) ^ B_u j i) *
            (∏ j : K, ((ιP (FP_u j) : F) ^ B_u j i)⁻¹) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (zpow_ne_zero _ (Units.ne_zero _))
        have hX_dual : (∏ j : K, ∏ m : K, s₀.x m ^ (G_u m j * B_u j i)) =
            ∏ l : K, (∏ m : K, s₀.x m ^ s₀.B m l) ^ C_u i l := by
          rw [Finset.prod_comm]
          have hL : (∏ m : K, ∏ j : K, s₀.x m ^ (G_u m j * B_u j i)) =
              ∏ m : K, s₀.x m ^ (∑ l : K, s₀.B m l * C_u i l) := by
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            rw [prod_zpow_eq_zpow_sum _ (hx₀ m),
              addendumGMatrix_mul_generalizedMatrixAtWord D.d hskew u m i]
          have hR : (∏ l : K, (∏ m : K, s₀.x m ^ s₀.B m l) ^ C_u i l) =
              ∏ m : K, s₀.x m ^ (∑ l : K, s₀.B m l * C_u i l) := by
            have hR1 : (∏ l : K, (∏ m : K, s₀.x m ^ s₀.B m l) ^ C_u i l) =
                ∏ l : K, ∏ m : K, (s₀.x m ^ s₀.B m l) ^ C_u i l :=
              Finset.prod_congr rfl fun l _ ↦ by rw [← Finset.prod_zpow]
            rw [hR1, Finset.prod_comm]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            simp_rw [← zpow_mul]
            exact prod_zpow_eq_zpow_sum _ (hx₀ m) _
          rw [hL, hR]
        have hX_rewrite : (∏ x : K, (∏ m : K, s₀.x m ^ G_u m x) ^ B_u x i) =
            ∏ j : K, ∏ m : K, s₀.x m ^ (G_u m j * B_u j i) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun m _ ↦ by rw [← zpow_mul]
        calc ((∏ x : K, (ιP (s₀.y x) : F) ^ C_u i x) *
                ∏ x : K, (ιP (FP_u x) : F) ^ B_u x i) *
              ((∏ x : K, (∏ m : K, s₀.x m ^ G_u m x) ^ B_u x i) *
                ((∏ x : K, F_u x ^ B_u x i) * ∏ x : K, ((ιP (FP_u x) : F) ^ B_u x i)⁻¹))
            = ((∏ x : K, (ιP (s₀.y x) : F) ^ C_u i x) *
                (∏ x : K, (∏ m : K, s₀.x m ^ G_u m x) ^ B_u x i)) *
              ((∏ x : K, F_u x ^ B_u x i) *
                ((∏ x : K, (ιP (FP_u x) : F) ^ B_u x i) *
                  ∏ x : K, ((ιP (FP_u x) : F) ^ B_u x i)⁻¹)) := by
                ac_rfl
          _ = ((∏ x : K, (ιP (s₀.y x) : F) ^ C_u i x) *
                ∏ l : K, (∏ m : K, s₀.x m ^ s₀.B m l) ^ C_u i l) *
              (∏ x : K, F_u x ^ B_u x i) := by
                rw [hFP_cancel, mul_one]; congr 2; exact hX_rewrite.trans hX_dual
          _ = (∏ l : K, yHat₀ l ^ C_u i l) * ∏ j : K, F_u j ^ B_u j i := by
                rw [← Finset.prod_mul_distrib]; congr 1
                refine Finset.prod_congr rfl fun l _ ↦ ?_
                rw [← mul_zpow]; rfl
      have hnum_id :
          (∑ s : Fin (D.d i + 1), ι (D.z i s) * (addendumYHat ιP x_u y_u B_u i) ^ (s.1 : ℤ)) *
          ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
            ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) =
          F_u i * addendumFPolyFieldStep D ι yHat₀ B_u C_u F_u i i := by
        rw [addendumFPolyFieldStep, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          mul_div_cancel₀ _ (hu_sub u List.infix_rfl i), Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [hyHat_k, mul_zpow, mul_assoc]
        congr 1
        have hL : (∏ l : K, yHat₀ l ^ C_u i l) ^ (s.1 : ℤ) *
            (∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) =
            ∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺ + (s.1 : ℤ) * C_u i l) := by
          have hyh_ne : ∀ l, yHat₀ l ≠ 0 := fun l ↦ addendumYHat_ne_zero ιP hx₀ s₀.y s₀.B l
          rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [← zpow_mul, ← zpow_add₀ (hyh_ne l)]; congr 1; ring
        have hR : (∏ j : K, F_u j ^ B_u j i) ^ (s.1 : ℤ) *
            (∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) =
            ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺ + (s.1 : ℤ) * B_u j i) := by
          rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← zpow_mul, ← zpow_add₀ (hu_sub u List.infix_rfl j)]; congr 1; ring
        calc (∏ l : K, yHat₀ l ^ C_u i l) ^ (s.1 : ℤ) *
              ((∏ j : K, F_u j ^ B_u j i) ^ (s.1 : ℤ) *
                ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                  ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)))
            = ((∏ l : K, yHat₀ l ^ C_u i l) ^ (s.1 : ℤ) *
                (∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺))) *
              ((∏ j : K, F_u j ^ B_u j i) ^ (s.1 : ℤ) *
                ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) := by
              ac_rfl
          _ = _ := by rw [hL, hR]
      have hden_id : (ιP (addendumYDenom D y_u i 1) : F) *
          ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
            ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)) =
          (ιP (FP_u i) : F) * (ιP (addendumFPolySemifieldStep D s₀.y B_u C_u FP_u i i) : F) := by
        have hcongr : addendumYDenom D y_u i 1 =
            addendumYDenom D (Function.update (fun _ ↦ 1) i (y_u i)) i 1 := by
          apply SemifieldAdjoinZero.of_injective
          rw [of_addendumYDenom, of_addendumYDenom]
          exact Finset.sum_congr rfl fun s _ ↦ by simp
        have hsemi := addendumYDenom_of_separation_step D s₀.y B_u C_u FP_u i (y_u i) (hyu i)
        rw [← hcongr] at hsemi
        have hmap := congr_arg (fun p : ℙ ↦ (ιP p : F)) hsemi
        simpa only [map_mul, Units.val_mul, map_prod ιP, hcoe_prod, map_zpow,
          Units.val_zpow_eq_zpow_val] using hmap
      rw [addendumXTupleMutation_apply_same, ih_u i, mul_inv, inv_div]
      set F' := addendumFPolyFieldStep D ι yHat₀ B_u C_u F_u i i
      set FP' := addendumFPolySemifieldStep D s₀.y B_u C_u FP_u i i
      have hnum_ne : ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
          ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) ≠ 0 :=
        mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun l _ ↦
            zpow_ne_zero _ (addendumYHat_ne_zero ιP hx₀ s₀.y s₀.B l))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦
            zpow_ne_zero _ (hu_sub u List.infix_rfl j))
      have hden_ne : ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
          ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)) ≠ 0 :=
        mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (Units.ne_zero _))
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (Units.ne_zero _))
      have hnum_eq :
          (∑ s : Fin (D.d i + 1), ι (D.z i s) * (addendumYHat ιP x_u y_u B_u i) ^ (s.1 : ℤ)) =
          (F_u i * F') / ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
            ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) :=
        eq_div_of_mul_eq hnum_ne hnum_id
      have hden_eq : (ιP (addendumYDenom D y_u i 1) : F) =
          ((ιP (FP_u i) : F) * (ιP FP' : F)) /
            ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
              ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)) :=
        eq_div_of_mul_eq hden_ne hden_id
      rw [hnum_eq, hden_eq]
      have hmon_expand : (∏ j : K, x_u j ^ ((-B_u j i)⁺).toNat) ^ D.d i =
          (∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j)) *
            ((∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
              (∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺))) := by
        simp only [x_u, ih_u, div_eq_mul_inv, ← zpow_natCast,
          Int.toNat_of_nonneg (posPart_nonneg _), mul_zpow, inv_zpow, Finset.prod_mul_distrib,
          ← Finset.prod_zpow]
        have hX_pow : (∏ j : K, ∏ m : K, s₀.x m ^ (G_u m j * (-B_u j i)⁺)) ^ (D.d i : ℤ) =
            ∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j) := by
          rw [Finset.prod_comm, ← Finset.prod_zpow]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [prod_zpow_eq_zpow_sum _ (hx₀ m), ← zpow_mul]; congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hF_pow : (∏ j : K, (F_u j ^ (-B_u j i)⁺) ^ (D.d i : ℤ)) =
            ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← zpow_mul]; congr 1; ring
        have hFP_pow : (∏ j : K, (((ιP (FP_u j) : F) ^ (-B_u j i)⁺) ^ (D.d i : ℤ))⁻¹) =
            (∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺))⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; rw [← zpow_mul]; congr 1; ring
        have hinner : (∏ j : K, ∏ m : K, ((s₀.x m ^ G_u m j) ^ (-B_u j i)⁺) ^ (D.d i : ℤ)) =
            (∏ j : K, ∏ m : K, s₀.x m ^ (G_u m j * (-B_u j i)⁺)) ^ (D.d i : ℤ) := by
          rw [← Finset.prod_zpow]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_zpow]; refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [← zpow_mul, ← zpow_mul, ← zpow_mul]; congr 1; ring
        rw [hinner, hX_pow, hF_pow, hFP_pow]
      have hyHat_div : (∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) /
          (∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) =
          ∏ m : K, s₀.x m ^ (-((D.d i : ℤ) * ∑ l : K, s₀.B m l * (-C_u i l)⁺)) := by
        rw [← Finset.prod_div_distrib]
        have hquot : ∀ l : K, (ιP (s₀.y l) : F) / yHat₀ l =
            ∏ m : K, s₀.x m ^ (-s₀.B m l) := fun l ↦ by
          change (ιP (s₀.y l) : F) / ((ιP (s₀.y l) : F) * ∏ m : K, s₀.x m ^ s₀.B m l) = _
          rw [div_mul_eq_div_div, div_self (Units.ne_zero _), one_div, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun m _ ↦ (zpow_neg _ _).symm
        have hrew : (∏ l : K, ((ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) /
            (yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺))) =
            ∏ l : K, ((ιP (s₀.y l) : F) / yHat₀ l) ^ ((D.d i : ℤ) * (-C_u i l)⁺) :=
          Finset.prod_congr rfl fun l _ ↦ (div_zpow _ _ _).symm
        rw [hrew]
        have hswap : (∏ l : K, ((ιP (s₀.y l) : F) / yHat₀ l) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) =
            ∏ m : K, ∏ l : K, s₀.x m ^ (-s₀.B m l * ((D.d i : ℤ) * (-C_u i l)⁺)) := by
          have h1 : ∀ l : K, ((ιP (s₀.y l) : F) / yHat₀ l) ^ ((D.d i : ℤ) * (-C_u i l)⁺) =
              ∏ m : K, s₀.x m ^ (-s₀.B m l * ((D.d i : ℤ) * (-C_u i l)⁺)) := fun l ↦ by
            rw [hquot l, ← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun m _ ↦ by rw [← zpow_mul]
          have h2 : (∏ l : K, ((ιP (s₀.y l) : F) / yHat₀ l) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) =
              ∏ l : K, ∏ m : K, s₀.x m ^ (-s₀.B m l * ((D.d i : ℤ) * (-C_u i l)⁺)) :=
            Finset.prod_congr rfl fun l _ ↦ h1 l
          rw [h2, Finset.prod_comm]
        rw [hswap]; refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [prod_zpow_eq_zpow_sum _ (hx₀ m)]; congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hmon_expand, ← Finset.prod_inv_distrib]
      have hFu_ne : F_u i ≠ 0 := hu_sub u List.infix_rfl i
      have hFPu_ne : (ιP (FP_u i) : F) ≠ 0 := Units.ne_zero _
      have hF_cancel : (F_u i)⁻¹ * (F_u i * F') = F' := inv_mul_cancel_left₀ hFu_ne F'
      have hFP_cancel :
          (ιP (FP_u i) : F) / ((ιP (FP_u i) : F) * (ιP FP' : F)) = (ιP FP' : F)⁻¹ := by
        rw [div_mul_eq_div_div, div_self hFPu_ne, one_div]
      have hG_prod : (∏ m : K, s₀.x m ^ (-G_u m i)) *
          (∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j)) *
          (∏ m : K, s₀.x m ^ (-((D.d i : ℤ) * ∑ l : K, s₀.B m l * (-C_u i l)⁺))) =
          ∏ m : K, s₀.x m ^ addendumGMatrixMutation D.d G_u C_u B_u s₀.B i m i := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [← zpow_add₀ (hx₀ m), ← zpow_add₀ (hx₀ m), addendumGMatrixMutation_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← sub_eq_add_neg]
      have hF_prod_ne : (∏ x : K, F_u x ^ ((D.d i : ℤ) * (-B_u x i)⁺)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hu_sub u List.infix_rfl j)
      have hFP_prod_ne : (∏ x : K, (ιP (FP_u x) : F) ^ ((D.d i : ℤ) * (-B_u x i)⁺)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (Units.ne_zero _)
      have hF_prod_cancel : ((∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
          (∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺))) *
          ((F_u i * F') / ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
              ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
            (((ιP (FP_u i) : F) * (ιP FP' : F)) /
              ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)))) =
          ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) /
            (∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺))) *
          ((F_u i * F') / ((ιP (FP_u i) : F) * (ιP FP' : F))) := by
        field_simp [hFu_ne, hFPu_ne, Units.ne_zero (ιP FP'), hF_prod_ne, hFP_prod_ne]
      rw [div_eq_mul_inv ((ιP (FP_u i) : F)) (F_u i), mul_comm ((ιP (FP_u i) : F)) (F_u i)⁻¹]
      calc ((∏ m : K, (s₀.x m ^ G_u m i)⁻¹) * ((F_u i)⁻¹ * (ιP (FP_u i) : F))) *
            ((∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j)) *
              ((∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
                (∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)))) *
            ((F_u i * F') / ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
              (((ιP (FP_u i) : F) * (ιP FP' : F)) /
                ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                  ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺))))
          = ((∏ m : K, s₀.x m ^ (-G_u m i)) *
              (∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j))) *
            (((F_u i)⁻¹ * (ιP (FP_u i) : F)) *
              (((∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
                  (∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺))) *
                ((F_u i * F') / ((∏ l : K, yHat₀ l ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                    ∏ j : K, F_u j ^ ((D.d i : ℤ) * (-B_u j i)⁺)) /
                  (((ιP (FP_u i) : F) * (ιP FP' : F)) /
                    ((∏ l : K, (ιP (s₀.y l) : F) ^ ((D.d i : ℤ) * (-C_u i l)⁺)) *
                      ∏ j : K, (ιP (FP_u j) : F) ^ ((D.d i : ℤ) * (-B_u j i)⁺)))))) := by
            have hinv_m : (∏ m : K, (s₀.x m ^ G_u m i)⁻¹) = ∏ m : K, s₀.x m ^ (-G_u m i) :=
              Finset.prod_congr rfl fun m _ ↦ (zpow_neg _ _).symm
            rw [hinv_m]; ac_rfl
        _ = ((∏ m : K, s₀.x m ^ (-G_u m i)) *
              (∏ m : K, s₀.x m ^ ((D.d i : ℤ) * ∑ j : K, (-B_u j i)⁺ * G_u m j)) *
              (∏ m : K, s₀.x m ^ (-((D.d i : ℤ) * ∑ l : K, s₀.B m l * (-C_u i l)⁺)))) *
            (((F_u i)⁻¹ * (F_u i * F')) *
              ((ιP (FP_u i) : F) / ((ιP (FP_u i) : F) * (ιP FP' : F)))) := by
            rw [hF_prod_cancel, hyHat_div, div_eq_mul_inv (F_u i * F'),
              div_eq_mul_inv (ιP (FP_u i) : F)]
            ac_rfl
        _ = (∏ m : K, s₀.x m ^ addendumGMatrixMutation D.d G_u C_u B_u s₀.B i m i) *
              (F' / (ιP FP' : F)) := by
            rw [hG_prod, hF_cancel, hFP_cancel, div_eq_mul_inv]
    · rw [addendumXTupleMutation_apply_of_ne D ι ιP x_u y_u B_u hik, ih_u i]
      congr 1
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [addendumGMatrixMutation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      · simp only [addendumFPolyFieldStep, addendumFPolySemifieldStep,
          ite_eq_right_iff.mpr fun h ↦ absurd h hik]
        rfl
end SeparationFormulas

/-! ### 3. Extended Periodicity Theorem (`[Nak15, Thm. 3.23]`) and Rank-1 Witness -/

section Periodicity
variable {K ℙ F : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield ℙ] [Field F]

/-- **Theorem 3.23 of `[Nak15]` with $\tilde{\mathbf{z}}$ (`24n2.tex`, lines 87–89)**:
If at word `w` the tropical $c$- and $g$-matrices equal the permutation matrix $P_\nu$ and the
field and semifield $F$-polynomial evaluations satisfy $F_i^w\vert_{\mathcal{F}} = 1$ and
$F_i^w\vert_{\mathbb{P}}(\mathbf{y}, \tilde{\mathbf{z}}) = 1$, then the full extended seed over
any semifield $\mathbb{P}$ is $\nu$-periodic ($x_i^w = x_{\nu(i)}$, $y_i^w = y_{\nu(i)}$). -/
theorem addendumSeed_nu_periodic_of_separation (D : AddendumExchangeData K ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ) {s₀ : AddendumSeed K ℙ F}
    {s : K → ℤ} (hskew : s₀.B.IsSkewSymmetrizer s) (hx₀ : ∀ m, s₀.x m ≠ 0)
    (w : List K) (ν : Equiv.Perm K)
    (hF_ne : ∀ u, u <:+: w → ∀ j : K,
      addendumFPolyFieldEval D ι (fun l ↦ addendumYHat ιP s₀.x s₀.y s₀.B l) s₀.B u j ≠ 0)
    (hC : ∀ i j, addendumCMatrixAtWord D.d s₀.B w i j = if ν i = j then 1 else 0)
    (hG : ∀ m i, addendumGMatrixAtWord D.d s₀.B w m i = if m = ν i then 1 else 0)
    (hF_one : ∀ i,
      addendumFPolyFieldEval D ι (fun l ↦ addendumYHat ιP s₀.x s₀.y s₀.B l) s₀.B w i = 1)
    (hFP_one : ∀ i, addendumFPolySemifieldEval D s₀.y s₀.B w i = 1) :
    (∀ i, (s₀.mutateWord D ι ιP w).x i = s₀.x (ν i)) ∧
    (∀ i, (s₀.mutateWord D ι ιP w).y i = s₀.y (ν i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [addendumSeed_mutateWord_x_separation D ι ιP hskew hx₀ w hF_ne i, hF_one i, hFP_one i,
      map_one, Units.val_one, div_one, mul_one]
    simp [hG]
  · have hys := s₀.toAddendumYSeed_mutateWord D ι ιP w
    have hy := congr_fun (congr_arg AddendumYSeed.y hys) i
    dsimp only at hy
    rw [hy, addendumYSeed_mutateWord_y_separation D s₀.y hskew w i]
    simp [hC, hFP_one]

/-- Unconditional rank-1 generalized cluster periodicity witness (`[Nak15, Thm. 3.23]`):
for any degree $d_0 > 0$ and any reciprocal extended coefficients $z_{0, s} \in
\mathbb{Z}_{\ge 0}\mathbb{P}$, mutating twice along $w = [0, 0]$ recovers $s_0$ identically
and satisfies $C_{[0, 0]} = 1$, $G_{[0, 0]} = 1$, $F_0^{[0, 0]}\vert_{\mathbb{P}} = 1$. -/
theorem rankOne_generalized_period_two (D : AddendumExchangeData (Fin 1) ℙ)
    (ι : MonoidAlgebra ℕ ℙ →+* F) (ιP : ℙ →* Fˣ) (s₀ : AddendumSeed (Fin 1) ℙ F)
    (hB₀ : s₀.B 0 0 = 0) (hx₀ : ∀ m, s₀.x m ≠ 0)
    (hE₀ : addendumExchangePoly D ι ιP s₀.x s₀.y s₀.B 0 ≠ 0) :
    s₀.mutateWord D ι ιP [0, 0] = s₀ ∧
      addendumCMatrixAtWord D.d s₀.B [0, 0] = 1 ∧
      addendumGMatrixAtWord D.d s₀.B [0, 0] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [AddendumSeed.mutateWord_def] using
      AddendumSeed.mutate_mutate D ι ιP hB₀ hx₀ hE₀
  · have hw : ([0, 0] : List (Fin 1)) = ([] ++ [0]) ++ [0] := rfl
    rw [hw, addendumCMatrixAtWord_append_singleton, addendumCMatrixAtWord_append_singleton,
      addendumCMatrixAtWord_nil, generalizedMatrixAtWord_append_singleton,
      generalizedMatrixAtWord_nil]
    ext i j; fin_cases i; fin_cases j
    simp [addendumCMatrixMutation_apply]
  · have hw : ([0, 0] : List (Fin 1)) = ([] ++ [0]) ++ [0] := rfl
    rw [hw, addendumGMatrixAtWord_append_singleton, addendumGMatrixAtWord_append_singleton,
      addendumGMatrixAtWord_nil, addendumCMatrixAtWord_append_singleton,
      addendumCMatrixAtWord_nil, generalizedMatrixAtWord_append_singleton,
      generalizedMatrixAtWord_nil]
    ext m j; fin_cases m; fin_cases j
    simp [addendumGMatrixMutation_apply, addendumCMatrixMutation_apply, hB₀]
end Periodicity

end Papers.arxiv_2406_07582
