module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.BCHDefinitions
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 4 (Part 1): Multiplying Dimension in Abelian Codes

This module formalizes the core dimension-multiplication construction from Section 4 of
José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian
Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`): Lemma 4.1, Theorem 4.2,
Corollary 4.3, and Example 4.4 (both defining-set and full code-level statements including
$sd^*(C_3) = 7$ and $d(C_3) \ge 7$, together with a concrete non-vacuity witness
`exists_example_4_4_witness`). All results are proved under standard Lean axioms.

## Main declarations

* Lemma 4.1: `column_zero_or_const_one_iff`, `row_zero_or_const_one_iff`.
* Theorem 4.2: `multipliedDefiningSet`, `multipliedCode`,
  `strongApparentDistMatrix2D_multipliedDefiningSet`,
  `minStrongApparentDistMatrix2D_multipliedDefiningSet`,
  `strongApparentDistCodeAt2D_multipliedCode`, `multipliedCode_strongApparentDist_and_finrank`.
* Corollary 4.3 & Example 4.4: `multipliedCode_bchCode1D`, `example_4_4_definingSet_and_params`,
  `example_4_4_codes`, `exists_example_4_4_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`): Lemma 4.1
  (`\label{lema dimension multiplicada}`, lines 228–240), Theorem 4.2
  (`\label{teorema dimension multiplicada}`, lines 242–252), Corollary 4.3 (lines 256–261),
  and Example 4.4 (lines 264–266).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### Lemma 4.1: Characterization of column-constant and row-constant $q$-orbit matrices -/

section Lemma41

variable {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {r₁ r₂ : ℕ}

/-- **Lemma 4.1**:
each column $H_M(2, j)$ of $M = M(D)$ is either $0$ or constant $1$ if and only if
$(i, j) \in D \leftrightarrow \forall x \in \mathbb{Z}_{r_1}, (x, j) \in D$. -/
theorem column_zero_or_const_one_iff (D : Finset (ZMod r₁ × ZMod r₂)) :
    (∀ j : ZMod r₂, matrixCol (affordedMatrix2D R D) j = 0 ∨
        ∀ i : ZMod r₁, matrixCol (affordedMatrix2D R D) j i = 1) ↔
      (∀ i : ZMod r₁, ∀ j : ZMod r₂, (i, j) ∈ D ↔ ∀ x : ZMod r₁, (x, j) ∈ D) := by
  refine ⟨fun h i j ↦ ⟨fun hij x ↦ ?_, fun hall ↦ hall i⟩, fun h j ↦ ?_⟩
  · rcases h j with hzero | hone
    · have hx := congr_fun hzero x
      simp only [matrixCol_apply, affordedMatrix2D_apply, Pi.zero_apply] at hx
      by_contra hnot; simp [hnot] at hx
    · have hi := hone i; simp [matrixCol_apply, affordedMatrix2D_apply, hij] at hi
  · by_cases hex : ∃ i : ZMod r₁, (i, j) ∈ D
    · left; rcases hex with ⟨i₀, hi₀⟩
      ext x; simp [matrixCol_apply, affordedMatrix2D_apply, (h i₀ j).mp hi₀ x]
    · right; push Not at hex; intro i; simp [matrixCol_apply, affordedMatrix2D_apply, hex i]

/-- **Row analogue of Lemma 4.1**:
each row $H_M(1, i)$ of $M = M(D)$ is either $0$ or constant $1$ if and only if
$(i, j) \in D \leftrightarrow \forall y \in \mathbb{Z}_{r_2}, (i, y) \in D$. -/
theorem row_zero_or_const_one_iff (D : Finset (ZMod r₁ × ZMod r₂)) :
    (∀ i : ZMod r₁, matrixRow (affordedMatrix2D R D) i = 0 ∨
        ∀ j : ZMod r₂, matrixRow (affordedMatrix2D R D) i j = 1) ↔
      (∀ i : ZMod r₁, ∀ j : ZMod r₂, (i, j) ∈ D ↔ ∀ y : ZMod r₂, (i, y) ∈ D) := by
  refine ⟨fun h i j ↦ ⟨fun hij y ↦ ?_, fun hall ↦ hall j⟩, fun h i ↦ ?_⟩
  · rcases h i with hzero | hone
    · have hy := congr_fun hzero y
      simp only [matrixRow_apply, affordedMatrix2D_apply, Pi.zero_apply] at hy
      by_contra hnot; simp [hnot] at hy
    · have hj := hone j; simp [matrixRow_apply, affordedMatrix2D_apply, hij] at hj
  · by_cases hex : ∃ j : ZMod r₂, (i, j) ∈ D
    · left; rcases hex with ⟨j₀, hj₀⟩
      ext y; simp [matrixRow_apply, affordedMatrix2D_apply, (h i j₀).mp hj₀ y]
    · right; push Not at hex; intro j; simp [matrixRow_apply, affordedMatrix2D_apply, hex j]

end Lemma41

/-! ### Multiplied-dimension defining sets, Theorem 4.2, Corollary 4.3, and Example 4.4 -/

section Theorem42

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {n r : ℕ}

/-- The multiplied-dimension defining set $\mathbb{Z}_n \times D \subseteq \mathbb{Z}_n \times
\mathbb{Z}_r$ (Theorem 4.2). -/
def multipliedDefiningSet (n : ℕ) [NeZero n] (D : Finset (ZMod r)) : Finset (ZMod n × ZMod r) :=
  Finset.univ ×ˢ D

theorem multipliedDefiningSet_def (n : ℕ) [NeZero n] (D : Finset (ZMod r)) :
    multipliedDefiningSet n D = Finset.univ ×ˢ D := (rfl)

@[simp, grind =] theorem mem_multipliedDefiningSet_iff [NeZero n] {D : Finset (ZMod r)}
    {p : ZMod n × ZMod r} : p ∈ multipliedDefiningSet n D ↔ p.2 ∈ D := by
  simp [multipliedDefiningSet_def]

@[simp] theorem card_multipliedDefiningSet [NeZero n] (D : Finset (ZMod r)) :
    (multipliedDefiningSet n D).card = n * D.card := by simp [multipliedDefiningSet_def]

@[simp] theorem multipliedDefiningSet_eq_univ_iff [NeZero n] [NeZero r] {D : Finset (ZMod r)} :
    multipliedDefiningSet n D = Finset.univ ↔ D = Finset.univ := by
  refine ⟨fun h ↦ Finset.ext fun j ↦ ?_, fun h ↦ by simp [multipliedDefiningSet_def, h]⟩
  simpa using congr_arg (fun S : Finset (ZMod n × ZMod r) ↦ ((0 : ZMod n), j) ∈ S) h

theorem isQOrbitClosed2D_multipliedDefiningSet [NeZero n] [NeZero r] {q : ℕ}
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D q D) :
    IsQOrbitClosed2D q (multipliedDefiningSet n D) := by
  rw [isQOrbitClosed2D_iff_mul_mem]; rintro ⟨i, j⟩ hp; rw [mem_multipliedDefiningSet_iff] at hp ⊢
  exact (isQOrbitClosed1D_iff_mul_mem q D).mp hD j hp

theorem affordedMatrix2D_multipliedDefiningSet_apply (R : Type*) [Zero R] [One R] [NeZero n]
    (D : Finset (ZMod r)) (p : ZMod n × ZMod r) :
    affordedMatrix2D R (multipliedDefiningSet n D) p = affordedVector1D R D p.2 := by
  simp [affordedMatrix2D_apply, affordedVector1D_apply]

@[simp] theorem matrixRow_affordedMatrix2D_multipliedDefiningSet (R : Type*) [Zero R] [One R]
    [NeZero n] (D : Finset (ZMod r)) (i : ZMod n) :
    matrixRow (affordedMatrix2D R (multipliedDefiningSet n D)) i = affordedVector1D R D := by
  ext j; simp [matrixRow_apply, affordedMatrix2D_apply, affordedVector1D_apply]

@[simp] theorem matrixCol_affordedMatrix2D_multipliedDefiningSet (R : Type*) [Zero R] [One R]
    [NeZero n] (D : Finset (ZMod r)) (j : ZMod r) :
    matrixCol (affordedMatrix2D R (multipliedDefiningSet n D)) j =
      fun _ : ZMod n ↦ affordedVector1D R D j := by
  ext i; simp [matrixCol_apply, affordedMatrix2D_apply, affordedVector1D_apply]

theorem affordedVector1D_ne_zero_of_ne_univ (R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r] {D : Finset (ZMod r)} (hne : D ≠ Finset.univ) :
    affordedVector1D R D ≠ 0 := fun h0 ↦ hne <| Finset.ext fun a ↦ by
  simp only [Finset.mem_univ, iff_true]
  have ha := congr_fun h0 a; rw [affordedVector1D_apply, Pi.zero_apply] at ha
  by_contra hnot; simp [hnot] at ha

/-- In 1D, $msd(M(D)) = sd^*(M(D))$ for every proper $q$-orbit closed set
$D \subsetneq \mathbb{Z}_r$. -/
theorem minStrongApparentDistVec1D_eq [NeZero r] {q : ℕ} {D : Finset (ZMod r)}
    (hD : IsQOrbitClosed1D q D) (hne : D ≠ Finset.univ) :
    minStrongApparentDistVec1D q D = strongApparentDistVec (affordedVector1D ℕ D) := by
  rw [minStrongApparentDistVec1D_def]
  have hmem : strongApparentDistVec (affordedVector1D ℕ D) ∈
      (fun D' : Finset (ZMod r) ↦ strongApparentDistVec (affordedVector1D ℕ D')) ''
      {D' : Finset (ZMod r) | IsQOrbitClosed1D q D' ∧ D ⊆ D' ∧ D' ≠ Finset.univ} :=
    ⟨D, ⟨hD, Finset.Subset.refl D, hne⟩, rfl⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_; rw [le_csInf_iff' ⟨_, hmem⟩]
  rintro _ ⟨D', ⟨_, hsub, hne'⟩, rfl⟩; dsimp only
  have hv := affordedVector1D_ne_zero_of_ne_univ ℕ hne
  have hv' := affordedVector1D_ne_zero_of_ne_univ ℕ hne'
  rw [strongApparentDistVec_of_ne_zero hv, strongApparentDistVec_of_ne_zero hv']
  refine Finset.sup_mono_fun fun b _ ↦ Nat.add_le_add_right
    (consecZeroLen1D_le_of_imp_eq_zero hv' (fun i hi ↦ ?_) b) 1
  rw [affordedVector1D_apply] at hi ⊢; by_cases hmemD : i ∈ D
  · simp [hsub hmemD]
  · simp [hmemD] at hi

theorem definingSet1D_ne_univ_of_ne_bot [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    definingSet1D α C ≠ Finset.univ := fun huniv ↦ hC <| by
  rw [← codeOfDefiningSet1D_definingSet1D hα hcop C, huniv]
  ext f; simp only [Submodule.mem_bot, mem_codeOfDefiningSet1D_iff hα.pow_eq_one,
    Finset.mem_univ, forall_true_left]
  refine ⟨fun h ↦ evalAtRoot1D_injective (L := L) hα hcop (_root_.funext fun a ↦ ?_),
    fun h ↦ h ▸ fun a ↦ evalAtRoot1D_zero α a⟩
  dsimp only; rw [h a, evalAtRoot1D_zero]

/-- For any nonzero cyclic code $C$ in $\mathbb{F}_q(r)$ and $\alpha \in U_r$,
$sd_\alpha^*(C) = sd^*(M(\mathcal{D}_\alpha(C)))$. -/
theorem strongApparentDistCodeAt1D_eq_strongApparentDistVec [NeZero r] {α : L}
    (hα : IsPrimitiveRoot α r) (hcop : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    strongApparentDistCodeAt1D α C =
      strongApparentDistVec (affordedVector1D ℕ (definingSet1D α C)) := by
  rw [strongApparentDistCodeAt1D_eq_minStrongApparentDist hα hcop C,
    minStrongApparentDistVec1D_eq (isQOrbitClosed1D_definingSet1D hα.pow_eq_one C)
      (definingSet1D_ne_univ_of_ne_bot hα hcop hC)]

private theorem maxConsecZeroCol2D_add_one_multipliedDefiningSet [NeZero n] [NeZero r]
    {D : Finset (ZMod r)} (hne : D ≠ Finset.univ) :
    maxConsecZeroCol2D (affordedMatrix2D ℕ (multipliedDefiningSet n D)) + 1 =
      strongApparentDistVec (affordedVector1D ℕ D) := by
  have hcol_zero : ∀ j : ZMod r,
      matrixCol (affordedMatrix2D ℕ (multipliedDefiningSet n D)) j = 0 ↔
        affordedVector1D ℕ D j = 0 := fun j ↦ by
    rw [matrixCol_affordedMatrix2D_multipliedDefiningSet]
    exact ⟨fun h ↦ congr_fun h 0, fun h ↦ _root_.funext fun _ ↦ h⟩
  have hω2_eq : ∀ b : ZMod r,
      consecZeroColLen2D (affordedMatrix2D ℕ (multipliedDefiningSet n D)) b =
        consecZeroLen1D (affordedVector1D ℕ D) b := fun b ↦ by
    rw [consecZeroColLen2D_def]; exact consecZeroLen1D_congr hcol_zero b
  rw [strongApparentDistVec_of_ne_zero (affordedVector1D_ne_zero_of_ne_univ ℕ hne),
    maxConsecZeroCol2D_def]
  simp_rw [hω2_eq]; rw [← Finset.sup_add ⟨0, Finset.mem_univ 0⟩]

/-- For any proper defining set $D \subsetneq \mathbb{Z}_r$,
$sd^*(M(\mathbb{Z}_n \times D)) = sd^*(M(D))$. -/
theorem strongApparentDistMatrix2D_multipliedDefiningSet [NeZero n] [NeZero r]
    {D : Finset (ZMod r)} (hne : D ≠ Finset.univ) :
    strongApparentDistMatrix2D (affordedMatrix2D ℕ (multipliedDefiningSet n D)) =
      strongApparentDistVec (affordedVector1D ℕ D) := by
  let M := affordedMatrix2D ℕ (multipliedDefiningSet n D); let N := affordedVector1D ℕ D
  have hN : N ≠ 0 := affordedVector1D_ne_zero_of_ne_univ ℕ hne
  have hrow : matrixRow M = fun _ : ZMod n ↦ N :=
    _root_.funext (matrixRow_affordedMatrix2D_multipliedDefiningSet ℕ D)
  have hω1 : maxConsecZeroRow2D M = 0 := by
    rw [maxConsecZeroRow2D_def]; refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Nat.zero_le _)
    rw [consecZeroRowLen2D_def, consecZeroLen1D_eq_zero_of_ne_zero (by simp [hrow, hN])]
  have hε1 : epsMatrixRow2D M = strongApparentDistVec N := by
    rw [epsMatrixRow2D_def]; simp only [hrow]
    exact Finset.sup_const Finset.univ_nonempty (strongApparentDistVec N)
  have hvar1 : strongApparentDistMatrixVar1 M = strongApparentDistVec N := by
    rw [strongApparentDistMatrixVar1_def, hε1, hω1, zero_add, mul_one]
  have hex_j : ∃ j : ZMod r, j ∉ D := by
    by_contra h; push Not at h; exact hne (Finset.ext fun j ↦ by simp [h j])
  rcases hex_j with ⟨j₀, hj₀⟩
  have hcol_sd_one : strongApparentDistVec (matrixCol M j₀) = 1 :=
    strongApparentDistVec_eq_one_of_forall_ne_zero fun i ↦ by simp [M, matrixCol_apply, hj₀]
  have hε2 : epsMatrixCol2D M = 1 := by
    rw [epsMatrixCol2D_def]; refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · by_cases hj : j ∈ D
      · have h0 : matrixCol M j = 0 := by ext i; simp [M, matrixCol_apply, hj]
        rw [h0, strongApparentDistVec_zero]; exact Nat.zero_le 1
      · exact (strongApparentDistVec_eq_one_of_forall_ne_zero
          fun i ↦ by simp [M, matrixCol_apply, hj]).le
    · rw [← hcol_sd_one]
      exact Finset.le_sup (f := fun j : ZMod r ↦ strongApparentDistVec (matrixCol M j))
        (Finset.mem_univ j₀)
  have hvar2 : strongApparentDistMatrixVar2 M = strongApparentDistVec N := by
    rw [strongApparentDistMatrixVar2_def, hε2, one_mul,
      maxConsecZeroCol2D_add_one_multipliedDefiningSet hne]
  rw [strongApparentDistMatrix2D_def, hvar1, hvar2, max_self]

/-- By Proposition 3.6, for any proper $q$-orbit closed set
$D \subsetneq \mathbb{Z}_r$, $msd(M(\mathbb{Z}_n \times D)) = sd^*(M(\mathbb{Z}_n \times D)) =
sd^*(M(D))$. -/
theorem minStrongApparentDistMatrix2D_multipliedDefiningSet [NeZero n] [NeZero r] {q : ℕ}
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D q D) (hne : D ≠ Finset.univ) :
    minStrongApparentDistMatrix2D q (multipliedDefiningSet n D) =
      strongApparentDistVec (affordedVector1D ℕ D) := by
  have hex_j : ∃ j : ZMod r, j ∉ D := by
    by_contra h; push Not at h; exact hne (Finset.ext fun j ↦ by simp [h j])
  rcases hex_j with ⟨b, hb⟩
  have hcol1 : strongApparentDistVec
      (matrixCol (affordedMatrix2D ℕ (multipliedDefiningSet n D)) b) = 1 :=
    strongApparentDistVec_eq_one_of_forall_ne_zero fun i ↦ by simp [matrixCol_apply, hb]
  have hsd := strongApparentDistMatrix2D_multipliedDefiningSet (n := n) hne
  have hinv : strongApparentDistMatrix2D (affordedMatrix2D ℕ (multipliedDefiningSet n D)) =
      (maxConsecZeroCol2D (affordedMatrix2D ℕ (multipliedDefiningSet n D)) + 1) *
        strongApparentDistVec (matrixCol (affordedMatrix2D ℕ (multipliedDefiningSet n D)) b) := by
    rw [hsd, maxConsecZeroCol2D_add_one_multipliedDefiningSet hne, hcol1, mul_one]
  rw [minStrongApparentDistMatrix2D_eq_of_col_eq_one (isQOrbitClosed2D_multipliedDefiningSet hD)
    (by rwa [Ne, multipliedDefiningSet_eq_univ_iff]) hinv hcol1, hsd]

variable (F n) in
/-- The multiplied-dimension abelian code $C_n$ in $\mathbb{F}_q(n, r)$ associated with a cyclic
code $C$ in $\mathbb{F}_q(r)$ and $\hat\alpha = (\alpha_1, \alpha_2) \in U_n \times U_r$,
defined by $\mathcal{D}_{\hat\alpha}(C_n) = \mathbb{Z}_n \times \mathcal{D}_{\alpha_2}(C)$
(Theorem 4.2). -/
noncomputable def multipliedCode [NeZero n] [NeZero r] (αp : L × L)
    (C : CyclicIdealCode F r) : AbelianCode F n r :=
  codeOfDefiningSet2D F αp (multipliedDefiningSet n (definingSet1D αp.2 C))

omit [Fintype F] in
variable (F n) in
theorem multipliedCode_def [NeZero n] [NeZero r] (αp : L × L) (C : CyclicIdealCode F r) :
    multipliedCode F n αp C =
      codeOfDefiningSet2D F αp (multipliedDefiningSet n (definingSet1D αp.2 C)) := (rfl)

/-- The defining set of $C_n$ at $\hat\alpha = (\alpha_1, \alpha_2) \in U_n \times U_r$ is
$\mathbb{Z}_n \times \mathcal{D}_{\alpha_2}(C)$. -/
theorem definingSet2D_multipliedCode [NeZero n] [NeZero r] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot n r αp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    definingSet2D αp (multipliedCode F n αp C) =
      multipliedDefiningSet n (definingSet1D αp.2 C) :=
  definingSet2D_codeOfDefiningSet2D hα hcop_n hcop_r
    (isQOrbitClosed2D_multipliedDefiningSet (isQOrbitClosed1D_definingSet1D hα.snd.pow_eq_one C))

/-- Any $r$-th root of unity $\beta \in L$ is a power $\mathrm{zmodPow}\ \alpha\ u$ of a primitive
$r$-th root of unity $\alpha \in L$. -/
theorem exists_zmodPow_eq_of_pow_eq_one [NeZero r] {α β : L}
    (hα : IsPrimitiveRoot α r) (hβ : β ^ r = 1) : ∃ u : ZMod r, zmodPow α u = β := by
  classical
  let P : L[X] := X ^ r - 1
  have hP_ne : P ≠ 0 := by simpa [P] using Polynomial.X_pow_sub_C_ne_zero (NeZero.pos r) (1 : L)
  have hP_deg : P.natDegree = r := by simpa [P] using natDegree_X_pow_sub_C (n := r) (1 : L)
  let S : Finset L := (Finset.univ : Finset (ZMod r)).image (zmodPow α)
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ (zmodPow_injective hα), Finset.card_univ, ZMod.card]
  have hsub : insert β S ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def,
      eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hβ
    · rcases Finset.mem_image.mp hxS with ⟨u, _, rfl⟩
      rw [zmodPow_def, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hle : (insert β S).card ≤ r := le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (hP_deg ▸ Polynomial.card_roots' P))
  have hβS : β ∈ S := by
    by_contra hnot; rw [Finset.card_insert_of_notMem hnot, hS_card] at hle; omega
  rcases Finset.mem_image.mp hβS with ⟨u, _, hu⟩; exact ⟨u, hu⟩

theorem zmodPow_zmodPow [NeZero r] {α : L} (hα : α ^ r = 1) (u b : ZMod r) :
    zmodPow (zmodPow α u) b = zmodPow α (u * b) := by
  rw [zmodPow_def, zmodPow_def, ← pow_mul, ← zmodPow_natCast hα (u.val * b.val), Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

omit [Fintype F] in
theorem evalAtRoot1D_zmodPow [NeZero r] {α : L} (hα : α ^ r = 1)
    (f : CyclicGroupAlg F r) (u a : ZMod r) :
    evalAtRoot1D f (zmodPow α u) a = evalAtRoot1D f α (u * a) := by
  rw [evalAtRoot1D_def, evalAtRoot1D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zmodPow_zmodPow hα, mul_left_comm u i a]

omit [Fintype F] in
theorem evalAtRoot2D_zmodPow [NeZero n] [NeZero r] {αp : L × L}
    (hα₁ : αp.1 ^ n = 1) (hα₂ : αp.2 ^ r = 1)
    (f : AbelianGroupAlg F n r) (u₁ i : ZMod n) (u₂ j : ZMod r) :
    evalAtRoot2D f (zmodPow αp.1 u₁, zmodPow αp.2 u₂) (i, j) =
      evalAtRoot2D f αp (u₁ * i, u₂ * j) := by
  rw [evalAtRoot2D_def, evalAtRoot2D_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [zmodPow_zmodPow hα₁, zmodPow_zmodPow hα₂, mul_left_comm u₁ p.1 i, mul_left_comm u₂ p.2 j]

/-- For every bivariate primitive root $\hat\beta = (\beta_1, \beta_2) \in U_n \times U_r$,
$\mathcal{D}_{\hat\beta}(C_n) = \mathbb{Z}_n \times \mathcal{D}_{\beta_2}(C)$. -/
theorem definingSet2D_multipliedCode_of_isBivariatePrimitiveRoot [NeZero n] [NeZero r]
    {αp βp : L × L} (hα : IsBivariatePrimitiveRoot n r αp) (hβ : IsBivariatePrimitiveRoot n r βp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    definingSet2D βp (multipliedCode F n αp C) =
      multipliedDefiningSet n (definingSet1D βp.2 C) := by
  obtain ⟨u₁, hu₁⟩ := exists_zmodPow_eq_of_pow_eq_one hα.fst hβ.fst.pow_eq_one
  obtain ⟨u₂, hu₂⟩ := exists_zmodPow_eq_of_pow_eq_one hα.snd hβ.snd.pow_eq_one
  have hβ_eq : βp = (zmodPow αp.1 u₁, zmodPow αp.2 u₂) := Prod.ext hu₁.symm hu₂.symm
  have hdefα := definingSet2D_multipliedCode hα hcop_n hcop_r C
  ext ⟨i, j⟩; rw [mem_multipliedDefiningSet_iff, mem_definingSet2D_iff, mem_definingSet1D_iff]
  have h1 : (∀ f ∈ multipliedCode F n αp C, evalAtRoot2D f βp (i, j) = 0) ↔
      (u₁ * i, u₂ * j) ∈ definingSet2D αp (multipliedCode F n αp C) := by
    rw [mem_definingSet2D_iff, hβ_eq]
    simp_rw [evalAtRoot2D_zmodPow hα.fst.pow_eq_one hα.snd.pow_eq_one _ u₁ i u₂ j]
  have h2 : (∀ c ∈ C, evalAtRoot1D c βp.2 j = 0) ↔ u₂ * j ∈ definingSet1D αp.2 C := by
    rw [mem_definingSet1D_iff, ← hu₂]; simp_rw [evalAtRoot1D_zmodPow hα.snd.pow_eq_one _ u₂ j]
  rw [h1, h2, hdefα, mem_multipliedDefiningSet_iff]

/-- The multiplied code $C_n$ is independent of the choice of $\hat\alpha \in U_n \times U_r$. -/
theorem multipliedCode_eq_of_isBivariatePrimitiveRoot [NeZero n] [NeZero r]
    {αp βp : L × L} (hα : IsBivariatePrimitiveRoot n r αp) (hβ : IsBivariatePrimitiveRoot n r βp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    (C : CyclicIdealCode F r) :
    multipliedCode F n αp C = multipliedCode F n βp C := by
  rw [← codeOfDefiningSet2D_definingSet2D hβ hcop_n hcop_r (multipliedCode F n αp C),
    definingSet2D_multipliedCode_of_isBivariatePrimitiveRoot hα hβ hcop_n hcop_r C,
    multipliedCode_def]

/-- For any nonzero cyclic code $C$ in $\mathbb{F}_q(r)$ and any
$\hat\beta = (\beta_1, \beta_2) \in U_n \times U_r$,
$sd_{\hat\beta}^*(C_n) = sd_{\beta_2}^*(C)$. -/
theorem strongApparentDistCodeAt2D_multipliedCode [NeZero n] [NeZero r]
    {αp βp : L × L} (hα : IsBivariatePrimitiveRoot n r αp) (hβ : IsBivariatePrimitiveRoot n r βp)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    {C : CyclicIdealCode F r} (hC : C ≠ ⊥) :
    strongApparentDistCodeAt2D βp (multipliedCode F n αp C) =
      strongApparentDistCodeAt1D βp.2 C := by
  rw [strongApparentDistCodeAt2D_eq_minStrongApparentDist hβ hcop_n hcop_r,
    definingSet2D_multipliedCode_of_isBivariatePrimitiveRoot hα hβ hcop_n hcop_r C,
    minStrongApparentDistMatrix2D_multipliedDefiningSet
      (isQOrbitClosed1D_definingSet1D hβ.snd.pow_eq_one C)
      (definingSet1D_ne_univ_of_ne_bot hβ.snd hcop_r hC),
    strongApparentDistCodeAt1D_eq_strongApparentDistVec hβ.snd hcop_r hC]

/-- **Theorem 4.2**:
let $n$ and $r$ be positive integers with $\gcd(q, nr) = 1$, $C$ be a nonzero cyclic code in
$\mathbb{F}_q(r)$, and $\hat\alpha = (\alpha_1, \alpha_2) \in U_n \times \mathcal{R}(C)$. Then
$C_n$ satisfies $sd_{\hat\alpha}^*(C_n) = sd^*(C_n) = sd^*(C)$ and
$\dim_{\mathbb{F}_q}(C_n) = n \cdot \dim_{\mathbb{F}_q}(C)$. -/
theorem multipliedCode_strongApparentDist_and_finrank [NeZero n] [NeZero r]
    {C : CyclicIdealCode F r} {α₁ α₂ : L}
    (hα₁ : IsPrimitiveRoot α₁ n) (hα₂ : α₂ ∈ optimizedRoots1D L C)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    (hC : C ≠ ⊥) :
    strongApparentDistCodeAt2D (α₁, α₂) (multipliedCode F n (α₁, α₂) C) =
        strongApparentDistCode1D L C ∧
      strongApparentDistCode2D L (multipliedCode F n (α₁, α₂) C) =
        strongApparentDistCode1D L C ∧
      Module.finrank F (multipliedCode F n (α₁, α₂) C) = n * Module.finrank F C := by
  rcases mem_optimizedRoots1D_iff.mp hα₂ with ⟨hα₂_prim, hα₂_opt⟩
  have hα : IsBivariatePrimitiveRoot n r (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def n r (α₁, α₂)).mpr ⟨hα₁, hα₂_prim⟩
  have h_at : strongApparentDistCodeAt2D (α₁, α₂) (multipliedCode F n (α₁, α₂) C) =
      strongApparentDistCode1D L C := by
    rw [strongApparentDistCodeAt2D_multipliedCode hα hα hcop_n hcop_r hC, hα₂_opt]
  have h_sup : strongApparentDistCode2D L (multipliedCode F n (α₁, α₂) C) =
      strongApparentDistCode1D L C := by
    rw [strongApparentDistCode2D_def, strongApparentDistCode1D_def]; congr 1; ext d; constructor
    · rintro ⟨βp, hβ, rfl⟩
      exact ⟨βp.2, hβ.snd, (strongApparentDistCodeAt2D_multipliedCode hα hβ hcop_n hcop_r hC).symm⟩
    · rintro ⟨β₂, hβ₂, rfl⟩
      have hβ : IsBivariatePrimitiveRoot n r (α₁, β₂) :=
        (isBivariatePrimitiveRoot_def n r (α₁, β₂)).mpr ⟨hα₁, hβ₂⟩
      exact ⟨(α₁, β₂), hβ, strongApparentDistCodeAt2D_multipliedCode hα hβ hcop_n hcop_r hC⟩
  have h_dim : Module.finrank F (multipliedCode F n (α₁, α₂) C) = n * Module.finrank F C := by
    have hfin2 := (finrank_abelianCode hα hcop_n hcop_r (multipliedCode F n (α₁, α₂) C)).2.1
    have hfin1 := (finrank_cyclicIdealCode hα₂_prim hcop_r C).2.1
    rw [hfin2, definingSet2D_multipliedCode hα hcop_n hcop_r C,
      card_multipliedDefiningSet, hfin1, Nat.mul_sub_left_distrib]
  exact ⟨h_at, h_sup, h_dim⟩

/-- When $\gcd(n, q) = 1$, taking 2D $q$-orbits of $\mathbb{Z}_n \times S$ yields $\mathbb{Z}_n$
times the 1D $q$-orbit union of $S$. -/
theorem biUnion_qOrbit2D_multipliedDefiningSet [NeZero n] [NeZero r] {q : ℕ}
    (hcop_n : Nat.Coprime n q) (S : Finset (ZMod r)) :
    (multipliedDefiningSet n S).biUnion (qOrbit2D q) =
      multipliedDefiningSet n (S.biUnion (qOrbit1D q)) := by
  ext ⟨i, j⟩; simp only [Finset.mem_biUnion, mem_multipliedDefiningSet_iff]; constructor
  · rintro ⟨⟨x, y⟩, hy, hxy⟩; rcases mem_qOrbit2D_iff.mp hxy with ⟨m, hm⟩
    exact ⟨y, hy, mem_qOrbit1D_iff.mpr ⟨m, (Prod.mk.inj hm).2⟩⟩
  · rintro ⟨y, hy, hj⟩; rcases mem_qOrbit1D_iff.mp hj with ⟨m, rfl⟩
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hcop_n.symm
    refine ⟨(i * (↑(u ^ m)⁻¹ : ZMod n), y), hy, mem_qOrbit2D_iff.mpr ⟨m, Prod.ext ?_ rfl⟩⟩
    dsimp only
    have h1 : (↑(u ^ m) : ZMod n) = (q : ZMod n) ^ m := by simp [u]
    have hu : (↑(u ^ m)⁻¹ : ZMod n) * (q : ZMod n) ^ m = 1 := by
      rw [← h1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mul_assoc, hu, mul_one]

/-- The 2D BCH defining set for $\gamma = \{2\}$ (`{1} : Finset (Fin 2)`) equals
$\mathbb{Z}_n \times \mathrm{bchDefiningSet1D}\ q\ r\ b\ \delta$ whenever $\gcd(n, q) = 1$. -/
theorem bchDefiningSet2D_singleton_one_eq_multipliedDefiningSet [NeZero n] [NeZero r]
    {q : ℕ} (hcop_n : Nat.Coprime n q) (b δ : ℕ) :
    bchDefiningSet2D q n r {1} (fun _ ↦ δ) (fun _ ↦ b) =
      multipliedDefiningSet n (bchDefiningSet1D q r b δ) := by
  have hconsec : bchConsecSet2D n r {1} (fun _ ↦ δ) (fun _ ↦ b) =
      multipliedDefiningSet n (bchConsecSet1D r b δ) := by
    ext ⟨i, j⟩; simp [bchConsecSet2D_def, bchConsecSet1D_def, eq_comm]
  rw [bchDefiningSet2D_def, bchDefiningSet1D_def, hconsec,
    biUnion_qOrbit2D_multipliedDefiningSet hcop_n]

/-- **Corollary 4.3**:
if $C = B_q(\alpha_2, \delta, b)$, then
$C_n = B_q((\alpha_1, \alpha_2), \{2\}, \{\delta\}, \{b\})$. -/
theorem multipliedCode_bchCode1D [NeZero n] [NeZero r] {αp : L × L}
    (hα₂ : IsPrimitiveRoot αp.2 r)
    (hcop_n : Nat.Coprime n (Fintype.card F)) (hcop_r : Nat.Coprime r (Fintype.card F))
    (b δ : ℕ) :
    multipliedCode F n αp (bchCode1D F r αp.2 b δ) =
      bchCode2D F n r αp {1} (fun _ ↦ δ) (fun _ ↦ b) := by
  rw [multipliedCode_def, bchCode2D_def, bchCode1D_def,
    definingSet1D_codeOfDefiningSet1D hα₂ hcop_r (isQOrbitClosed1D_bchDefiningSet1D _ b δ),
    bchDefiningSet2D_singleton_one_eq_multipliedDefiningSet hcop_n b δ]

theorem qOrbit1D_eq_image_range [NeZero r] {q m : ℕ} (hm : 0 < m)
    (h : (q : ZMod r) ^ m = 1) (a : ZMod r) :
    qOrbit1D q a = (Finset.range m).image (fun i : ℕ ↦ a * (q : ZMod r) ^ i) := by
  ext x; rw [mem_qOrbit1D_iff, Finset.mem_image]; constructor
  · rintro ⟨i, rfl⟩; refine ⟨i % m, Finset.mem_range.mpr (Nat.mod_lt i hm), ?_⟩
    have hdiv := (Nat.div_add_mod i m).symm
    have hq : (q : ZMod r) ^ i = (q : ZMod r) ^ (i % m) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h, one_pow, one_mul]
    rw [hq]
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩

private def example44PredNat (k : ℕ) : Bool :=
  match k with
  | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | 17 | 18 | 20
  | 25 | 26 | 28 | 30 | 31 | 32 | 34 | 35 | 36 | 40 | 43 | 45 | 49 | 50 | 52 => true
  | _ => false

private theorem mem_example44D_iff_pred (x : ZMod 55) :
    x ∈ qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55) ↔ example44PredNat x.val = true := by
  have hq : (qOrbit1D 2 : ZMod 55 → Finset (ZMod 55)) =
      fun a ↦ (Finset.range 20).image (fun i : ℕ ↦ a * (2 : ZMod 55) ^ i) :=
    _root_.funext (qOrbit1D_eq_image_range (by decide) (by decide))
  rw [hq]; revert x; decide

private theorem example44_all_units_check :
    (List.range 55).all (fun u ↦ (u % 5 == 0 || u % 11 == 0) ||
      (List.range 55).all (fun b ↦
        (List.range 7).any (fun j ↦ !example44PredNat ((u * (b + j)) % 55)))) = true := by
  decide

private theorem example44_no_seven_consec_all_units (u : ZMod 55) (hu : Nat.Coprime u.val 55)
    (b : ZMod 55) :
    ∃ j : ℕ, j < 7 ∧ example44PredNat (u * (b + (j : ZMod 55))).val = false := by
  have hnd : ∀ p : ℕ, p ∣ 55 → p ≠ 1 → u.val % p ≠ 0 := fun p hp h1 h0 ↦
    h1 (Nat.eq_one_of_dvd_one (hu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hp))
  have h1 := List.all_eq_true.mp example44_all_units_check u.val (List.mem_range.mpr u.val_lt)
  simp only [Bool.or_eq_true, beq_iff_eq, hnd 5 (by decide) (by decide),
    hnd 11 (by decide) (by decide), false_or] at h1
  obtain ⟨j, hj_mem, hj_ok⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.val_lt))
  refine ⟨j, List.mem_range.mp hj_mem, ?_⟩
  rw [ZMod.val_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mul_mod_mod]
  simpa using hj_ok

/-- **Example 4.4 (defining-set and parameter level)**:
for $q = 2, r = 55, n = 3$, $D = C_2(1) \cup C_2(5) = \mathcal{D}_{\alpha_2}(B_2(\alpha_2, 7, 13))$
has $|D| = 30$, $\dim(C) = 25$, $\dim(C_3) = 75$, $sd^*(M(D)) = 7$, and
$msd(M(\mathbb{Z}_3 \times D)) = 7$. -/
theorem example_4_4_definingSet_and_params :
    let D := qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55)
    D = bchDefiningSet1D 2 55 13 7 ∧ D.card = 30 ∧ 55 - D.card = 25 ∧
      3 * 55 - (multipliedDefiningSet 3 D).card = 75 ∧
      strongApparentDistVec (affordedVector1D ℕ D) = 7 ∧
      minStrongApparentDistMatrix2D 2 (multipliedDefiningSet 3 D) = 7 := by
  have hq : (qOrbit1D 2 : ZMod 55 → Finset (ZMod 55)) =
      fun a ↦ (Finset.range 20).image (fun i : ℕ ↦ a * (2 : ZMod 55) ^ i) :=
    _root_.funext (qOrbit1D_eq_image_range (by decide) (by decide))
  have hD_eq : qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55) =
      bchDefiningSet1D 2 55 13 7 := by
    ext x; simp only [bchDefiningSet1D_def, bchConsecSet1D_def, hq, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image]; revert x; decide
  have hcard : (bchDefiningSet1D 2 55 13 7).card = 30 := by rw [← hD_eq, hq]; decide
  have hne : bchDefiningSet1D 2 55 13 7 ≠ Finset.univ := fun h ↦ by
    have := congr_arg Finset.card h; rw [hcard] at this; revert this; decide
  have hsd : strongApparentDistVec (affordedVector1D ℕ (bchDefiningSet1D 2 55 13 7)) = 7 := by
    have hv := affordedVector1D_ne_zero_of_ne_univ ℕ hne
    rw [strongApparentDistVec_of_ne_zero hv]
    refine le_antisymm (Finset.sup_le fun b _ ↦ ?_) ?_
    · have hle : consecZeroLen1D (affordedVector1D ℕ (bchDefiningSet1D 2 55 13 7)) b ≤ 6 := by
        by_contra hgt; push Not at hgt
        obtain ⟨j, hj_lt, hj⟩ := example44_no_seven_consec_all_units 1 (by decide) b
        have h0 := apply_add_eq_zero_of_lt_consecZeroLen1D (lt_of_lt_of_le hj_lt hgt)
        rw [← hD_eq, affordedVector1D_apply] at h0
        have hmem : b + (j : ZMod 55) ∈ qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55) := by
          by_contra hnot; simp [hnot] at h0
        have hp := (mem_example44D_iff_pred _).mp hmem
        rw [one_mul, hp] at hj; exact Bool.noConfusion hj
      omega
    · have h13 : 6 ≤ consecZeroLen1D (affordedVector1D ℕ (bchDefiningSet1D 2 55 13 7)) 13 := by
        refine le_consecZeroLen1D_of_forall_lt hv fun j hj ↦ ?_
        have hmem : (13 : ZMod 55) + (j : ZMod 55) ∈ bchDefiningSet1D 2 55 13 7 :=
          bchConsecSet1D_subset_bchDefiningSet1D 2 13 7 (by
            rw [bchConsecSet1D_def]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, by push_cast; rfl⟩)
        simp [affordedVector1D_apply, hmem]
      have hsup := Finset.le_sup (f := fun b : ZMod 55 ↦
        consecZeroLen1D (affordedVector1D ℕ (bchDefiningSet1D 2 55 13 7)) b + 1)
        (Finset.mem_univ (13 : ZMod 55))
      omega
  have hmsd : minStrongApparentDistMatrix2D 2
      (multipliedDefiningSet 3 (bchDefiningSet1D 2 55 13 7)) = 7 := by
    rw [minStrongApparentDistMatrix2D_multipliedDefiningSet
      (isQOrbitClosed1D_bchDefiningSet1D 2 13 7) hne, hsd]
  dsimp only
  exact ⟨hD_eq, by rw [hD_eq, hcard], by rw [hD_eq, hcard],
    by rw [hD_eq, card_multipliedDefiningSet, hcard], by rw [hD_eq, hsd], by rw [hD_eq, hmsd]⟩

/-- **Example 4.4 (full code-level statement)**:
over any binary field $F$ ($|F| = 2$) and extension $L / F$, for primitive roots
$\hat\alpha = (\alpha_1, \alpha_2) \in U_3 \times U_{55}$ and cyclic code $C \subseteq F(55)$
with $\mathcal{D}_{\alpha_2}(C) = C_2(1) \cup C_2(5)$, we have $C = B_2(\alpha_2, 7, 13)$,
$\dim_F(C) = 25$, and the multiplied code $C_3 \subseteq F(3, 55)$ satisfies
$C_3 = B_2(\hat\alpha, \{2\}, \{7\}, \{13\})$, $sd_{\hat\alpha}^*(C_3) = sd^*(C_3) = 7$,
$\dim_F(C_3) = 75$, $\mathcal{D}_{\hat\alpha}(C_3) = \mathbb{Z}_3 \times \mathcal{D}_{\alpha_2}(C)$,
and $d(C_3) \ge 7$. -/
theorem example_4_4_codes (hF : Fintype.card F = 2) {α₁ α₂ : L}
    (hα₁ : IsPrimitiveRoot α₁ 3) (hα₂ : IsPrimitiveRoot α₂ 55)
    {C : CyclicIdealCode F 55}
    (hC : definingSet1D α₂ C = qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55)) :
    let C3 := multipliedCode F 3 (α₁, α₂) C
    C = bchCode1D F 55 α₂ 13 7 ∧ Module.finrank F C = 25 ∧
      C3 = bchCode2D F 3 55 (α₁, α₂) {1} (fun _ ↦ 7) (fun _ ↦ 13) ∧
      strongApparentDistCodeAt2D (α₁, α₂) C3 = 7 ∧ strongApparentDistCode2D L C3 = 7 ∧
      Module.finrank F C3 = 75 ∧
      definingSet2D (α₁, α₂) C3 = multipliedDefiningSet 3 (definingSet1D α₂ C) ∧
      7 ≤ minDist2D C3 := by
  have hcop_3 : Nat.Coprime 3 (Fintype.card F) := by rw [hF]; decide
  have hcop_55 : Nat.Coprime 55 (Fintype.card F) := by rw [hF]; decide
  have hα : IsBivariatePrimitiveRoot 3 55 (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def 3 55 (α₁, α₂)).mpr ⟨hα₁, hα₂⟩
  have h44 := example_4_4_definingSet_and_params; dsimp only at h44
  have hC_bch : C = bchCode1D F 55 α₂ 13 7 := by
    rw [← codeOfDefiningSet1D_definingSet1D hα₂ hcop_55 C, hC, h44.1, bchCode1D_def, hF]
  have hfinC : Module.finrank F C = 25 := by
    rw [(finrank_cyclicIdealCode hα₂ hcop_55 C).2.1, hC, h44.2.1]
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    have huniv : definingSet1D α₂ C = Finset.univ := Finset.ext fun a ↦ by
      simp [mem_definingSet1D_iff, hbot, evalAtRoot1D_zero]
    have hc := congr_arg Finset.card (hC.symm.trans huniv)
    rw [h44.2.1, Finset.card_univ, ZMod.card] at hc; exact absurd hc (by decide)
  have h_at_α₂ : strongApparentDistCodeAt1D α₂ C = 7 := by
    rw [strongApparentDistCodeAt1D_eq_strongApparentDistVec hα₂ hcop_55 hC_ne, hC, h44.2.2.2.2.1]
  have h_le_7 : ∀ β : L, IsPrimitiveRoot β 55 → strongApparentDistCodeAt1D β C ≤ 7 := fun β hβ ↦ by
    obtain ⟨u, hu⟩ := exists_zmodPow_eq_of_pow_eq_one hα₂ hβ.pow_eq_one
    obtain ⟨v, hv⟩ := exists_zmodPow_eq_of_pow_eq_one hβ hα₂.pow_eq_one
    have huv : u * v = 1 := zmodPow_injective hα₂ (by
      rw [← zmodPow_zmodPow hα₂.pow_eq_one, hu, hv, zmodPow_def,
        show (1 : ZMod 55).val = 1 from by decide, pow_one])
    have hu_cop : Nat.Coprime u.val 55 := (ZMod.isUnit_iff_coprime u.val 55).mp (by
      rw [ZMod.natCast_zmod_val]; exact isUnit_iff_exists_inv.mpr ⟨v, huv⟩)
    have hmemβ : ∀ x : ZMod 55, x ∈ definingSet1D β C ↔ u * x ∈ definingSet1D α₂ C := fun x ↦ by
      rw [mem_definingSet1D_iff, mem_definingSet1D_iff, ← hu]
      simp_rw [evalAtRoot1D_zmodPow hα₂.pow_eq_one _ u x]
    rw [strongApparentDistCodeAt1D_eq_strongApparentDistVec hβ hcop_55 hC_ne,
      strongApparentDistVec_of_ne_zero
        (affordedVector1D_ne_zero_of_ne_univ ℕ (definingSet1D_ne_univ_of_ne_bot hβ hcop_55 hC_ne))]
    refine Finset.sup_le fun b _ ↦ ?_
    have hle6 : consecZeroLen1D (affordedVector1D ℕ (definingSet1D β C)) b ≤ 6 := by
      by_contra hgt; push Not at hgt
      obtain ⟨j, hj_lt, hj⟩ := example44_no_seven_consec_all_units u hu_cop b
      have h0 := apply_add_eq_zero_of_lt_consecZeroLen1D (lt_of_lt_of_le hj_lt hgt)
      rw [affordedVector1D_apply] at h0
      have hmem_b : b + (j : ZMod 55) ∈ definingSet1D β C := by by_contra hnot; simp [hnot] at h0
      have hp := (mem_example44D_iff_pred _).mp (hC ▸ (hmemβ _).mp hmem_b)
      rw [hp] at hj; exact Bool.noConfusion hj
    omega
  have h_sd1D : strongApparentDistCode1D L C = 7 := le_antisymm (by
    rw [strongApparentDistCode1D_def]
    refine csSup_le ⟨_, ⟨α₂, hα₂, rfl⟩⟩ ?_; rintro _ ⟨β, hβ, rfl⟩; exact h_le_7 β hβ)
    (h_at_α₂ ▸ strongApparentDistCodeAt1D_le_strongApparentDistCode1D hα₂)
  have hα₂_opt : α₂ ∈ optimizedRoots1D L C :=
    mem_optimizedRoots1D_iff.mpr ⟨hα₂, by rw [h_sd1D, h_at_α₂]⟩
  have hthm := multipliedCode_strongApparentDist_and_finrank hα₁ hα₂_opt hcop_3 hcop_55 hC_ne
  have h_sd2D : strongApparentDistCode2D L (multipliedCode F 3 (α₁, α₂) C) = 7 := by
    rw [hthm.2.1, h_sd1D]
  dsimp only
  refine ⟨hC_bch, hfinC, by rw [hC_bch, multipliedCode_bchCode1D hα₂ hcop_3 hcop_55 13 7],
    by rw [hthm.1, h_sd1D], h_sd2D, by rw [hthm.2.2, hfinC],
    definingSet2D_multipliedCode hα hcop_3 hcop_55 C, ?_⟩
  rw [← h_sd2D]; exact strongApparentDistCode2D_le_minDist2D hcop_3 hcop_55 _

/-- Concrete non-vacuity witness for Example 4.4 over $F = \mathbb{F}_2$ and
$L = \mathrm{GaloisField}\ 2\ 20$. -/
theorem exists_example_4_4_witness :
    let F := ZMod 2
    let L := GaloisField 2 20
    ∃ (α₁ α₂ : L) (C : CyclicIdealCode F 55),
      IsPrimitiveRoot α₁ 3 ∧ IsPrimitiveRoot α₂ 55 ∧
      definingSet1D α₂ C = qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55) ∧
      let C3 := multipliedCode F 3 (α₁, α₂) C
      C = bchCode1D F 55 α₂ 13 7 ∧ Module.finrank F C = 25 ∧
        C3 = bchCode2D F 3 55 (α₁, α₂) {1} (fun _ ↦ 7) (fun _ ↦ 13) ∧
        strongApparentDistCodeAt2D (α₁, α₂) C3 = 7 ∧ strongApparentDistCode2D L C3 = 7 ∧
        Module.finrank F C3 = 75 ∧
        definingSet2D (α₁, α₂) C3 = multipliedDefiningSet 3 (definingSet1D α₂ C) ∧
        7 ≤ minDist2D C3 := by
  let F := ZMod 2
  let L := GaloisField 2 20
  have hcardL : Nat.card L = 2 ^ 20 := GaloisField.card 2 20 (by decide)
  obtain ⟨α₁, hα₁⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one L (k := 3) (by decide)
    (by rw [hcardL]; decide)
  obtain ⟨α₂, hα₂⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one L (k := 55) (by decide)
    (by rw [hcardL]; decide)
  have hF : Fintype.card F = 2 := ZMod.card 2
  have hcop55 : Nat.Coprime 55 (Fintype.card F) := by rw [hF]; decide
  let D : Finset (ZMod 55) := qOrbit1D 2 (1 : ZMod 55) ∪ qOrbit1D 2 (5 : ZMod 55)
  let C : CyclicIdealCode F 55 := codeOfDefiningSet1D F α₂ D
  have hD_eq : D = bchDefiningSet1D 2 55 13 7 := example_4_4_definingSet_and_params.1
  have hD_closed : IsQOrbitClosed1D (Fintype.card F) D := by
    rw [hF, hD_eq]
    exact isQOrbitClosed1D_bchDefiningSet1D 2 13 7
  have hC : definingSet1D α₂ C = D := definingSet1D_codeOfDefiningSet1D hα₂ hcop55 hD_closed
  exact ⟨α₁, α₂, C, hα₁, hα₂, hC, example_4_4_codes hF hα₁ hα₂ hC⟩

end Theorem42

end Papers.arxiv_2402_04295
