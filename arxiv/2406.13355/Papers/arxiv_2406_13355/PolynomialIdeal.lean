module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2406_13355.Subcodes

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Existence, Density, and Polynomial Ideal Constructions of Dually QMDS Codes

This module formalizes Section 4 (`\label{sec density}`) of `arXiv:2406.13355v1`, proving the
DeMillo–Lipton–Schwartz–Zippel zero-locus bound, existence and asymptotic density of dually QMDS
codes over sufficiently large finite fields, the QMDS property of generalized polynomial ideal
codes, and the exact duality theorem for polynomial ideal codes together with a counterexample to
the literal subscript `k` in the source statement.

## Main declarations

* `schwartzZippel_ncard_zeroLocus`, `schwartzZippel_ncard_zeroLocus_fintype`: zero-locus
  cardinality upper bound for nonzero multivariate polynomials over finite integral domains
  (Lemma 22, `\label{sz}`).
* `duallyQMDSDensityBound`, `codeOfGeneratorMatrix`, `duallyQMDS_matrix_density`,
  `duallyQMDS_fullRank_matrix_density`, `exists_isDuallyQMDS`: existence of dually QMDS codes of
  parameters `[n, r, k, n - ⌈k/r⌉ + 1]` and explicit lower bounds on the fraction of generator
  matrices producing dually QMDS codes (Proposition 23, `\label{22}`).
* `tendsto_duallyQMDS_density`: asymptotic density `→ 1` of dually QMDS codes as `q → ∞`
  (Corollary 24, `\label{cor density}`).
* `polyIdealMap`, `polynomialIdealCode`, `genPolynomialIdealCode`: polynomial ideal codes and
  generalized polynomial ideal codes (Definition 27, `\label{def pi codes}`).
* `finrank_genPolynomialIdealCode`, `isQMDS_genPolynomialIdealCode`: dimension and QMDS property of
  generalized polynomial ideal codes (Theorem 2, `\label{th polynomial ideal qmds}`).
* `foldedDual_genPolynomialIdealCode`, `foldedDual_genPolynomialIdealCode_split`,
  `not_literal_theorem31_counterexample`: Euclidean dual of a generalized polynomial ideal code
  has dimension parameter `r * n - k` (repaired Theorem 3, `\label{th polynomial ideal duals}`),
  and concrete disproof over any field of characteristic `≠ 2` (e.g. `ZMod 3`) of the literal
  subscript `k`.
* `isDuallyQMDS_genPolynomialIdealCode`, `isDuallyQMDS_genPolynomialIdealCode_split`: generalized
  polynomial ideal codes are dually QMDS for `1 ≤ k < r * n` (Corollary 28,
  `\label{cor PI are dually qmds}`).

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Section 4
  (`\label{sec density}`):
  * Lemma 22 (`\label{sz}`), Proposition 23 (`\label{22}`), Corollary 24 (`\label{cor density}`),
    Definition 27 (`\label{def pi codes}`), Theorem 2 (`\label{th polynomial ideal qmds}`),
    Theorem 3 (`\label{th polynomial ideal duals}`, repaired from subscript `k` to `r * n - k`),
    Corollary 28 (`\label{cor PI are dually qmds}`).
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. DeMillo–Lipton–Schwartz–Zippel bound (Lemma 22, `\label{sz}`) -/

section SchwartzZippel

/-- **DeMillo–Lipton–Schwartz–Zippel Lemma (Lemma 22, `\label{sz}`)**: a nonzero multivariate
polynomial `F : MvPolynomial (Fin m) K` (`1 ≤ m`) over a finite integral domain `K` vanishes on at
most `F.totalDegree * (Fintype.card K) ^ (m - 1)` points of `Fin m → K`. -/
theorem schwartzZippel_ncard_zeroLocus {K : Type*} [CommRing K] [IsDomain K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) {F : MvPolynomial (Fin m) K} (hF : F ≠ 0) :
    {a : Fin m → K | MvPolynomial.eval a F = 0}.ncard ≤
      F.totalDegree * (Fintype.card K) ^ (m - 1) := by
  classical
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := K) (n := m) hF Finset.univ
  have hpi : (Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset K)) = Finset.univ := by
    ext f; simp
  rw [hpi, Finset.card_univ] at hsz
  have hq : (0 : ℚ≥0) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (Fintype.card K : ℚ≥0) ^ m =
      (Fintype.card K : ℚ≥0) ^ (m - 1) * (Fintype.card K : ℚ≥0) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hpow, div_le_div_iff₀ (mul_pos (pow_pos hq _) hq) hq] at hsz
  have hmul : ((Finset.univ.filter fun a : Fin m → K ↦ MvPolynomial.eval a F = 0).card : ℚ≥0) ≤
      (F.totalDegree : ℚ≥0) * (Fintype.card K : ℚ≥0) ^ (m - 1) :=
    le_of_mul_le_mul_right (hsz.trans_eq (by ring)) hq
  have hnat : (Finset.univ.filter fun a : Fin m → K ↦ MvPolynomial.eval a F = 0).card ≤
      F.totalDegree * (Fintype.card K) ^ (m - 1) := by exact_mod_cast hmul
  have hncard : {a : Fin m → K | MvPolynomial.eval a F = 0}.ncard =
      (Finset.univ.filter fun a : Fin m → K ↦ MvPolynomial.eval a F = 0).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext a; simp
  rwa [hncard]

/-- Zero-locus cardinality bound transported to any nonempty finite variable type `σ`. -/
theorem schwartzZippel_ncard_zeroLocus_fintype {K σ : Type*} [CommRing K] [IsDomain K]
    [Fintype K] [Fintype σ] [Nonempty σ] {F : MvPolynomial σ K} (hF : F ≠ 0) :
    {a : σ → K | MvPolynomial.eval a F = 0}.ncard ≤
      F.totalDegree * (Fintype.card K) ^ (Fintype.card σ - 1) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let F' : MvPolynomial (Fin (Fintype.card σ)) K := MvPolynomial.renameEquiv K e F
  have hF' : F' ≠ 0 := (MvPolynomial.renameEquiv K e).map_ne_zero_iff.mpr hF
  have hbij : {a : σ → K | MvPolynomial.eval a F = 0}.ncard =
      {b : Fin (Fintype.card σ) → K | MvPolynomial.eval b F' = 0}.ncard := by
    refine Set.ncard_congr (fun a _ ↦ a ∘ e.symm) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      (fun b hb ↦ ⟨b ∘ e, ?_, by ext i; simp⟩)
    · simp only [Set.mem_ofPred_eq, F', MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
      change MvPolynomial.eval ((a ∘ e.symm) ∘ e) F = 0
      rwa [show (a ∘ e.symm) ∘ e = a by ext x; simp]
    · ext x; simpa using congrFun h (e x)
    · simpa [F', MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] using hb
  rw [hbij, ← MvPolynomial.totalDegree_renameEquiv e F]
  exact schwartzZippel_ncard_zeroLocus (K := K) Fintype.card_pos hF'

end SchwartzZippel

/-! ### 2. Existence and density of dually QMDS codes (Proposition 23 & Corollary 24) -/

section ExistenceAndDensity

/-- Explicit degree bound `C(n, r, k)` from Proposition 23 (`\label{22}`):
`k * choose(n, ⌈k/r⌉) * choose(r * ⌈k/r⌉, k) +
r * ⌊k/r⌋ * choose(n, ⌊k/r⌋) * choose(k, r * ⌊k/r⌋)`. -/
def duallyQMDSDensityBound (n r k : ℕ) : ℕ :=
  k * (n.choose ((k + r - 1) / r)) * ((r * ((k + r - 1) / r)).choose k) +
    r * (k / r) * (n.choose (k / r)) * (k.choose (r * (k / r)))

/-- Definitional equation for `duallyQMDSDensityBound`. -/
theorem duallyQMDSDensityBound_def (n r k : ℕ) :
    duallyQMDSDensityBound n r k =
      k * (n.choose ((k + r - 1) / r)) * ((r * ((k + r - 1) / r)).choose k) +
        r * (k / r) * (n.choose (k / r)) * (k.choose (r * (k / r))) := rfl

/-- The folded linear code in `Fin n → (Fin r → F)` generated by the rows of `G`. -/
noncomputable def codeOfGeneratorMatrix {F : Type*} [Field F] {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) F) : LinearArrayCode F (Fin n) (Fin r) :=
  G.generatedBy.comap (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap

/-- Flattening `codeOfGeneratorMatrix G` recovers the row space `G.generatedBy`. -/
@[simp]
theorem flattenCode_codeOfGeneratorMatrix {F : Type*} [Field F] {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) F) :
    flattenCode (codeOfGeneratorMatrix G) = G.generatedBy := by
  rw [flattenCode_def, codeOfGeneratorMatrix,
    Submodule.map_comap_eq_of_surjective (arrayFlattenLinearEquiv F (Fin n) (Fin r)).surjective]

/-- `G` is a folded generator matrix of `codeOfGeneratorMatrix G`. -/
theorem isFoldedGeneratorMatrix_codeOfGeneratorMatrix {F : Type*} [Field F] {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) F) :
    IsFoldedGeneratorMatrix G (codeOfGeneratorMatrix G) := by
  rw [isFoldedGeneratorMatrix_def, flattenCode_codeOfGeneratorMatrix]

private lemma totalDegree_prod_le {ι R σ : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def symbolicBlockMinor {F : Type*} [Field F] {n r k m : ℕ}
    {I : Finset (Fin n)} (rowIdx : Fin m → Fin k) (colIdx : Fin m → I × Fin r) :
    MvPolynomial (Fin k × (Fin n × Fin r)) F :=
  (Matrix.of fun a b : Fin m ↦
    MvPolynomial.X (rowIdx a, ((colIdx b).1.1, (colIdx b).2))).det

private lemma totalDegree_symbolicBlockMinor_le {F : Type*} [Field F] {n r k m : ℕ}
    {I : Finset (Fin n)} (rowIdx : Fin m → Fin k) (colIdx : Fin m → I × Fin r) :
    (symbolicBlockMinor (F := F) rowIdx colIdx).totalDegree ≤ m := by
  classical
  rw [symbolicBlockMinor, Matrix.det_apply]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin m)),
      (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ a : Fin m,
        (MvPolynomial.X (rowIdx (σ a), ((colIdx a).1.1, (colIdx a).2)) :
          MvPolynomial (Fin k × (Fin n × Fin r)) F)).totalDegree ≤ m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      rw [Finset.sum_insert hσ]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (totalDegree_prod_le _ _).trans ?_
      calc ∑ a : Fin m, (MvPolynomial.X (rowIdx (σ a), ((colIdx a).1.1, (colIdx a).2)) :
            MvPolynomial (Fin k × (Fin n × Fin r)) F).totalDegree
          ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun a _ ↦ by simp
        _ = m := by simp
  exact hsum Finset.univ

private lemma symbolicBlockMinor_ne_zero {F : Type*} [Field F] {n r k m : ℕ}
    {I : Finset (Fin n)} {rowIdx : Fin m → Fin k} {colIdx : Fin m → I × Fin r}
    (hrow : Function.Injective rowIdx) (hcol : Function.Injective colIdx) :
    symbolicBlockMinor (F := F) rowIdx colIdx ≠ 0 := by
  classical
  let assign : Fin k × (Fin n × Fin r) → F := fun q ↦
    if ∃ b : Fin m, q.1 = rowIdx b ∧ q.2 = ((colIdx b).1.1, (colIdx b).2) then 1 else 0
  have heval : MvPolynomial.eval assign (symbolicBlockMinor rowIdx colIdx) = 1 := by
    rw [symbolicBlockMinor, RingHom.map_det]
    have hmat : ((MvPolynomial.eval assign).mapMatrix
        (Matrix.of fun a b : Fin m ↦
          MvPolynomial.X (rowIdx a, ((colIdx b).1.1, (colIdx b).2)))) = 1 := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        MvPolynomial.eval_X, Matrix.one_apply, assign]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨a, rfl, rfl⟩)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      · have hno : ¬ ∃ c : Fin m, rowIdx a = rowIdx c ∧
            ((colIdx b).1.1, (colIdx b).2) = ((colIdx c).1.1, (colIdx c).2) := by
          rintro ⟨c, hr, hc⟩
          have hac : a = c := @hrow a c hr
          have heq : colIdx b = colIdx c := by
            ext
            · exact congrArg Fin.val (Prod.mk.inj hc).1
            · exact congrArg Fin.val (Prod.mk.inj hc).2
          have hbc : b = c := @hcol b c heq
          exact hab (hac.trans hbc.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hno h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
    rw [hmat, Matrix.det_one]
  intro h0
  rw [h0, map_zero] at heval
  exact zero_ne_one heval

private lemma rank_blockCols_eq_of_eval_minor_ne_zero {F : Type*} [Field F] {n r k m : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) F) (I : Finset (Fin n))
    (hmk : m ≤ k) (hmI : I.card * r = m)
    (hminor : ∀ (R : Finset (Fin k)) (C : Finset (I × Fin r))
      (hR : R.card = m) (hC : C.card = m),
      MvPolynomial.eval (fun q ↦ G q.1 q.2)
        (symbolicBlockMinor (fun a ↦ (R.equivFin.symm (finCongr hR.symm a)).1)
          (fun b ↦ (C.equivFin.symm (finCongr hC.symm b)).1)) ≠ 0) :
    (blockCols G I).rank = m := by
  have hRk : m ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hmk
  have hCI_card : Fintype.card (I × Fin r) = m := by
    simp [Fintype.card_prod, Fintype.card_coe, hmI]
  obtain ⟨R, -, hR⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k))) hRk
  obtain ⟨C, -, hC⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (I × Fin r))) hCI_card.ge
  let rowIdx : Fin m → Fin k := fun a ↦ (R.equivFin.symm (finCongr hR.symm a)).1
  let colIdx : Fin m → I × Fin r := fun b ↦ (C.equivFin.symm (finCongr hC.symm b)).1
  let S : Matrix (Fin m) (Fin m) F := (blockCols G I).submatrix rowIdx colIdx
  have hS_det : S.det ≠ 0 := by
    have hm_ne := hminor R C hR hC
    rw [symbolicBlockMinor, RingHom.map_det] at hm_ne
    have hmat : ((MvPolynomial.eval fun q ↦ G q.1 q.2).mapMatrix
        (Matrix.of fun a b ↦
          MvPolynomial.X (rowIdx a, ((colIdx b).1.1, (colIdx b).2)))) = S := by
      ext a b; simp [S, blockCols_apply]
    rwa [hmat] at hm_ne
  have hS_rk : S.rank = m := by simpa using Matrix.rank_of_det_ne_zero hS_det
  apply le_antisymm
  · exact (Matrix.rank_le_card_width (blockCols G I)).trans hCI_card.le
  · calc m = S.rank := hS_rk.symm
      _ ≤ (blockCols G I).rank := Matrix.rank_submatrix_le _ _ _

private lemma exists_duallyQMDS_annihilator_poly (F : Type*) [Field F] {n r k : ℕ}
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n) :
    ∃ P : MvPolynomial (Fin k × (Fin n × Fin r)) F,
      P ≠ 0 ∧ P.totalDegree ≤ duallyQMDSDensityBound n r k ∧
      ∀ G : Matrix (Fin k) (Fin n × Fin r) F,
        MvPolynomial.eval (fun q ↦ G q.1 q.2) P ≠ 0 →
        G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G) := by
  classical
  let s₁ : ℕ := (k + r - 1) / r
  let s₂ : ℕ := k / r
  let m₂ : ℕ := r * s₂
  have hs₁_le_n : s₁ ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]; have hnr : n * r = r * n := Nat.mul_comm n r; omega
  have hk_le_rs₁ : k ≤ r * s₁ := by
    have hdiv : k + r - 1 < r * (s₁ + 1) := Nat.lt_mul_div_succ (k + r - 1) hr
    have hr1 : r * (s₁ + 1) = r * s₁ + r := Nat.mul_succ r s₁
    omega
  have hs₂_le_n : s₂ ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]; have hnr : n * r = r * n := Nat.mul_comm n r; omega
  have hm₂_le_k : m₂ ≤ k := Nat.mul_div_le k r
  let blocks₁ := Finset.powersetCard s₁ (Finset.univ : Finset (Fin n))
  let cols₁ (I : Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (I × Fin r))
  let blocks₂ := Finset.powersetCard s₂ (Finset.univ : Finset (Fin n))
  let rows₂ := Finset.powersetCard m₂ (Finset.univ : Finset (Fin k))
  let cols₂ (I : Finset (Fin n)) := Finset.powersetCard m₂ (Finset.univ : Finset (I × Fin r))
  let minor₁ {I : Finset (Fin n)} (C : Finset (I × Fin r)) :
      MvPolynomial (Fin k × (Fin n × Fin r)) F :=
    if hC : C.card = k then
      symbolicBlockMinor (fun a : Fin k ↦ a)
        (fun b : Fin k ↦ (C.equivFin.symm (finCongr hC.symm b)).1)
    else 1
  let minor₂ {I : Finset (Fin n)} (R : Finset (Fin k)) (C : Finset (I × Fin r)) :
      MvPolynomial (Fin k × (Fin n × Fin r)) F :=
    if hRC : R.card = m₂ ∧ C.card = m₂ then
      symbolicBlockMinor (fun a : Fin m₂ ↦ (R.equivFin.symm (finCongr hRC.1.symm a)).1)
        (fun b : Fin m₂ ↦ (C.equivFin.symm (finCongr hRC.2.symm b)).1)
    else 1
  have hminor₁_eq : ∀ {I : Finset (Fin n)} (C : Finset (I × Fin r)) (hCc : C.card = k),
      minor₁ C = symbolicBlockMinor (fun a : Fin k ↦ a)
        (fun b : Fin k ↦ (C.equivFin.symm (finCongr hCc.symm b)).1) := by
    intro I C hCc
    dsimp only [minor₁]
    split_ifs
    rfl
  have hminor₂_eq : ∀ {I : Finset (Fin n)} (R : Finset (Fin k)) (C : Finset (I × Fin r))
      (hRc : R.card = m₂) (hCc : C.card = m₂),
      minor₂ R C = symbolicBlockMinor (fun a : Fin m₂ ↦ (R.equivFin.symm (finCongr hRc.symm a)).1)
        (fun b : Fin m₂ ↦ (C.equivFin.symm (finCongr hCc.symm b)).1) := by
    intro I R C hRc hCc
    dsimp only [minor₂]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨hRc, hCc⟩)
  let P₁ : MvPolynomial (Fin k × (Fin n × Fin r)) F :=
    ∏ I ∈ blocks₁, ∏ C ∈ cols₁ I, minor₁ C
  let P₂ : MvPolynomial (Fin k × (Fin n × Fin r)) F :=
    ∏ I ∈ blocks₂, ∏ R ∈ rows₂, ∏ C ∈ cols₂ I, minor₂ R C
  refine ⟨P₁ * P₂, ?_, ?_, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun I _ ↦
      Finset.prod_ne_zero_iff.mpr fun C hC ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun I _ ↦ Finset.prod_ne_zero_iff.mpr fun R hR ↦
        Finset.prod_ne_zero_iff.mpr fun C hC ↦ ?_)
    · have hCc : C.card = k := (Finset.mem_powersetCard.mp hC).2
      rw [hminor₁_eq C hCc]
      exact symbolicBlockMinor_ne_zero Function.injective_id
        (Subtype.val_injective.comp (C.equivFin.symm.injective.comp (finCongr hCc.symm).injective))
    · have hRc : R.card = m₂ := (Finset.mem_powersetCard.mp hR).2
      have hCc : C.card = m₂ := (Finset.mem_powersetCard.mp hC).2
      rw [hminor₂_eq R C hRc hCc]
      exact symbolicBlockMinor_ne_zero
        (Subtype.val_injective.comp (R.equivFin.symm.injective.comp (finCongr hRc.symm).injective))
        (Subtype.val_injective.comp (C.equivFin.symm.injective.comp (finCongr hCc.symm).injective))
  · have hdeg₁ : P₁.totalDegree ≤ k * n.choose s₁ * (r * s₁).choose k := by
      refine (totalDegree_prod_le _ _).trans ?_
      calc ∑ I ∈ blocks₁, (∏ C ∈ cols₁ I, minor₁ C).totalDegree
          ≤ ∑ I ∈ blocks₁, ∑ C ∈ cols₁ I, k := by
            refine Finset.sum_le_sum fun I _ ↦ (totalDegree_prod_le _ _).trans ?_
            refine Finset.sum_le_sum fun C hC ↦ ?_
            rw [hminor₁_eq C (Finset.mem_powersetCard.mp hC).2]
            exact totalDegree_symbolicBlockMinor_le _ _
        _ = ∑ I ∈ blocks₁, (r * s₁).choose k * k := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            have hIc : I.card = s₁ := (Finset.mem_powersetCard.mp hI).2
            simp [cols₁, Finset.card_powersetCard, Fintype.card_prod, hIc, mul_comm]
        _ = k * n.choose s₁ * (r * s₁).choose k := by
            simp only [blocks₁, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]; ring
    have hdeg₂ : P₂.totalDegree ≤ r * s₂ * n.choose s₂ * k.choose m₂ := by
      refine (totalDegree_prod_le _ _).trans ?_
      calc ∑ I ∈ blocks₂, (∏ R ∈ rows₂, ∏ C ∈ cols₂ I, minor₂ R C).totalDegree
          ≤ ∑ I ∈ blocks₂, ∑ R ∈ rows₂, ∑ C ∈ cols₂ I, m₂ := by
            refine Finset.sum_le_sum fun I _ ↦ (totalDegree_prod_le _ _).trans ?_
            refine Finset.sum_le_sum fun R hR ↦ (totalDegree_prod_le _ _).trans ?_
            refine Finset.sum_le_sum fun C hC ↦ ?_
            rw [hminor₂_eq R C (Finset.mem_powersetCard.mp hR).2 (Finset.mem_powersetCard.mp hC).2]
            exact totalDegree_symbolicBlockMinor_le _ _
        _ = ∑ I ∈ blocks₂, k.choose m₂ * (1 * m₂) := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            have hIc : I.card = s₂ := (Finset.mem_powersetCard.mp hI).2
            have hcol_card : (cols₂ I).card = 1 := by
              have hprod : Fintype.card (I × Fin r) = m₂ := by
                simp [Fintype.card_prod, hIc, m₂, mul_comm]
              simp [cols₂, Finset.card_powersetCard, hprod]
            simp [rows₂, Finset.card_powersetCard, hcol_card]
        _ = r * s₂ * n.choose s₂ * k.choose m₂ := by
            simp only [blocks₂, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, m₂]; ring
    exact (MvPolynomial.totalDegree_mul P₁ P₂).trans (Nat.add_le_add hdeg₁ hdeg₂)
  · intro G hG
    rw [map_mul, mul_ne_zero_iff] at hG
    rcases hG with ⟨hG₁, hG₂⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at hG₁ hG₂
    have hblk₁ : ∀ I : Finset (Fin n), I.card = s₁ → (blockCols G I).rank = k := by
      intro I hI
      have hCI := hG₁ I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
      rw [map_prod, Finset.prod_ne_zero_iff] at hCI
      have hkI : k ≤ Fintype.card (I × Fin r) := by
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hI]
        rw [mul_comm]; exact hk_le_rs₁
      obtain ⟨C, -, hC⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (I × Fin r))) hkI
      have hC_ne := hCI C (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hC⟩)
      rw [hminor₁_eq C hC, symbolicBlockMinor, RingHom.map_det] at hC_ne
      let colIdx : Fin k → I × Fin r := fun b ↦ (C.equivFin.symm (finCongr hC.symm b)).1
      let S : Matrix (Fin k) (Fin k) F := (blockCols G I).submatrix id colIdx
      have hS_det : S.det ≠ 0 := by
        have hmat : ((MvPolynomial.eval fun q ↦ G q.1 q.2).mapMatrix
            (Matrix.of fun a b : Fin k ↦
              MvPolynomial.X (a, ((colIdx b).1.1, (colIdx b).2)))) = S := by
          ext a b; simp [S, blockCols_apply]
        rwa [hmat] at hC_ne
      have hS_rk : S.rank = k := by simpa using Matrix.rank_of_det_ne_zero hS_det
      exact le_antisymm (by simpa using Matrix.rank_le_card_height (blockCols G I))
        (hS_rk.symm.trans_le (Matrix.rank_submatrix_le _ _ _))
    have hblk₂ : ∀ I : Finset (Fin n), I.card = s₂ → (blockCols G I).rank = m₂ := by
      intro I hI
      have hRI := hG₂ I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
      rw [map_prod, Finset.prod_ne_zero_iff] at hRI
      refine rank_blockCols_eq_of_eval_minor_ne_zero G I hm₂_le_k (by simp [hI, m₂, mul_comm]) ?_
      intro R C hR hC
      have hCR := hRI R (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩)
      rw [map_prod, Finset.prod_ne_zero_iff] at hCR
      have hC_ne := hCR C (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hC⟩)
      rwa [hminor₂_eq R C hR hC] at hC_ne
    obtain ⟨I₀, -, hI₀⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hs₁_le_n)
    have hGrk : G.rank = k := le_antisymm (by simpa using Matrix.rank_le_card_height G)
      ((hblk₁ I₀ hI₀).symm.trans_le (Matrix.rank_submatrix_le _ _ _))
    let C := codeOfGeneratorMatrix G
    have hGC : IsFoldedGeneratorMatrix G C := isFoldedGeneratorMatrix_codeOfGeneratorMatrix G
    have hCdim : Module.finrank F C = k := hGC.rank_eq.symm.trans hGrk
    have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hCdim; omega
    have hCdual_ne : foldedDual C ≠ ⊥ := fun hbot ↦ by
      have h := finrank_foldedDual C; rw [hbot, finrank_bot, hCdim] at h; omega
    have hceil : (k - 1) / r + 1 = s₁ := by
      have hnum : k + r - 1 = (k - 1) + 1 * r := by omega
      dsimp only [s₁]
      rw [hnum, Nat.add_mul_div_right _ _ hr]
    refine ⟨hGrk, ?_⟩
    rw [isDuallyQMDS_iff_forall_blockCols_gen_rank hGC hCdim hr hCne hCdual_ne, hCdim, hceil]
    exact ⟨hblk₁, hblk₂⟩

/-- **Proposition 23, Item 2 (uniform matrix density, `\label{22}`)**: over a finite field `F`, the
fraction of `k × (rn)` matrices that have rank `k` and generate a dually QMDS code is at least
`1 - duallyQMDSDensityBound n r k / Fintype.card F`. -/
theorem duallyQMDS_matrix_density (F : Type*) [Field F] [Fintype F] {n r k : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n) :
    1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) ≤
      ({G : Matrix (Fin k) (Fin n × Fin r) F |
          G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}.ncard : ℚ) /
        (Fintype.card F : ℚ) ^ (k * r * n) := by
  classical
  obtain ⟨P, hP_ne, hP_deg, hP_good⟩ := exists_duallyQMDS_annihilator_poly F hr hk1 hk2
  have hne_idx : Nonempty (Fin k × (Fin n × Fin r)) := ⟨(⟨0, hk1⟩, (⟨0, hn⟩, ⟨0, hr⟩))⟩
  have hcard_idx : Fintype.card (Fin k × (Fin n × Fin r)) = k * r * n := by
    simp [Fintype.card_prod]; ring
  have hsz := schwartzZippel_ncard_zeroLocus_fintype (K := F) hP_ne
  rw [hcard_idx] at hsz
  let Z : Set (Matrix (Fin k) (Fin n × Fin r) F) :=
    {G | MvPolynomial.eval (fun q ↦ G q.1 q.2) P = 0}
  let Good : Set (Matrix (Fin k) (Fin n × Fin r) F) :=
    {G | G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}
  change _ ≤ (Good.ncard : ℚ) / _
  have hZ_ncard : Z.ncard ≤ duallyQMDSDensityBound n r k * (Fintype.card F) ^ (k * r * n - 1) := by
    have hbij : Z.ncard =
        {a : Fin k × (Fin n × Fin r) → F | MvPolynomial.eval a P = 0}.ncard :=
      Set.ncard_congr (fun G _ q ↦ G q.1 q.2) (fun _ hG ↦ hG)
        (fun _ _ _ _ h ↦ by ext i j; exact congrFun h (i, j))
        (fun a ha ↦ ⟨Matrix.of fun i j ↦ a (i, j), ha, by ext ⟨i, j⟩; rfl⟩)
    rw [hbij]
    exact hsz.trans (Nat.mul_le_mul_right _ hP_deg)
  have hcompl : Goodᶜ ⊆ Z := fun G hG ↦ by_contra fun hP0 ↦ hG (hP_good G hP0)
  have hgood_compl : Good.ncard + Goodᶜ.ncard = (Fintype.card F) ^ (k * r * n) := by
    have h := Set.ncard_add_ncard_compl Good
    rw [Nat.card_eq_fintype_card] at h
    change Good.ncard + Goodᶜ.ncard = Fintype.card (Fin k → Fin n × Fin r → F) at h
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul] at h
    have hdim : n * r * k = k * r * n := by ring
    rwa [hdim] at h
  have hnat_bound : (Fintype.card F) ^ (k * r * n) ≤
      Good.ncard + duallyQMDSDensityBound n r k * (Fintype.card F) ^ (k * r * n - 1) := by
    have h1 := Set.ncard_le_ncard hcompl; omega
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ (k * r * n) := pow_pos hq_pos _
  have hkrn_pos : 1 ≤ k * r * n := Nat.mul_pos (Nat.mul_pos hk1 hr) hn
  have hq_bound : (Fintype.card F : ℚ) ^ (k * r * n) ≤
      (Good.ncard : ℚ) + (duallyQMDSDensityBound n r k : ℚ) *
        (Fintype.card F : ℚ) ^ (k * r * n - 1) := by exact_mod_cast hnat_bound
  have hdiv := div_le_div_of_nonneg_right hq_bound hpow_pos.le
  rw [div_self hpow_pos.ne', add_div] at hdiv
  have hterm : (duallyQMDSDensityBound n r k : ℚ) * (Fintype.card F : ℚ) ^ (k * r * n - 1) /
      (Fintype.card F : ℚ) ^ (k * r * n) =
      (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) := by
    have hpow_split : (Fintype.card F : ℚ) ^ (k * r * n) =
        (Fintype.card F : ℚ) * (Fintype.card F : ℚ) ^ (k * r * n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkrn_pos, pow_succ']
    rw [hpow_split, mul_div_mul_right _ _ (pow_ne_zero _ hq_pos.ne')]
  linarith

/-- **Proposition 23, Item 2 (full-rank matrix density, `\label{22}`)**: when
`duallyQMDSDensityBound n r k < Fintype.card F`, the fraction of full-rank `k × (rn)` matrices
generating a dually QMDS code is at least `1 - duallyQMDSDensityBound n r k / Fintype.card F`. -/
theorem duallyQMDS_fullRank_matrix_density (F : Type*) [Field F] [Fintype F] {n r k : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n)
    (hq : duallyQMDSDensityBound n r k < Fintype.card F) :
    1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) ≤
      ({G : Matrix (Fin k) (Fin n × Fin r) F |
          G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}.ncard : ℚ) /
        ({G : Matrix (Fin k) (Fin n × Fin r) F | G.rank = k}.ncard : ℚ) := by
  let Good : Set (Matrix (Fin k) (Fin n × Fin r) F) :=
    {G | G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}
  let Full : Set (Matrix (Fin k) (Fin n × Fin r) F) := {G | G.rank = k}
  change _ ≤ (Good.ncard : ℚ) / (Full.ncard : ℚ)
  have hFull_le : (Full.ncard : ℚ) ≤ (Fintype.card F : ℚ) ^ (k * r * n) := by
    have h : Full.ncard ≤ (Fintype.card F) ^ (k * r * n) := by
      calc Full.ncard ≤ (Set.univ : Set (Matrix (Fin k) (Fin n × Fin r) F)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ Full)
        _ = Nat.card (Matrix (Fin k) (Fin n × Fin r) F) := Set.ncard_univ _
        _ = Fintype.card (Fin k → Fin n × Fin r → F) := Nat.card_eq_fintype_card
        _ = (Fintype.card F) ^ (k * r * n) := by
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, ← pow_mul]
            congr 1; ring
    exact_mod_cast h
  have hdens : 1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) ≤
      (Good.ncard : ℚ) / (Fintype.card F : ℚ) ^ (k * r * n) :=
    duallyQMDS_matrix_density F hn hr hk1 hk2
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ (k * r * n) := pow_pos hq_pos _
  have hFull_pos : (0 : ℚ) < Full.ncard := by
    have hCq : (duallyQMDSDensityBound n r k : ℚ) < Fintype.card F := Nat.cast_lt.mpr hq
    have h1_pos : (0 : ℚ) < 1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) := by
      rw [sub_pos, div_lt_one hq_pos]; exact hCq
    have hGood_pos : (0 : ℚ) < Good.ncard := by
      by_contra hle; push Not at hle
      have h0 : (Good.ncard : ℚ) / (Fintype.card F : ℚ) ^ (k * r * n) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hpow_pos.le
      linarith
    have hGood_le_Full : (Good.ncard : ℚ) ≤ Full.ncard :=
      Nat.cast_le.mpr (Set.ncard_le_ncard fun _ hG ↦ hG.1)
    linarith
  calc 1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ)
      ≤ (Good.ncard : ℚ) / (Fintype.card F : ℚ) ^ (k * r * n) := hdens
    _ ≤ (Good.ncard : ℚ) / (Full.ncard : ℚ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFull_pos hFull_le

/-- **Proposition 23, Item 1 (existence of dually QMDS codes, `\label{22}`)**: for `1 ≤ n`,
`1 ≤ r`, `1 ≤ k < r * n`, and any finite field `F` with `duallyQMDSDensityBound n r k < |F|`,
there exists a dually QMDS code `C` of dimension `k` and minimum distance `n - (k - 1) / r`. -/
theorem exists_isDuallyQMDS (F : Type*) [Field F] [Fintype F] {n r k : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n)
    (hq : duallyQMDSDensityBound n r k < Fintype.card F) :
    ∃ C : LinearArrayCode F (Fin n) (Fin r),
      Module.finrank F C = k ∧ IsDuallyQMDS C ∧ foldedMinDist C = n - (k - 1) / r := by
  let Good : Set (Matrix (Fin k) (Fin n × Fin r) F) :=
    {G | G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}
  have hdens : 1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) ≤
      (Good.ncard : ℚ) / (Fintype.card F : ℚ) ^ (k * r * n) :=
    duallyQMDS_matrix_density F hn hr hk1 hk2
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ (k * r * n) := pow_pos hq_pos _
  have hCq : (duallyQMDSDensityBound n r k : ℚ) < Fintype.card F := Nat.cast_lt.mpr hq
  have hGood_pos : 0 < Good.ncard := by
    by_contra h0
    have hnc0 : (Good.ncard : ℚ) = 0 := by simp [Nat.eq_zero_of_not_pos h0]
    rw [hnc0, zero_div] at hdens
    have h1_pos : (0 : ℚ) < 1 - (duallyQMDSDensityBound n r k : ℚ) / (Fintype.card F : ℚ) := by
      rw [sub_pos, div_lt_one hq_pos]; exact hCq
    linarith
  obtain ⟨G, hG_rank, hG_dq⟩ := Set.nonempty_of_ncard_ne_zero hGood_pos.ne'
  let C := codeOfGeneratorMatrix G
  have hdim : Module.finrank F C = k :=
    (isFoldedGeneratorMatrix_codeOfGeneratorMatrix G).rank_eq.symm.trans hG_rank
  exact ⟨C, hdim, hG_dq, by rw [hG_dq.1.2.2, hdim]⟩

/-- **Corollary 24 (`\label{cor density}`)**: for fixed `1 ≤ n`, `1 ≤ r`, `1 ≤ k < r * n`, as the
finite field cardinality `q → ∞`, the fraction of full-rank `k × (rn)` matrices generating a
dually QMDS code tends to `1`. -/
theorem tendsto_duallyQMDS_density {n r k : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n) :
    ∀ ε : ℚ, 0 < ε → ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q ≤ Fintype.card F →
      1 - ε ≤ ({G : Matrix (Fin k) (Fin n × Fin r) F |
          G.rank = k ∧ IsDuallyQMDS (codeOfGeneratorMatrix G)}.ncard : ℚ) /
        ({G : Matrix (Fin k) (Fin n × Fin r) F | G.rank = k}.ncard : ℚ) := by
  intro ε hε
  let C := duallyQMDSDensityBound n r k
  refine ⟨Nat.ceil ((C : ℚ) / ε) + C + 1, fun F _ _ hQ ↦ ?_⟩
  have hdens := duallyQMDS_fullRank_matrix_density F hn hr hk1 hk2 (by omega)
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hceil_le : Nat.ceil ((C : ℚ) / ε) ≤ Fintype.card F := by omega
  have hceil : (C : ℚ) / ε ≤ Fintype.card F :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hdiv : (C : ℚ) / (Fintype.card F : ℚ) ≤ ε := by
    rw [div_le_iff₀ hq_pos]; rw [div_le_iff₀ hε] at hceil; linarith
  linarith

end ExistenceAndDensity

/-! ### 3. Polynomial ideal codes (Definition 27) and QMDS property (Theorem 2) -/

section PolynomialIdealCodes

variable {K : Type*} [Field K] {n r k : ℕ}

/-- Remainder evaluation map `f ↦ (f %ₘ F_i)_{i : Fin n}` from `K[X]` to `Fin n → (Fin r → K)`. -/
noncomputable def polyIdealMap (F : Fin n → Polynomial K) (r : ℕ) :
    Polynomial K →ₗ[K] (Fin n → (Fin r → K)) where
  toFun f i j := (f %ₘ F i).coeff j
  map_add' f g := by ext i j; simp [Polynomial.add_modByMonic]
  map_smul' c f := by ext i j; simp [Polynomial.smul_modByMonic]

/-- Coordinate evaluation of `polyIdealMap`. -/
@[simp, grind =]
theorem polyIdealMap_apply (F : Fin n → Polynomial K) (r : ℕ) (f : Polynomial K)
    (i : Fin n) (j : Fin r) :
    polyIdealMap F r f i j = (f %ₘ F i).coeff j := rfl

/-- **Polynomial ideal code (Definition 27, `\label{def pi codes}`)**: image of polynomials of
degree `< k` under `polyIdealMap F r`. -/
noncomputable def polynomialIdealCode (F : Fin n → Polynomial K) (r k : ℕ) :
    LinearArrayCode K (Fin n) (Fin r) :=
  (Polynomial.degreeLT K k).map (polyIdealMap F r)

/-- **Generalized polynomial ideal code (Definition 27, `\label{def pi codes}`)**: obtained from
`polynomialIdealCode F r k` by right-multiplying block `i` by `A i ∈ GL_r(K)`. -/
noncomputable def genPolynomialIdealCode (F : Fin n → Polynomial K)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K) (k : ℕ) :
    LinearArrayCode K (Fin n) (Fin r) :=
  (polynomialIdealCode F r k).map (blockMulPermEquiv (Equiv.refl (Fin n)) A).toLinearMap

/-- When `A_i = I_r` for all `i`, `genPolynomialIdealCode` coincides with `polynomialIdealCode`. -/
@[simp]
theorem genPolynomialIdealCode_one (F : Fin n → Polynomial K) (r k : ℕ) :
    genPolynomialIdealCode F (fun _ : Fin n ↦ (1 : Matrix.GeneralLinearGroup (Fin r) K)) k =
      polynomialIdealCode F r k := by
  ext c
  simp only [genPolynomialIdealCode, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hc ↦ ⟨c, hc, by ext i j; simp⟩⟩
  rintro ⟨d, hd, rfl⟩; convert hd; ext i j; simp

/-- Every generalized polynomial ideal code is folded-equivalent to the corresponding polynomial
ideal code. -/
theorem isFoldedEquivalent_polynomialIdealCode (F : Fin n → Polynomial K)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K) (k : ℕ) :
    IsFoldedEquivalent (polynomialIdealCode F r k) (genPolynomialIdealCode F A k) :=
  ⟨blockMulPermEquiv (Equiv.refl (Fin n)) A,
    isFoldedLinearIsometry_blockMulPermEquiv (Equiv.refl (Fin n)) A, rfl⟩

private lemma modByMonic_eq_zero_of_polyIdealMap_apply_eq_zero {p f : Polynomial K}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = r)
    (hcoeff : ∀ j : Fin r, (f %ₘ p).coeff j = 0) :
    f %ₘ p = 0 := by
  ext m
  by_cases hm : m < r
  · exact hcoeff ⟨m, hm⟩
  · simp only [Polynomial.coeff_zero]
    by_cases h0 : f %ₘ p = 0
    · simp [h0]
    · have hlt := Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt f hp_monic)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma polyIdealMap_domRestrict_injective {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hk : k ≤ r * n) :
    Function.Injective ((polyIdealMap F r).domRestrict (Polynomial.degreeLT K k)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  apply Subtype.ext
  by_contra hf_ne
  have hdvd_i : ∀ i : Fin n, F i ∣ f := fun i ↦
    (Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic i)).mp
      (modByMonic_eq_zero_of_polyIdealMap_apply_eq_zero (hF_monic i) (hF_deg i) fun j ↦
        congrFun (congrFun h0 i) j)
  have hdeg_le : (∏ i : Fin n, F i).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd (Fintype.prod_dvd_of_coprime hF_coprime hdvd_i) hf_ne
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hF_monic i] at hdeg_le
  simp only [hF_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm n r] at hdeg_le
  have hf_lt : f.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp hf)
  omega

/-- Dimension of `polynomialIdealCode F r k` is `k` whenever `k ≤ r * n`. -/
theorem finrank_polynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hk : k ≤ r * n) :
    Module.finrank K (polynomialIdealCode F r k) = k := by
  have hinj := polyIdealMap_domRestrict_injective hF_monic hF_deg hF_coprime hk
  have hrng : LinearMap.range ((polyIdealMap F r).domRestrict (Polynomial.degreeLT K k)) =
      polynomialIdealCode F r k := by ext x; simp [polynomialIdealCode]
  rw [← hrng, LinearMap.finrank_range_of_inj hinj,
    LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv K k), Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Dimension of `genPolynomialIdealCode F A k` is `k` whenever `k ≤ r * n`. -/
theorem finrank_genPolynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K) (hk : k ≤ r * n) :
    Module.finrank K (genPolynomialIdealCode F A k) = k := by
  rw [(isFoldedEquivalent_polynomialIdealCode F A k).finrank_eq,
    finrank_polynomialIdealCode hF_monic hF_deg hF_coprime hk]

/-- **Theorem 2 (`\label{th polynomial ideal qmds}`)**: for `1 ≤ r` and `1 ≤ k ≤ r * n`,
`polynomialIdealCode F r k` is QMDS with minimum folded Hamming distance `n - (k - 1) / r`. -/
theorem isQMDS_polynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j))
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k ≤ r * n) :
    IsQMDS (polynomialIdealCode F r k) := by
  classical
  have hdim := finrank_polynomialIdealCode hF_monic hF_deg hF_coprime hk2
  have hne : polynomialIdealCode F r k ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hbound : foldedMinDist (polynomialIdealCode F r k) ≤ n - (k - 1) / r := by
    have h := folded_singleton_bound_dist hne hr
    rwa [hdim] at h
  refine ⟨hr, hne, ?_⟩
  rw [hdim]
  refine le_antisymm hbound ?_
  rw [le_foldedMinDist_iff hne]
  rintro c ⟨f, hf, rfl⟩ hc0
  have hf_ne : f ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hf_lt : f.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp hf)
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ polyIdealMap F r f i = 0
  have hdvd_Z : (∏ i ∈ Z, F i) ∣ f :=
    Finset.prod_dvd_of_coprime (hF_coprime.set_pairwise _) fun i hi ↦
      (Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic i)).mp
        (modByMonic_eq_zero_of_polyIdealMap_apply_eq_zero (hF_monic i) (hF_deg i) fun j ↦
          congrFun (Finset.mem_filter.mp hi).2 j)
  have hdeg_le : (∏ i ∈ Z, F i).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_Z hf_ne
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hF_monic i] at hdeg_le
  simp only [hF_deg, Finset.sum_const, smul_eq_mul, mul_comm Z.card r] at hdeg_le
  have hZ_le : Z.card ≤ (k - 1) / r := by rw [Nat.le_div_iff_mul_le hr, mul_comm]; omega
  have hwt_add : foldedWeight (polyIdealMap F r f) + Z.card = n := by
    rw [foldedWeight_eq_card_filter]
    have hZ_eq : Z = Finset.univ.filter fun i : Fin n ↦ ¬(polyIdealMap F r f i ≠ 0) := by
      ext i; simp [Z]
    rw [hZ_eq, Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ polyIdealMap F r f i ≠ 0)]
    simp
  omega

/-- **Theorem 2 (`\label{th polynomial ideal qmds}`, generalized)**: for `1 ≤ r` and
`1 ≤ k ≤ r * n`, `genPolynomialIdealCode F A k` is QMDS. -/
theorem isQMDS_genPolynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K)
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k ≤ r * n) :
    IsQMDS (genPolynomialIdealCode F A k) :=
  (isFoldedEquivalent_polynomialIdealCode F A k).isQMDS
    (isQMDS_polynomialIdealCode hF_monic hF_deg hF_coprime hr hk1 hk2)

end PolynomialIdealCodes

/-! ### 4. Duals of polynomial ideal codes (Theorem 3 repaired, counterexample, Corollary 28) -/

section PolynomialIdealDuals

variable {K : Type*} [Field K] {n r k : ℕ}

private def glTranspose {R : Type*} [CommRing R] {m : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin m) R) :
    Matrix.GeneralLinearGroup (Fin m) R where
  val := (U.1)ᵀ
  inv := (U⁻¹.1)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

private lemma coe_sum_degreeLT {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial.degreeLT K (r * n)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def resPairing (P : Polynomial K) (N : ℕ) (f g : Polynomial K) : K :=
  ((f * g) %ₘ P).coeff (N - 1)

private lemma resPairing_symm (P : Polynomial K) (N : ℕ) (f g : Polynomial K) :
    resPairing P N f g = resPairing P N g f := by simp [resPairing, mul_comm]

private lemma resPairing_add_left (P : Polynomial K) (N : ℕ) (f₁ f₂ g : Polynomial K) :
    resPairing P N (f₁ + f₂) g = resPairing P N f₁ g + resPairing P N f₂ g := by
  simp [resPairing, add_mul, Polynomial.add_modByMonic]

private lemma resPairing_smul_left (P : Polynomial K) (N : ℕ) (c : K) (f g : Polynomial K) :
    resPairing P N (c • f) g = c * resPairing P N f g := by
  simp [resPairing, Polynomial.smul_modByMonic]

private lemma resPairing_add_right (P : Polynomial K) (N : ℕ) (f g₁ g₂ : Polynomial K) :
    resPairing P N f (g₁ + g₂) = resPairing P N f g₁ + resPairing P N f g₂ := by
  rw [resPairing_symm, resPairing_add_left, resPairing_symm P N g₁, resPairing_symm P N g₂]

private lemma resPairing_smul_right (P : Polynomial K) (N : ℕ) (c : K) (f g : Polynomial K) :
    resPairing P N f (c • g) = c * resPairing P N f g := by
  rw [resPairing_symm, resPairing_smul_left, resPairing_symm]

private lemma resPairing_eq_zero_of_degreeLT {P : Polynomial K} (hP_monic : P.Monic)
    (hP_deg : P.natDegree = r * n) (hk : k ≤ r * n)
    {f g : Polynomial K} (hf : f ∈ Polynomial.degreeLT K k)
    (hg : g ∈ Polynomial.degreeLT K (r * n - k)) :
    resPairing P (r * n) f g = 0 := by
  by_cases hf0 : f = 0; · simp [resPairing, hf0]
  by_cases hg0 : g = 0; · simp [resPairing, hg0]
  have hf_lt : f.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
  have hg_lt : g.natDegree < r * n - k :=
    (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
  have hfg_deg : (f * g).natDegree < r * n - 1 := by
    rw [Polynomial.natDegree_mul hf0 hg0]; omega
  have hmod : (f * g) %ₘ P = f * g := by
    rw [Polynomial.modByMonic_eq_self_iff hP_monic,
      Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  rw [resPairing, hmod]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hfg_deg

private lemma exists_resPairing_ne_zero {P : Polynomial K} (hP_monic : P.Monic)
    (hP_deg : P.natDegree = r * n) {f : Polynomial K} (hf : f ∈ Polynomial.degreeLT K (r * n))
    (hf0 : f ≠ 0) :
    ∃ g ∈ Polynomial.degreeLT K (r * n), resPairing P (r * n) f g ≠ 0 := by
  have hf_lt : f.natDegree < r * n :=
    (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
  let d := r * n - 1 - f.natDegree
  refine ⟨Polynomial.monomial d (1 : K),
    Polynomial.monomial_coe_mem_degreeLT ⟨d, by omega⟩ 1, ?_⟩
  have hm_ne : (Polynomial.monomial d (1 : K) : Polynomial K) ≠ 0 := by simp
  have hdeg_prod : (f * Polynomial.monomial d (1 : K)).natDegree = r * n - 1 := by
    rw [Polynomial.natDegree_mul hf0 hm_ne, Polynomial.natDegree_monomial_eq _ one_ne_zero]
    dsimp only [d]; omega
  have hmod : (f * Polynomial.monomial d (1 : K)) %ₘ P = f * Polynomial.monomial d (1 : K) := by
    rw [Polynomial.modByMonic_eq_self_iff hP_monic,
      Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  rw [resPairing, hmod, ← hdeg_prod]
  exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hf0 hm_ne)

private noncomputable def polyIdealEquiv {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j)) :
    Polynomial.degreeLT K (r * n) ≃ₗ[K] (Fin n → (Fin r → K)) :=
  let φ : Polynomial.degreeLT K (r * n) →ₗ[K] (Fin n → (Fin r → K)) :=
    (polyIdealMap F r).domRestrict (Polynomial.degreeLT K (r * n))
  have hinj : Function.Injective φ :=
    polyIdealMap_domRestrict_injective hF_monic hF_deg hF_coprime le_rfl
  have _ : FiniteDimensional K (Polynomial.degreeLT K (r * n)) :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv K (r * n)).symm
  have hfin : Module.finrank K (Polynomial.degreeLT K (r * n)) =
      Module.finrank K (Fin n → (Fin r → K)) := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv K (r * n)),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm]
  LinearEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- **Theorem 3 (`\label{th polynomial ideal duals}`, repaired)**: for pairwise coprime monic
polynomials `F_1, ..., F_n` of degree `r ≥ 1` and `k ≤ r * n`, the Euclidean dual of
`genPolynomialIdealCode F A k` is `genPolynomialIdealCode F B (r * n - k)` for some
`B : Fin n → GL_r(K)`. -/
theorem foldedDual_genPolynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K)
    (_hr : 1 ≤ r) (hk : k ≤ r * n) :
    ∃ B : Fin n → Matrix.GeneralLinearGroup (Fin r) K,
      foldedDual (genPolynomialIdealCode F A k) = genPolynomialIdealCode F B (r * n - k) := by
  let P : Polynomial K := ∏ i : Fin n, F i
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hF_monic i
  have hP_deg : P.natDegree = r * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hF_monic i]
    simp [hF_deg, mul_comm]
  let e := polyIdealEquiv hF_monic hF_deg hF_coprime
  let emb (i : Fin n) (v : Fin r → K) : Polynomial.degreeLT K (r * n) := e.symm (Pi.single i v)
  have horth : ∀ {i j : Fin n}, i ≠ j → ∀ (v w : Fin r → K),
      resPairing P (r * n) (emb i v).1 (emb j w).1 = 0 := by
    intro i j hij v w
    have hdvd_all : ∀ ℓ : Fin n, F ℓ ∣ (emb i v).1 * (emb j w).1 := fun ℓ ↦ by
      by_cases hℓi : ℓ = i
      · subst hℓi
        have h0 : (emb j w).1 %ₘ F ℓ = 0 :=
          modByMonic_eq_zero_of_polyIdealMap_apply_eq_zero (hF_monic ℓ) (hF_deg ℓ) fun a ↦ by
            have h1 := congrFun (congrFun (e.apply_symm_apply (Pi.single j w)) ℓ) a
            change (polyIdealMap F r (emb j w).1) ℓ a =
              (Pi.single j w : Fin n → Fin r → K) ℓ a at h1
            have hpi : (Pi.single j w : Fin n → Fin r → K) ℓ = 0 := by simp [hij]
            rw [polyIdealMap_apply, hpi, Pi.zero_apply] at h1
            exact h1
        exact dvd_mul_of_dvd_right ((Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic ℓ)).mp h0) _
      · have h0 : (emb i v).1 %ₘ F ℓ = 0 :=
          modByMonic_eq_zero_of_polyIdealMap_apply_eq_zero (hF_monic ℓ) (hF_deg ℓ) fun a ↦ by
            have h1 := congrFun (congrFun (e.apply_symm_apply (Pi.single i v)) ℓ) a
            change (polyIdealMap F r (emb i v).1) ℓ a =
              (Pi.single i v : Fin n → Fin r → K) ℓ a at h1
            have hpi : (Pi.single i v : Fin n → Fin r → K) ℓ = 0 := by simp [hℓi]
            rw [polyIdealMap_apply, hpi, Pi.zero_apply] at h1
            exact h1
        exact dvd_mul_of_dvd_left ((Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic ℓ)).mp h0) _
    rw [resPairing, (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mpr
      (Fintype.prod_dvd_of_coprime hF_coprime hdvd_all), Polynomial.coeff_zero]
  have hsplit : ∀ (c d : Fin n → (Fin r → K)),
      resPairing P (r * n) (e.symm c).1 (e.symm d).1 =
        ∑ i : Fin n, resPairing P (r * n) (emb i (c i)).1 (emb i (d i)).1 := by
    intro c d
    have hc : (e.symm c).1 = ∑ i : Fin n, (emb i (c i)).1 := by
      have hc' : c = ∑ i : Fin n, Pi.single i (c i) := by funext i; simp [Pi.single_apply]
      have hmap : e.symm c = ∑ i : Fin n, emb i (c i) := by conv_lhs => rw [hc', map_sum]
      rw [hmap, coe_sum_degreeLT]
    have hd : (e.symm d).1 = ∑ j : Fin n, (emb j (d j)).1 := by
      have hd' : d = ∑ j : Fin n, Pi.single j (d j) := by funext j; simp [Pi.single_apply]
      have hmap : e.symm d = ∑ j : Fin n, emb j (d j) := by conv_lhs => rw [hd', map_sum]
      rw [hmap, coe_sum_degreeLT]
    rw [hc, hd]
    have hsum1 : ∀ (s : Finset (Fin n)) (g : Polynomial K),
        resPairing P (r * n) (∑ i ∈ s, (emb i (c i)).1) g =
          ∑ i ∈ s, resPairing P (r * n) (emb i (c i)).1 g := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [resPairing]
      | @insert a s ha ih => simp [Finset.sum_insert ha, resPairing_add_left, ih]
    have hsum2 : ∀ (s : Finset (Fin n)) (f : Polynomial K),
        resPairing P (r * n) f (∑ j ∈ s, (emb j (d j)).1) =
          ∑ j ∈ s, resPairing P (r * n) f (emb j (d j)).1 := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp [resPairing]
      | @insert a s ha ih => simp [Finset.sum_insert ha, resPairing_add_right, ih]
    rw [hsum1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum2, Finset.sum_eq_single i (fun j _ hji ↦ horth (Ne.symm hji) _ _)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  let M : Fin n → Matrix (Fin r) (Fin r) K := fun i ↦
    Matrix.of fun a b ↦ resPairing P (r * n) (emb i (Pi.single a 1)).1 (emb i (Pi.single b 1)).1
  have hM_bilin : ∀ (i : Fin n) (v w : Fin r → K),
      resPairing P (r * n) (emb i v).1 (emb i w).1 = v ⬝ᵥ (M i *ᵥ w) := by
    intro i v w
    have hdecomp : ∀ u : Fin r → K, (emb i u).1 = ∑ a : Fin r, u a • (emb i (Pi.single a 1)).1 := by
      intro u
      have hsingle : (Pi.single i u : Fin n → Fin r → K) =
          ∑ a : Fin r,
            u a • (Pi.single i (Pi.single a (1 : K) : Fin r → K) : Fin n → Fin r → K) := by
        funext ℓ b
        by_cases hℓ : ℓ = i
        · subst hℓ; simp [Pi.single_apply]
        · simp [hℓ]
      have hlin : emb i u = ∑ a : Fin r, u a • emb i (Pi.single a 1) := by
        dsimp only [emb]
        rw [hsingle, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ LinearEquiv.map_smul e.symm (u a) _
      rw [hlin, coe_sum_degreeLT]; simp
    rw [hdecomp v, hdecomp w]
    have hsum1 : ∀ (s : Finset (Fin r)) (g : Polynomial K),
        resPairing P (r * n) (∑ a ∈ s, v a • (emb i (Pi.single a 1)).1) g =
          ∑ a ∈ s, v a * resPairing P (r * n) (emb i (Pi.single a 1)).1 g := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp [resPairing]
      | @insert a s ha ih =>
        simp [Finset.sum_insert ha, resPairing_add_left, resPairing_smul_left, ih]
    have hsum2 : ∀ (s : Finset (Fin r)) (f : Polynomial K),
        resPairing P (r * n) f (∑ b ∈ s, w b • (emb i (Pi.single b 1)).1) =
          ∑ b ∈ s, w b * resPairing P (r * n) f (emb i (Pi.single b 1)).1 := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp [resPairing]
      | @insert b s hb ih =>
        simp [Finset.sum_insert hb, resPairing_add_right, resPairing_smul_right, ih]
    rw [hsum1]
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsum2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hM_det : ∀ i : Fin n, (M i).det ≠ 0 := by
    intro i hdet0
    obtain ⟨w, hw_ne, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have horth_all : ∀ g ∈ Polynomial.degreeLT K (r * n),
        resPairing P (r * n) (emb i w).1 g = 0 := by
      intro g hg
      have hg_eq : g = (e.symm (e ⟨g, hg⟩)).1 :=
        (congrArg Subtype.val (e.symm_apply_apply ⟨g, hg⟩)).symm
      rw [hg_eq, resPairing_symm, hsplit, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hj0 : (Pi.single i w : Fin n → Fin r → K) j = 0 := by simp [hji]
          simp [emb, hj0, resPairing])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Pi.single_eq_same, hM_bilin, hw, dotProduct_zero]
    have hemb0 : emb i w = 0 := by
      apply Subtype.ext
      by_contra hne
      obtain ⟨g, hg, hne_pair⟩ := exists_resPairing_ne_zero hP_monic hP_deg (emb i w).2 hne
      exact hne_pair (horth_all g hg)
    have hsingle0 : (Pi.single i w : Fin n → (Fin r → K)) = 0 := by
      simpa [emb] using congrArg e hemb0
    exact hw_ne (by simpa using congrFun hsingle0 i)
  let Mgl : Fin n → Matrix.GeneralLinearGroup (Fin r) K := fun i ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M i) (hM_det i)
  let B : Fin n → Matrix.GeneralLinearGroup (Fin r) K := fun i ↦
    glTranspose (Mgl i) * glTranspose ((A i)⁻¹)
  refine ⟨B, (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · intro y hy
    rcases hy with ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    rw [mem_foldedDual]
    intro x hx
    rcases hx with ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf_rn : f ∈ Polynomial.degreeLT K (r * n) := Polynomial.degreeLT_mono hk hf
    have hg_rn : g ∈ Polynomial.degreeLT K (r * n) :=
      Polynomial.degreeLT_mono (Nat.sub_le (r * n) k) hg
    have hdot : ∀ i : Fin n,
        (blockMulPermEquiv (Equiv.refl (Fin n)) A (polyIdealMap F r f) i) ⬝ᵥ
          (blockMulPermEquiv (Equiv.refl (Fin n)) B (polyIdealMap F r g) i) =
        (polyIdealMap F r f i) ⬝ᵥ (M i *ᵥ (polyIdealMap F r g i)) := by
      intro i
      simp only [blockMulPermEquiv_apply, Equiv.refl_apply]
      have hMgl : (Mgl i).1 = M i := rfl
      have hBval : (B i).1 = ((A i)⁻¹.1 * M i)ᵀ := by
        change (Mgl i).1ᵀ * ((A i)⁻¹.1)ᵀ = _
        rw [hMgl, ← Matrix.transpose_mul]
      rw [hBval, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    have hsum_eq :
        (∑ i : Fin n,
          (blockMulPermEquiv (Equiv.refl (Fin n)) A (polyIdealMap F r f) i) ⬝ᵥ
            (blockMulPermEquiv (Equiv.refl (Fin n)) B (polyIdealMap F r g) i)) =
        ∑ i : Fin n,
          resPairing P (r * n) (emb i (polyIdealMap F r f i)).1
            (emb i (polyIdealMap F r g i)).1 :=
      Finset.sum_congr rfl fun i _ ↦ (hdot i).trans (hM_bilin i _ _).symm
    have h1 : (e.symm (polyIdealMap F r f)).1 = f :=
      congrArg Subtype.val (e.symm_apply_apply ⟨f, hf_rn⟩)
    have h2 : (e.symm (polyIdealMap F r g)).1 = g :=
      congrArg Subtype.val (e.symm_apply_apply ⟨g, hg_rn⟩)
    change (∑ i : Fin n,
      (blockMulPermEquiv (Equiv.refl (Fin n)) A (polyIdealMap F r f) i) ⬝ᵥ
        (blockMulPermEquiv (Equiv.refl (Fin n)) B (polyIdealMap F r g) i)) = 0
    rw [hsum_eq, ← hsplit, h1, h2]
    exact resPairing_eq_zero_of_degreeLT hP_monic hP_deg hk hf hg
  · rw [finrank_foldedDual,
      finrank_genPolynomialIdealCode hF_monic hF_deg hF_coprime A hk,
      finrank_genPolynomialIdealCode hF_monic hF_deg hF_coprime B (Nat.sub_le (r * n) k)]

private lemma isCoprime_prod_X_sub_C {a : Fin n → Fin r → K}
    (ha : Pairwise fun i j ↦ Disjoint (Set.range (a i)) (Set.range (a j))) :
    Pairwise fun i j ↦ IsCoprime (∏ l : Fin r, (Polynomial.X - Polynomial.C (a i l)))
      (∏ l : Fin r, (Polynomial.X - Polynomial.C (a j l))) := by
  intro i i' hii'
  refine IsCoprime.prod_left fun j _ ↦ IsCoprime.prod_right fun j' _ ↦ ?_
  have hne : a i j ≠ a i' j' := fun heq ↦
    Set.disjoint_left.mp (ha hii') ⟨j, rfl⟩ ⟨j', heq.symm⟩
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- **Theorem 3 (`\label{th polynomial ideal duals}`, split-polynomial specialization)**: when
`F_i = ∏ j : Fin r, (X - a_{i,j})` with pairwise disjoint root sets across `i : Fin n`, the dual of
`genPolynomialIdealCode F A k` is `genPolynomialIdealCode F B (r * n - k)` for some `B`. -/
theorem foldedDual_genPolynomialIdealCode_split (a : Fin n → Fin r → K)
    (ha : Pairwise fun i j ↦ Disjoint (Set.range (a i)) (Set.range (a j)))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K)
    (hr : 1 ≤ r) (hk : k ≤ r * n) :
    let F : Fin n → Polynomial K := fun i ↦
      ∏ j : Fin r, (Polynomial.X - Polynomial.C (a i j))
    ∃ B : Fin n → Matrix.GeneralLinearGroup (Fin r) K,
      foldedDual (genPolynomialIdealCode F A k) = genPolynomialIdealCode F B (r * n - k) :=
  foldedDual_genPolynomialIdealCode
    (fun _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
    (fun _ ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp)
    (isCoprime_prod_X_sub_C ha) A hr hk

private lemma not_literal_theorem31_aux {L : Type*} [Field L] (a : Fin 3 → L)
    (ha : Function.Injective a)
    (A : Fin 3 → Matrix.GeneralLinearGroup (Fin 1) L) :
    let F : Fin 3 → Polynomial L := fun i ↦ Polynomial.X - Polynomial.C (a i)
    ¬ ∃ B : Fin 3 → Matrix.GeneralLinearGroup (Fin 1) L,
      foldedDual (genPolynomialIdealCode F A 1) = genPolynomialIdealCode F B 1 := by
  intro F
  rintro ⟨B, hB⟩
  have hcop : Pairwise fun i j ↦ IsCoprime (F i) (F j) := fun i j hij ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ha.ne hij)))
  have hdim_lhs : Module.finrank L (foldedDual (genPolynomialIdealCode F A 1)) = 2 := by
    rw [finrank_foldedDual,
      finrank_genPolynomialIdealCode (fun _ ↦ Polynomial.monic_X_sub_C _)
        (fun _ ↦ Polynomial.natDegree_X_sub_C _) hcop A (by omega)]
  have hdim_rhs : Module.finrank L (genPolynomialIdealCode F B 1) = 1 :=
    finrank_genPolynomialIdealCode (fun _ ↦ Polynomial.monic_X_sub_C _)
      (fun _ ↦ Polynomial.natDegree_X_sub_C _) hcop B (by omega)
  rw [hB] at hdim_lhs
  omega

/-- **Counterexample to the literal subscript `k` in Theorem 3 (`main.tex` line 471)**: over any
field `L` with `(2 : L) ≠ 0` (such as `ZMod 3`), taking `n = 3`, `r = 1`, `k = 1`, `F_i = X - i`,
and `A_i = 1`, `foldedDual C` has dimension `2` whereas every `genPolynomialIdealCode F B 1` has
dimension `1`. -/
theorem not_literal_theorem31_counterexample {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) :
    let F : Fin 3 → Polynomial L := fun i ↦
      Polynomial.X - Polynomial.C (i.val : L)
    let A : Fin 3 → Matrix.GeneralLinearGroup (Fin 1) L := fun _ ↦ 1
    ¬ ∃ B : Fin 3 → Matrix.GeneralLinearGroup (Fin 1) L,
      foldedDual (genPolynomialIdealCode F A 1) = genPolynomialIdealCode F B 1 := by
  refine not_literal_theorem31_aux (fun i : Fin 3 ↦ (i.val : L)) (fun i j hij ↦ ?_) (fun _ ↦ 1)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hij ⊢ <;>
    first
    | exact zero_ne_one hij
    | exact zero_ne_one hij.symm
    | exact h2 hij
    | exact h2.symm hij
    | (have h1 := congrArg (· - (1 : L)) hij; norm_num at h1)

/-- **Corollary 28 (`\label{cor PI are dually qmds}`)**: for pairwise coprime monic polynomials
`F_1, ..., F_n` of degree `r ≥ 1` and `1 ≤ k < r * n`, `genPolynomialIdealCode F A k` is dually
QMDS. -/
theorem isDuallyQMDS_genPolynomialIdealCode {F : Fin n → Polynomial K}
    (hF_monic : ∀ i, (F i).Monic) (hF_deg : ∀ i, (F i).natDegree = r)
    (hF_coprime : Pairwise fun i j ↦ IsCoprime (F i) (F j))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K)
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n) :
    IsDuallyQMDS (genPolynomialIdealCode F A k) := by
  obtain ⟨B, hB⟩ := foldedDual_genPolynomialIdealCode hF_monic hF_deg hF_coprime A hr hk2.le
  refine ⟨isQMDS_genPolynomialIdealCode hF_monic hF_deg hF_coprime A hr hk1 hk2.le, ?_⟩
  rw [hB]
  exact isQMDS_genPolynomialIdealCode hF_monic hF_deg hF_coprime B hr (by omega)
    (Nat.sub_le (r * n) k)

/-- **Corollary 28 (`\label{cor PI are dually qmds}`, split-polynomial specialization)**: when
`F_i = ∏ j : Fin r, (X - a_{i,j})` with pairwise disjoint root sets across `i : Fin n` and
`1 ≤ k < r * n`, `genPolynomialIdealCode F A k` is dually QMDS. -/
theorem isDuallyQMDS_genPolynomialIdealCode_split (a : Fin n → Fin r → K)
    (ha : Pairwise fun i j ↦ Disjoint (Set.range (a i)) (Set.range (a j)))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) K)
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk2 : k < r * n) :
    let F : Fin n → Polynomial K := fun i ↦
      ∏ j : Fin r, (Polynomial.X - Polynomial.C (a i j))
    IsDuallyQMDS (genPolynomialIdealCode F A k) :=
  isDuallyQMDS_genPolynomialIdealCode
    (fun _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
    (fun _ ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp)
    (isCoprime_prod_X_sub_C ha) A hr hk1 hk2

end PolynomialIdealDuals

end Papers.arxiv_2406_13355
