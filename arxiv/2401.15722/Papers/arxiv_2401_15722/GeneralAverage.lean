module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15722.Defs
public import Papers.arxiv_2401_15722.SubspaceBasisCounts

import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.GeneralFormulas

/-!
# General Average Random Access Expectation Formula

Formalization of Claim  (Appendix  and
Remark ) of Gruica, Bar-Lev, Ravagnani, and Yaakobi (*A Combinatorial
Perspective on Random Access Efficiency for DNA Storage*, `arXiv:2401.15722`):

- Averaged expected random-access coverage depth identity `sum_expTau_subtype_eq` for any matrix
  predicate `P` guaranteeing recoverability of the `i`-th basis vector.
- Full-row-rank `k × n` matrix cardinality `natCard_fullRankMatrices`.
- Explicit formula `avg_expTau_fullRank` for the average of `expTau G i` over all rank-`k`
  matrices `G : Matrix (Fin k) (Fin n) F` (`Claim \ref{cl:genav}`).

## Main declarations

- `sum_expTau_subtype_eq`: reformulation of the sum of `expTau G i` over a matrix subtype into
  sums over subset cardinalities `s`.
- `natCard_fullRankMatrices`: count `∏_{j=0}^{k-1} (q^n - q^j)` of rank-`k` `k × n` matrices.
- `avg_expTau_fullRank`: general average expectation formula.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  - Remark  & Claim  (L630–635, L2208–2291):
    `natCard_fullRankMatrices`, `avg_expTau_fullRank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section GeneralAverage

private lemma natCard_subtype_fiber {α β : Type*} [Finite α] (P : α → Prop)
    (s : Finset β) (f : α → β) (hf : ∀ a, P a → f a ∈ s) :
    Nat.card { a : α // P a } = ∑ b ∈ s, Nat.card { a : α // P a ∧ f a = b } := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) fun a ha ↦
    hf a (Finset.mem_filter.mp ha).2]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (Finset.ext fun a ↦ ?_)
  simp [Finset.mem_filter]

private lemma natCard_prod_subtype_fiber {α β γ : Type*} [Finite α] [Finite β]
    (P : α → Prop) (f : α → γ) (Q : γ → β → Prop) (s : Finset γ)
    (hf : ∀ a, P a → f a ∈ s) :
    (Nat.card { p : α × β // P p.1 ∧ Q (f p.1) p.2 } : ℤ) =
      ∑ c ∈ s,
        (Nat.card { a : α // P a ∧ f a = c } : ℤ) *
          (Nat.card { b : β // Q c b } : ℤ) := by
  have hpart := natCard_subtype_fiber (fun p : α × β ↦ P p.1 ∧ Q (f p.1) p.2) s
    (fun p ↦ f p.1) (fun p hp ↦ hf p.1 hp.1)
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let e : { p : α × β // (P p.1 ∧ Q (f p.1) p.2) ∧ f p.1 = c } ≃
      { a : α // P a ∧ f a = c } × { b : β // Q c b } :=
    ⟨fun p ↦ (⟨p.1.1, p.2.1.1, p.2.2⟩,
       ⟨p.1.2, Eq.mp (congrArg (fun x ↦ Q x p.1.2) p.2.2) p.2.1.2⟩),
     fun q ↦ ⟨(q.1.1, q.2.1),
       ⟨q.1.2.1, Eq.mpr (congrArg (fun x ↦ Q x q.2.1) q.1.2.2) q.2.2⟩, q.1.2.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul]

private lemma natCard_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card { a : α // P a } =
      Nat.card { a : α // P a ∧ Q a } + Nat.card { a : α // P a ∧ ¬ Q a } := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let e : { a : α // P a } ≃ { a : α // P a ∧ Q a } ⊕ { a : α // P a ∧ ¬ Q a } :=
    ⟨fun a ↦ if h : Q a.1 then Sum.inl ⟨a.1, a.2, h⟩ else Sum.inr ⟨a.1, a.2, h⟩,
     Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun a ↦ ⟨a.1, a.2.1⟩),
     fun a ↦ by dsimp only; split_ifs <;> rfl,
     by rintro (⟨a, ha, hq⟩ | ⟨a, ha, hq⟩) <;> simp [hq]⟩
  rw [Nat.card_congr e, Nat.card_sum]

private noncomputable def equivSumCompl {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Fin s ⊕ Fin (n - s) ≃ Fin n :=
  let e1 : Fin s ≃ { x : Fin n // x ∈ S } := (finCongr hS.symm).trans S.equivFin.symm
  let hSc : (Sᶜ : Finset (Fin n)).card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e2 : Fin (n - s) ≃ { x : Fin n // x ∈ Sᶜ } :=
    (finCongr hSc.symm).trans (Sᶜ).equivFin.symm
  (Equiv.sumCongr e1 e2).trans
    ⟨Sum.elim Subtype.val Subtype.val,
     fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩,
     by rintro (⟨x, hx⟩ | ⟨x, hx⟩); · simp [hx]
        · have hx' : x ∉ S := Finset.mem_compl.mp hx; simp [hx'],
     fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩

private lemma equivSumCompl_range_inl {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Set.range (fun j ↦ equivSumCompl S hS (Sum.inl j)) = (S : Set (Fin n)) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((finCongr hS.symm).trans S.equivFin.symm j).2, fun hx ↦ ?_⟩
  exact ⟨((finCongr hS.symm).trans S.equivFin.symm).symm ⟨x, hx⟩, by simp [equivSumCompl]⟩

private lemma equivSumCompl_range_inr {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Set.range (fun j ↦ equivSumCompl S hS (Sum.inr j)) =
      ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  let hSc : (Sᶜ : Finset (Fin n)).card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((finCongr hSc.symm).trans (Sᶜ).equivFin.symm j).2, fun hx ↦ ?_⟩
  exact ⟨((finCongr hSc.symm).trans (Sᶜ).equivFin.symm).symm ⟨x, hx⟩, by simp [equivSumCompl]⟩

private noncomputable def matrixSplitEquiv {F : Type*} {k n s : ℕ} (S : Finset (Fin n))
    (hS : S.card = s) :
    Matrix (Fin k) (Fin n) F ≃ Matrix (Fin k) (Fin s) F × Matrix (Fin k) (Fin (n - s)) F :=
  let e := equivSumCompl S hS
  ⟨fun G ↦ (Matrix.of fun r j ↦ G r (e (Sum.inl j)), Matrix.of fun r j ↦ G r (e (Sum.inr j))),
   fun p ↦ Matrix.of fun r x ↦ Sum.elim (p.1 r) (p.2 r) (e.symm x),
   fun G ↦ by
     ext r x
     simp only [Matrix.of_apply]
     cases h : e.symm x with
     | inl j =>
       have hx : x = e (Sum.inl j) := by rw [← h, e.apply_symm_apply]
       simp [hx]
     | inr j =>
       have hx : x = e (Sum.inr j) := by rw [← h, e.apply_symm_apply]
       simp [hx],
   fun p ↦ by ext1 <;> ext r j <;> simp⟩

private lemma spanCols_matrixSplitEquiv_fst {F : Type*} [Semiring F] {k n s : ℕ}
    (S : Finset (Fin n)) (hS : S.card = s) (G : Matrix (Fin k) (Fin n) F) :
    spanCols (matrixSplitEquiv S hS G).1 Set.univ = spanCols G (S : Set (Fin n)) := by
  rw [spanCols_univ, spanCols_def, ← equivSumCompl_range_inl S hS, ← Set.range_comp]
  rfl

private lemma spanCols_matrixSplitEquiv_snd {F : Type*} [Semiring F] {k n s : ℕ}
    (S : Finset (Fin n)) (hS : S.card = s) (G : Matrix (Fin k) (Fin n) F) :
    spanCols (matrixSplitEquiv S hS G).2 Set.univ =
      spanCols G ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
  rw [spanCols_univ, spanCols_def, ← equivSumCompl_range_inr S hS, ← Set.range_comp]
  rfl

private lemma spanCols_matrixSplitEquiv_sup {F : Type*} [Semiring F] {k n s : ℕ}
    (S : Finset (Fin n)) (hS : S.card = s) (G : Matrix (Fin k) (Fin n) F) :
    spanCols (matrixSplitEquiv S hS G).1 Set.univ ⊔
        spanCols (matrixSplitEquiv S hS G).2 Set.univ =
      spanCols G Set.univ := by
  rw [spanCols_matrixSplitEquiv_fst, spanCols_matrixSplitEquiv_snd, spanCols_def, spanCols_def,
    spanCols_def, ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext x
  simp

private lemma spanCols_univ_eq_top_iff_rank_eq {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    spanCols G Set.univ = ⊤ ↔ G.rank = k := by
  have hfin : Module.finrank F (spanCols G Set.univ) = G.rank := by
    rw [finrank_spanCols_univ, Matrix.finrank_generatedBy]
  refine ⟨fun htop ↦ by rw [← hfin, htop, finrank_top, Module.finrank_fin_fun], fun hr ↦ ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [hfin, hr, Module.finrank_fin_fun]

private lemma intCast_qBinom_eq_zqBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℤ) = zqBinom (q : ℤ) n (k : ℤ) := by
  rw [zqBinom_ofNat]
  simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q n k

/-- Sum of `expTau G i` over any finite collection of `k × n` matrices satisfying `P` in which
`e_i` lies in the column span of `G`, rewritten in terms of subset non-recovery counts. -/
theorem sum_expTau_subtype_eq {F : Type*} [Field F] {n k : ℕ}
    [NeZero n] (P : Matrix (Fin k) (Fin n) F → Prop)
    [Fintype { G : Matrix (Fin k) (Fin n) F // P G }] (i : Fin k)
    (hP : ∀ G, P G → stdBasisVec (Fin k) F i ∈ spanCols G Set.univ) :
    (∑ G : { G : Matrix (Fin k) (Fin n) F // P G }, expTau G.1 i) =
      ∑ s ∈ Finset.range n,
        (1 / ((n - 1).choose s : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (Nat.card { G : Matrix (Fin k) (Fin n) F //
              P G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℝ) := by
  classical
  have hterm :
      ∀ G : { G : Matrix (Fin k) (Fin n) F // P G },
        expTau G.1 i =
          ∑ s ∈ Finset.range n,
            (1 / ((n - 1).choose s : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                if stdBasisVec (Fin k) F i ∉ spanCols G.1 (S : Set (Fin n))
                then (1 : ℝ) else 0 := by
    intro G
    rw [expTau_eq_harmonic_sub_sum G.1 (hP G.1 G.2), Nat.card_eq_fintype_card, Fintype.card_fin,
      ← sum_choose_div_choose_eq_mul_harmonic n]
    have hIco :
        ∑ s ∈ Finset.Ico 1 n, (alpha G.1 i s : ℝ) / ((n - 1).choose s : ℝ) =
          ∑ s ∈ Finset.range n, (alpha G.1 i s : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [Finset.sum_Ico_eq_sub _ (NeZero.pos n)]
      simp [alpha_zero]
    rw [hIco, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [alpha_eq_card_finset G.1 i s]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)).powersetCard s)
      (p := fun S : Finset (Fin n) ↦ stdBasisVec (Fin k) F i ∈ spanCols G.1 (S : Set (Fin n)))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsplit
    have hsub :
        (n.choose s : ℝ) -
            (((Finset.univ.powersetCard s).filter fun S : Finset (Fin n) ↦
              stdBasisVec (Fin k) F i ∈ spanCols G.1 (S : Set (Fin n))).card : ℝ) =
          (((Finset.univ.powersetCard s).filter fun S : Finset (Fin n) ↦
            stdBasisVec (Fin k) F i ∉ spanCols G.1 (S : Set (Fin n))).card : ℝ) := by
      have hcast :
          (((Finset.univ.powersetCard s).filter fun S : Finset (Fin n) ↦
            stdBasisVec (Fin k) F i ∈ spanCols G.1 (S : Set (Fin n))).card : ℝ) +
          (((Finset.univ.powersetCard s).filter fun S : Finset (Fin n) ↦
            stdBasisVec (Fin k) F i ∉ spanCols G.1 (S : Set (Fin n))).card : ℝ) =
            (n.choose s : ℝ) := by
        exact_mod_cast hsplit
      linarith
    rw [← sub_div, hsub, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let p : { G : Matrix (Fin k) (Fin n) F // P G } → Prop :=
    fun G ↦ stdBasisVec (Fin k) F i ∉ spanCols G.1 (S : Set (Fin n))
  let e :
      { G : Matrix (Fin k) (Fin n) F //
        P G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } ≃
        { G : { G : Matrix (Fin k) (Fin n) F // P G } // p G } :=
    ⟨fun G ↦ ⟨⟨G.1, G.2.1⟩, G.2.2⟩, fun G ↦ ⟨G.1.1, G.1.2, G.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, p]

/-- Over a finite field `F` of order `q`, the number of full-row-rank `k × n` matrices (`k ≤ n`)
is `∏_{j=0}^{k-1} (q^n - q^j)`. -/
theorem natCard_fullRankMatrices {F : Type*} [Field F] [Fintype F] {k n : ℕ} (hkn : k ≤ n) :
    (Nat.card { G : Matrix (Fin k) (Fin n) F // G.rank = k } : ℝ) =
      ∏ j ∈ Finset.range k, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ j) := by
  rw [Matrix.natCard_fin_rank_eq, Matrix.rankCount_eq_qBinom_mul_prod, qBinom_self, one_mul,
    Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hjn), Nat.cast_pow, Nat.cast_pow]

private lemma card_fullRank_notMem_spanCols {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    (i : Fin k) {s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    (Nat.card { G : Matrix (Fin k) (Fin n) F //
        G.rank = k ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℤ) =
      ∑ u ∈ Finset.range (s + 1),
        (qBinom (Fintype.card F : ℤ) k u -
          zqBinom (Fintype.card F : ℤ) (k - 1) ((u : ℤ) - 1)) *
        phiSpanCount (Fintype.card F) u s *
        ∑ v ∈ Finset.Icc (k - u) k, ∑ l ∈ Finset.Icc u k,
          qBinom (Fintype.card F : ℤ) (k - u) (l - u) * (-1 : ℤ) ^ (k - l) *
            (Fintype.card F : ℤ) ^ ((k - l).choose 2) * qBinom (Fintype.card F : ℤ) l v *
          phiSpanCount (Fintype.card F) v (n - s) := by
  classical
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  let tail : ℕ → ℤ := fun u ↦
    ∑ v ∈ Finset.Icc (k - u) k, ∑ l ∈ Finset.Icc u k,
      qBinom (Fintype.card F : ℤ) (k - u) (l - u) * (-1 : ℤ) ^ (k - l) *
        (Fintype.card F : ℤ) ^ ((k - l).choose 2) * qBinom (Fintype.card F : ℤ) l v *
      phiSpanCount (Fintype.card F) v (n - s)
  let eSplit :
      { G : Matrix (Fin k) (Fin n) F //
        G.rank = k ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } ≃
        { p : Matrix (Fin k) (Fin s) F × Matrix (Fin k) (Fin (n - s)) F //
          stdBasisVec (Fin k) F i ∉ spanCols p.1 Set.univ ∧
            spanCols p.1 Set.univ ⊔ spanCols p.2 Set.univ = ⊤ } :=
    ⟨fun G ↦ ⟨matrixSplitEquiv S hS G.1,
       by rw [spanCols_matrixSplitEquiv_fst]; exact G.2.2,
       by rw [spanCols_matrixSplitEquiv_sup]
          exact (spanCols_univ_eq_top_iff_rank_eq G.1).mpr G.2.1⟩,
     fun p ↦ ⟨(matrixSplitEquiv S hS).symm p.1,
       (spanCols_univ_eq_top_iff_rank_eq _).mp (by
         rw [← spanCols_matrixSplitEquiv_sup S hS, Equiv.apply_symm_apply]; exact p.2.2),
       by rw [← spanCols_matrixSplitEquiv_fst S hS, Equiv.apply_symm_apply]; exact p.2.1⟩,
     fun G ↦ Subtype.ext ((matrixSplitEquiv S hS).symm_apply_apply G.1),
     fun p ↦ Subtype.ext ((matrixSplitEquiv S hS).apply_symm_apply p.1)⟩
  let Uset := Finset.univ.filter fun U : Submodule F (Fin k → F) ↦
    Module.finrank F U ≤ s ∧ stdBasisVec (Fin k) F i ∉ U
  have hprod := natCard_prod_subtype_fiber
    (fun M : Matrix (Fin k) (Fin s) F ↦ stdBasisVec (Fin k) F i ∉ spanCols M Set.univ)
    (fun M : Matrix (Fin k) (Fin s) F ↦ spanCols M Set.univ)
    (fun U (N : Matrix (Fin k) (Fin (n - s)) F) ↦ U ⊔ spanCols N Set.univ = ⊤) Uset
    (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [spanCols_univ]
      exact (finrank_range_le_card M.col).trans_eq (Fintype.card_fin s), hM⟩)
  have hN_card : ∀ U : Submodule F (Fin k → F),
      (Nat.card { N : Matrix (Fin k) (Fin (n - s)) F // U ⊔ spanCols N Set.univ = ⊤ } : ℤ) =
        tail (Module.finrank F U) := by
    intro U
    have hNpart := natCard_subtype_fiber
      (fun N : Matrix (Fin k) (Fin (n - s)) F ↦ U ⊔ spanCols N Set.univ = ⊤)
      (Finset.univ.filter fun V : Submodule F (Fin k → F) ↦ U ⊔ V = ⊤)
      (fun N ↦ spanCols N Set.univ) (fun _ hN ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
    rw [hNpart, Nat.cast_sum]
    have hNV : ∀ V ∈ Finset.univ.filter (fun V : Submodule F (Fin k → F) ↦ U ⊔ V = ⊤),
        (Nat.card { N : Matrix (Fin k) (Fin (n - s)) F //
            U ⊔ spanCols N Set.univ = ⊤ ∧ spanCols N Set.univ = V } : ℤ) =
          phiSpanCount (Fintype.card F) (Module.finrank F V) (n - s) := by
      intro V hV
      have hUV : U ⊔ V = ⊤ := (Finset.mem_filter.mp hV).2
      let e : { N : Matrix (Fin k) (Fin (n - s)) F //
            U ⊔ spanCols N Set.univ = ⊤ ∧ spanCols N Set.univ = V } ≃
          { N : Matrix (Fin k) (Fin (n - s)) F // spanCols N Set.univ = V } :=
        ⟨fun N ↦ ⟨N.1, N.2.2⟩, fun N ↦ ⟨N.1, N.2.symm ▸ hUV, N.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, natCard_colSpan_eq_phiSpanCount, Fintype.card_fin]
    rw [Finset.sum_congr rfl hNV, ← Finset.sum_fiberwise_of_maps_to
      (t := Finset.Icc (k - Module.finrank F U) k) (g := fun V : Submodule F (Fin k → F) ↦
        Module.finrank F V)
      (fun V hV ↦ by
        have hUV : U ⊔ V = ⊤ := (Finset.mem_filter.mp hV).2
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U V
        rw [hUV, finrank_top, Module.finrank_fin_fun] at hsup
        have hVk : Module.finrank F V ≤ k := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
        exact Finset.mem_Icc.mpr ⟨by omega, hVk⟩)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hVconst : ∀ V ∈ (Finset.univ.filter (fun V : Submodule F (Fin k → F) ↦
        U ⊔ V = ⊤)).filter (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = v),
        phiSpanCount (Fintype.card F) (Module.finrank F V) (n - s) =
          phiSpanCount (Fintype.card F) v (n - s) := fun V hV ↦ by
      rw [(Finset.mem_filter.mp hV).2]
    have hcardV :
        ((Finset.univ.filter (fun V : Submodule F (Fin k → F) ↦ U ⊔ V = ⊤)).filter
          (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = v)).card =
          Nat.card { V : Submodule F (Fin k → F) // U ⊔ V = ⊤ ∧ Module.finrank F V = v } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun V ↦ by simp [Finset.mem_filter])
    rw [Finset.sum_congr rfl hVconst, Finset.sum_const, nsmul_eq_mul, hcardV,
      Submodule.natCard_sup_eq_top_and_finrank_eq U v, Module.finrank_fin_fun, Finset.sum_mul]
  have hM_card : ∀ U ∈ Uset,
      (Nat.card { M : Matrix (Fin k) (Fin s) F //
          stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ∧ spanCols M Set.univ = U } : ℤ) =
        phiSpanCount (Fintype.card F) (Module.finrank F U) s := by
    intro U hU
    have hnotU : stdBasisVec (Fin k) F i ∉ U := by
      dsimp only [Uset] at hU
      exact (Finset.mem_filter.mp hU).2.2
    let e : { M : Matrix (Fin k) (Fin s) F //
          stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ∧ spanCols M Set.univ = U } ≃
        { M : Matrix (Fin k) (Fin s) F // spanCols M Set.univ = U } :=
      ⟨fun M ↦ ⟨M.1, M.2.2⟩, fun M ↦ ⟨M.1, M.2.symm ▸ hnotU, M.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, natCard_colSpan_eq_phiSpanCount, Fintype.card_fin]
  have hU_not : ∀ u : ℕ,
      (Nat.card { U : Submodule F (Fin k → F) //
          Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∉ U } : ℤ) =
        qBinom (Fintype.card F : ℤ) k u - zqBinom (Fintype.card F : ℤ) (k - 1) ((u : ℤ) - 1) := by
    intro u
    have hsplit := natCard_subtype_split
      (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u)
      (fun U : Submodule F (Fin k → F) ↦ stdBasisVec (Fin k) F i ∈ U)
    have htot : (Nat.card { U : Submodule F (Fin k → F) // Module.finrank F U = u } : ℤ) =
        qBinom (Fintype.card F : ℤ) k u := by
      rw [Submodule.natCard_finrank_eq u, Module.finrank_fin_fun,
        Nat.card_eq_fintype_card, intCast_qBinom_eq_zqBinom, zqBinom_ofNat]
    let eMem :
        { U : Submodule F (Fin k → F) //
          Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∈ U } ≃
        { U : Submodule F (Fin k → F) //
          (⊥ : Submodule F (Fin k → F)) ≤ U ∧ stdBasisVec (Fin k) F i ∈ U ∧
            Module.finrank F U = u } :=
      ⟨fun U ↦ ⟨U.1, bot_le, U.2.2, U.2.1⟩, fun U ↦ ⟨U.1, U.2.2.2, U.2.2.1⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmem :
        (Nat.card { U : Submodule F (Fin k → F) //
            Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∈ U } : ℤ) =
          zqBinom (Fintype.card F : ℤ) (k - 1) ((u : ℤ) - 1) := by
      rw [Nat.card_congr eMem, card_submodule_le_mem_finrank_eq u ⊥ i]
      have hnot_bot : stdBasisVec (Fin k) F i ∉ (⊥ : Submodule F (Fin k → F)) := by
        rw [Submodule.mem_bot]
        exact stdBasisVec_ne_zero (Fin k) F i
      simp only [hnot_bot, ↓reduceIte, finrank_bot, Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hcast : (Nat.card { U : Submodule F (Fin k → F) // Module.finrank F U = u } : ℤ) =
        (Nat.card { U : Submodule F (Fin k → F) //
          Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∈ U } : ℤ) +
        (Nat.card { U : Submodule F (Fin k → F) //
          Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∉ U } : ℤ) := by
      exact_mod_cast hsplit
    linarith
  rw [Nat.card_congr eSplit, hprod]
  have htermU : ∀ U ∈ Uset,
      (Nat.card { M : Matrix (Fin k) (Fin s) F //
          stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ∧ spanCols M Set.univ = U } : ℤ) *
        (Nat.card { N : Matrix (Fin k) (Fin (n - s)) F // U ⊔ spanCols N Set.univ = ⊤ } : ℤ) =
        phiSpanCount (Fintype.card F) (Module.finrank F U) s * tail (Module.finrank F U) :=
    fun U hU ↦ by rw [hM_card U hU, hN_card U]
  rw [Finset.sum_congr rfl htermU, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s + 1))
    (g := fun U : Submodule F (Fin k → F) ↦ Module.finrank F U)
    (fun U hU ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hU).2.1))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hconst : ∀ U ∈ Uset.filter (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u),
      phiSpanCount (Fintype.card F) (Module.finrank F U) s * tail (Module.finrank F U) =
        phiSpanCount (Fintype.card F) u s * tail u := fun U hU ↦ by
    rw [(Finset.mem_filter.mp hU).2]
  have hcardU :
      (Uset.filter (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u)).card =
        Nat.card { U : Submodule F (Fin k → F) //
          Module.finrank F U = u ∧ stdBasisVec (Fin k) F i ∉ U } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun U ↦ by
      simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hnot⟩, hdim⟩ ↦ ⟨hdim, hnot⟩,
        fun ⟨hdim, hnot⟩ ↦ ⟨⟨hdim ▸ hu_le, hnot⟩, hdim⟩⟩)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcardU, hU_not u]
  change _ = _ * tail u
  ring

/-- Claim `\ref{cl:genav}`: average expected random-access coverage depth `expTau G i` over all
rank-`k` `k × n` generator matrices `G` over a finite field `F` of cardinality `q`. -/
theorem avg_expTau_fullRank {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    [NeZero n] (hkn : k ≤ n) (i : Fin k) :
    (∑ G : { G : Matrix (Fin k) (Fin n) F // G.rank = k }, expTau G.1 i) /
        (Nat.card { G : Matrix (Fin k) (Fin n) F // G.rank = k } : ℝ) =
      ∑ s ∈ Finset.range n,
        ((n.choose s : ℝ) /
          ((∏ j ∈ Finset.range k, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ j)) *
            ((n - 1).choose s : ℝ))) *
        ∑ u ∈ Finset.range (s + 1),
          ((qBinom (Fintype.card F : ℤ) k u -
              zqBinom (Fintype.card F : ℤ) (k - 1) ((u : ℤ) - 1) : ℤ) : ℝ) *
            (phiSpanCount (Fintype.card F) u s : ℝ) *
            ∑ v ∈ Finset.Icc (k - u) k, ∑ l ∈ Finset.Icc u k,
              ((qBinom (Fintype.card F : ℤ) (k - u) (l - u) * (-1 : ℤ) ^ (k - l) *
                (Fintype.card F : ℤ) ^ ((k - l).choose 2) *
                qBinom (Fintype.card F : ℤ) l v : ℤ) : ℝ) *
              (phiSpanCount (Fintype.card F) v (n - s) : ℝ) := by
  have hsum := sum_expTau_subtype_eq (n := n) (k := k)
    (fun G : Matrix (Fin k) (Fin n) F ↦ G.rank = k) i (fun G hG ↦ by
      have htop : spanCols G Set.univ = ⊤ := (spanCols_univ_eq_top_iff_rank_eq G).mpr hG
      rw [htop]; exact Submodule.mem_top)
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl (fun S hS ↦ by
    have hZ := congrArg (Int.cast (R := ℝ)) (card_fullRank_notMem_spanCols (F := F) i S
      (Finset.mem_powersetCard.mp hS).2)
    push_cast at hZ
    exact hZ), Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, natCard_fullRankMatrices hkn]
  push_cast
  simp only [mul_assoc]
  ring

end GeneralAverage

end Papers.arxiv_2401_15722
