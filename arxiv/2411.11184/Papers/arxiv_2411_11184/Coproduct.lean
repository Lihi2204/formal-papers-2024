module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11184.ExpAndDilation

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Coproduct and Completed Tensor Square

This module formalizes §1.2 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): subword restriction $\omega^{\alpha|_I}$, the coproduct
$\Delta : \mathrm{Afr}_n \to \mathrm{Afr}_n \otimes_{\mathbb{R}} \mathrm{Afr}_n$ and its subword
formula, the completed tensor algebra
$\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$, the continuous
completed coproduct $\Delta : \overline{\mathrm{Afr}}_n \to \overline{\mathrm{Afr}}_n
\mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$, and the formal exponential/logarithm calculus
in $\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$.

## Main declarations

- `Papers.arxiv_2411_11184.subword`, `Papers.arxiv_2411_11184.coproductAfr`,
  `Papers.arxiv_2411_11184.coproductAfr_monomialAfr`: subword extraction and the coproduct on
  $\mathrm{Afr}_n$.
- `Papers.arxiv_2411_11184.AfrTensorComplete`, `Papers.arxiv_2411_11184.tensorCoeff`,
  `Papers.arxiv_2411_11184.tmulComplete`, `Papers.arxiv_2411_11184.tensorToComplete`:
  completed tensor square with concatenation multiplication and product topology.
- `Papers.arxiv_2411_11184.truncToAfr`, `Papers.arxiv_2411_11184.coproductComplete`,
  `Papers.arxiv_2411_11184.tensorCoeff_coproductComplete`,
  `Papers.arxiv_2411_11184.continuous_coproductComplete`: continuous extension of $\Delta$ to
  formal series and its shuffle-count coefficient formula.
- `Papers.arxiv_2411_11184.coproductComplete_seriesExp_of_primitive`,
  `Papers.arxiv_2411_11184.coproductComplete_seriesLog_of_grouplike`: coproduct compatibility
  with $\exp$ and $\ln$ for primitive and grouplike formal series.

## Source correspondence

- §1.2 (The coproduct, `arXiv:2411.11184`, `main.tex:453-525`):
  `subword`, `coproductAfr`, `coproductAfr_monomialAfr`, `AfrTensorComplete`, `tmulComplete`,
  `coproductComplete`, `continuous_coproductComplete`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped TensorProduct Topology

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordC (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordC

/-! ### Subword restrictions and the coproduct on $\mathrm{Afr}_n$ -/

/-- Subword $\alpha|_I$ obtained from $\alpha = \alpha_1 \dots \alpha_k$ by keeping letters at
positions $i \in I \subseteq \{0, \dots, k - 1\}$ in increasing order. -/
def subword {n : ℕ} (α : Word n) (I : Finset (Fin (wordLength α))) : Word n :=
  FreeMonoid.ofList (((List.finRange (wordLength α)).filter (· ∈ I)).map fun i ↦
    α.toList.get (i.cast (wordLength_def α)))

theorem toList_subword {n : ℕ} (α : Word n) (I : Finset (Fin (wordLength α))) :
    (subword α I).toList =
      ((List.finRange (wordLength α)).filter (· ∈ I)).map fun i ↦
        α.toList.get (i.cast (wordLength_def α)) := by
  rw [subword, FreeMonoid.toList_ofList]

@[simp]
theorem subword_empty {n : ℕ} (α : Word n) :
    subword α ∅ = 1 := by
  apply FreeMonoid.ext
  simp [subword]

@[simp]
theorem subword_univ {n : ℕ} (α : Word n) :
    subword α Finset.univ = α := by
  apply FreeMonoid.ext
  have hmap : List.map (fun i : Fin (wordLength α) ↦ α.toList.get (i.cast (wordLength_def α)))
      (List.finRange (wordLength α)) = α.toList := by
    refine List.ext_getElem (by simp [wordLength_def]) fun i hi1 hi2 ↦ by simp
  simpa [subword] using hmap

@[simp]
theorem wordLength_subword {n : ℕ} (α : Word n) (I : Finset (Fin (wordLength α))) :
    wordLength (subword α I) = I.card := by
  rw [wordLength_def, subword, FreeMonoid.toList_ofList, List.length_map]
  have hnodup : (List.finRange (wordLength α)).Nodup := List.nodup_finRange _
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext i
  simp

/-- Coproduct $\Delta : \mathrm{Afr}_n \to \mathrm{Afr}_n \otimes_{\mathbb{R}} \mathrm{Afr}_n$
defined on generators by $\Delta \omega_j = \omega_j \otimes 1 + 1 \otimes \omega_j$. -/
def coproductAfr (n : ℕ) : Afr n →ₐ[ℝ] Afr n ⊗[ℝ] Afr n :=
  FreeAlgebra.lift ℝ fun j ↦ omegaAfr n j ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] omegaAfr n j

@[simp]
theorem coproductAfr_omegaAfr (n : ℕ) (j : Fin n) :
    coproductAfr n (omegaAfr n j) = omegaAfr n j ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] omegaAfr n j := by
  simp [coproductAfr, omegaAfr_def]

private def shiftSubset {k : ℕ} (I : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  I.map ⟨Fin.succ, Fin.succ_injective k⟩

private def subwordList {n : ℕ} (l : List (Fin n)) (I : Finset (Fin l.length)) : Word n :=
  FreeMonoid.ofList (((List.finRange l.length).filter (· ∈ I)).map fun i ↦ l.get i)

private theorem subword_ofList_eq {n : ℕ} (l : List (Fin n))
    (I : Finset (Fin (wordLength (FreeMonoid.ofList l)))) :
    subword (FreeMonoid.ofList l) I =
      subwordList l (I.map (finCongr (wordLength_def _)).toEmbedding) := by
  apply FreeMonoid.ext
  have hlen : wordLength (FreeMonoid.ofList l) = l.length := by
    rw [wordLength_def, FreeMonoid.toList_ofList]
  have heq : ∀ (m : ℕ) (hm : m = l.length) (J : Finset (Fin m)),
      (((List.finRange m).filter (· ∈ J)).map fun i ↦ l.get (i.cast hm)) =
      (((List.finRange l.length).filter
        (· ∈ J.map (finCongr hm).toEmbedding)).map fun i ↦ l.get i) := by
    rintro m rfl J
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    simp [finCongr]
  simpa only [subword, subwordList, FreeMonoid.toList_ofList] using heq _ hlen I

private theorem subwordList_cons_notMem {n : ℕ} (a : Fin n) (l : List (Fin n))
    (I : Finset (Fin l.length)) :
    subwordList (a :: l) (shiftSubset I) = subwordList l I := by
  apply FreeMonoid.ext
  change List.map (fun i : Fin (l.length + 1) ↦ (a :: l).get i)
      (List.filter (fun i ↦ decide (i ∈ shiftSubset I)) (List.finRange (l.length + 1))) =
    List.map (fun i : Fin l.length ↦ l.get i)
      (List.filter (fun i ↦ decide (i ∈ I)) (List.finRange l.length))
  rw [List.finRange_succ, List.filter_cons]
  have h0 : ¬((0 : Fin (l.length + 1)) ∈ shiftSubset I) := by
    simp [shiftSubset, Fin.succ_ne_zero]
  rw [ite_eq_right (by simp [h0]), List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  have hmem : Fin.succ i ∈ shiftSubset I ↔ i ∈ I := by simp [shiftSubset]
  simp [decide_eq_decide.mpr hmem]

private theorem subwordList_cons_mem {n : ℕ} (a : Fin n) (l : List (Fin n))
    (I : Finset (Fin l.length)) :
    subwordList (a :: l) (insert 0 (shiftSubset I)) =
      FreeMonoid.of a * subwordList l I := by
  apply FreeMonoid.ext
  change List.map (fun i : Fin (l.length + 1) ↦ (a :: l).get i)
      (List.filter (fun i ↦ decide (i ∈ insert 0 (shiftSubset I)))
        (List.finRange (l.length + 1))) =
    [a] ++ List.map (fun i : Fin l.length ↦ l.get i)
      (List.filter (fun i ↦ decide (i ∈ I)) (List.finRange l.length))
  rw [List.finRange_succ, List.filter_cons,
    ite_eq_left (decide_eq_true (Finset.mem_insert_self 0 _)), List.map_cons,
    List.singleton_append, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  rw [List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  simp [shiftSubset, Fin.succ_ne_zero]

private theorem compl_shiftSubset {k : ℕ} (I : Finset (Fin k)) :
    (shiftSubset I)ᶜ = insert 0 (shiftSubset Iᶜ) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [shiftSubset, Fin.succ_ne_zero]
  · simp [shiftSubset, Fin.succ_ne_zero]

private theorem compl_insert_zero_shiftSubset {k : ℕ} (I : Finset (Fin k)) :
    (insert (0 : Fin (k + 1)) (shiftSubset I))ᶜ = shiftSubset Iᶜ := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [shiftSubset, Fin.succ_ne_zero]
  · simp [shiftSubset, Fin.succ_ne_zero]

private theorem coproductAfr_monomialAfr_ofList {n : ℕ} (l : List (Fin n)) :
    coproductAfr n (monomialAfr (FreeMonoid.ofList l)) =
      ∑ I : Finset (Fin l.length),
        monomialAfr (subwordList l I) ⊗ₜ[ℝ] monomialAfr (subwordList l Iᶜ) := by
  induction l with
  | nil =>
    have : Subsingleton (Finset (Fin ([] : List (Fin n)).length)) :=
      ⟨fun s t ↦ Finset.ext fun i ↦ Fin.elim0 i⟩
    rw [FreeMonoid.ofList_nil, monomialAfr_one, map_one, Fintype.sum_subsingleton _ ∅]
    have hc : (∅ : Finset (Fin ([] : List (Fin n)).length))ᶜ = ∅ := Subsingleton.elim _ _
    rw [hc]
    change 1 = monomialAfr (FreeMonoid.ofList []) ⊗ₜ[ℝ] monomialAfr (FreeMonoid.ofList [])
    simp [FreeMonoid.ofList_nil, Algebra.TensorProduct.one_def]
  | cons a l ih =>
    rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of,
      coproductAfr_omegaAfr, ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    let k := l.length
    let e0 : Finset (Fin k) ↪ Finset (Fin (k + 1)) :=
      ⟨fun I ↦ insert 0 (shiftSubset I), fun I J h ↦ by
        ext i
        have hi := Finset.ext_iff.mp h i.succ
        simpa [shiftSubset, Fin.succ_ne_zero] using hi⟩
    let e1 : Finset (Fin k) ↪ Finset (Fin (k + 1)) :=
      ⟨shiftSubset, fun I J h ↦ by
        ext i
        have hi := Finset.ext_iff.mp h i.succ
        simpa [shiftSubset] using hi⟩
    have he0 : ∀ I, e0 I = insert 0 (shiftSubset I) := fun _ ↦ rfl
    have he1 : ∀ I, e1 I = shiftSubset I := fun _ ↦ rfl
    have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
      rw [Finset.disjoint_left]
      rintro S hS0 hS1
      obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hS0
      obtain ⟨J, _, hJ⟩ := Finset.mem_map.mp hS1
      have h0in : (0 : Fin (k + 1)) ∈ shiftSubset J := by
        change (0 : Fin (k + 1)) ∈ e1 J
        rw [hJ]
        exact Finset.mem_insert_self 0 _
      simp [shiftSubset, Fin.succ_ne_zero] at h0in
    have huniv : (Finset.univ : Finset (Finset (Fin (k + 1)))) =
        Finset.univ.map e0 ∪ Finset.univ.map e1 := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ i.succ ∈ S
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · left
        refine ⟨I, Finset.ext fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j⟩
        · exact iff_of_true (Finset.mem_insert_self 0 _) h0
        · rw [he0]; simp [shiftSubset, I, Fin.succ_ne_zero]
      · right
        refine ⟨I, Finset.ext fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j⟩
        · rw [he1]
          exact iff_of_false (by simp [shiftSubset, Fin.succ_ne_zero]) h0
        · rw [he1]; simp [shiftSubset, I]
    change _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))),
      monomialAfr (subwordList (a :: l) S) ⊗ₜ[ℝ] monomialAfr (subwordList (a :: l) Sᶜ)
    rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    congr 1
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [he0, compl_insert_zero_shiftSubset, subwordList_cons_mem, subwordList_cons_notMem,
        monomialAfr_mul, monomialAfr_of, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [he1, compl_shiftSubset, subwordList_cons_notMem, subwordList_cons_mem,
        monomialAfr_mul, monomialAfr_of, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Subword coproduct formula:
$\Delta(\omega^\alpha) = \sum_{I \subseteq \{1, \dots, |\alpha|\}}
\omega^{\alpha|_I} \otimes \omega^{\alpha|_{I^c}}$. -/
theorem coproductAfr_monomialAfr {n : ℕ} (α : Word n) :
    coproductAfr n (monomialAfr α) =
      ∑ I : Finset (Fin (wordLength α)),
        monomialAfr (subword α I) ⊗ₜ[ℝ] monomialAfr (subword α Iᶜ) := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    rw [coproductAfr_monomialAfr_ofList l]
    have hlen : wordLength (FreeMonoid.ofList l) = l.length := by
      rw [wordLength_def, FreeMonoid.toList_ofList]
    let e : Finset (Fin (wordLength (FreeMonoid.ofList l))) ≃ Finset (Fin l.length) :=
      { toFun := fun I ↦ I.map (finCongr hlen).toEmbedding
        invFun := fun J ↦ J.map (finCongr hlen.symm).toEmbedding
        left_inv := fun I ↦ by ext i; simp [finCongr]
        right_inv := fun J ↦ by ext j; simp [finCongr] }
    refine (Fintype.sum_equiv e _ _ fun I ↦ ?_).symm
    have hcompl : e Iᶜ = (e I)ᶜ := by
      ext j
      simp [e]
    rw [subword_ofList_eq, subword_ofList_eq]
    change monomialAfr (subwordList l (e I)) ⊗ₜ[ℝ] monomialAfr (subwordList l (e Iᶜ)) =
      monomialAfr (subwordList l (e I)) ⊗ₜ[ℝ] monomialAfr (subwordList l (e I)ᶜ)
    rw [hcompl]

/-! ### Completed tensor square $\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes}
\overline{\mathrm{Afr}}_n$ and completed coproduct -/

/-- Completed tensor product $\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes}
\overline{\mathrm{Afr}}_n$ of formal series $\sum_{\alpha, \beta} \kappa_{\alpha, \beta}
\omega^\alpha \otimes \omega^\beta$ with componentwise concatenation multiplication. -/
def AfrTensorComplete (n : ℕ) : Type := Word n × Word n → ℝ

@[instance_reducible]
private def decidableEqWordPair (n : ℕ) : DecidableEq (Word n × Word n) :=
  inferInstance

attribute [local instance] decidableEqWordPair

instance instAddCommGroupAfrTensorComplete (n : ℕ) : AddCommGroup (AfrTensorComplete n) :=
  inferInstanceAs (AddCommGroup (Word n × Word n → ℝ))

instance instModuleAfrTensorComplete (n : ℕ) : Module ℝ (AfrTensorComplete n) :=
  inferInstanceAs (Module ℝ (Word n × Word n → ℝ))

/-- Coefficient $\kappa_{\alpha, \beta}$ of $\omega^\alpha \otimes \omega^\beta$ in
$\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$. -/
def tensorCoeff {n : ℕ} (α β : Word n) : AfrTensorComplete n →ₗ[ℝ] ℝ where
  toFun t := t (α, β)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Construct a completed tensor series from its word-pair coefficients. -/
def ofTensorCoeff {n : ℕ} (f : Word n → Word n → ℝ) : AfrTensorComplete n :=
  fun p ↦ f p.1 p.2

@[simp]
theorem tensorCoeff_ofTensorCoeff {n : ℕ} (f : Word n → Word n → ℝ) (α β : Word n) :
    tensorCoeff α β (ofTensorCoeff f) = f α β := by rfl

@[ext]
theorem AfrTensorComplete.ext {n : ℕ} {s t : AfrTensorComplete n}
    (h : ∀ α β, tensorCoeff α β s = tensorCoeff α β t) : s = t :=
  funext fun p ↦ h p.1 p.2

@[simp]
theorem tensorCoeff_zero {n : ℕ} (α β : Word n) :
    tensorCoeff α β (0 : AfrTensorComplete n) = 0 := by rfl

@[simp]
theorem tensorCoeff_add {n : ℕ} (α β : Word n) (s t : AfrTensorComplete n) :
    tensorCoeff α β (s + t) = tensorCoeff α β s + tensorCoeff α β t := by rfl

@[simp]
theorem tensorCoeff_neg {n : ℕ} (α β : Word n) (s : AfrTensorComplete n) :
    tensorCoeff α β (-s) = -tensorCoeff α β s := by rfl

@[simp]
theorem tensorCoeff_sub {n : ℕ} (α β : Word n) (s t : AfrTensorComplete n) :
    tensorCoeff α β (s - t) = tensorCoeff α β s - tensorCoeff α β t := by rfl

theorem tensorCoeff_smul {n : ℕ} (α β : Word n) (r : ℝ) (s : AfrTensorComplete n) :
    tensorCoeff α β (r • s) = r * tensorCoeff α β s := by rfl

instance instOneAfrTensorComplete (n : ℕ) : One (AfrTensorComplete n) where
  one := ofTensorCoeff fun α β ↦ @ite ℝ (α = 1 ∧ β = 1) (Classical.propDecidable _) 1 0

theorem tensorCoeff_one_eq_ite {n : ℕ} [DecidableEq (Word n)] (α β : Word n) :
    tensorCoeff α β (1 : AfrTensorComplete n) = if α = 1 ∧ β = 1 then 1 else 0 := by
  have h : tensorCoeff α β (1 : AfrTensorComplete n) =
      @ite ℝ (α = 1 ∧ β = 1) (Classical.propDecidable _) 1 0 := by rfl
  rw [h]
  split_ifs <;> rfl

@[simp]
theorem tensorCoeff_one_one (n : ℕ) :
    tensorCoeff (1 : Word n) 1 (1 : AfrTensorComplete n) = 1 := by
  rw [tensorCoeff_one_eq_ite, ite_eq_left ⟨rfl, rfl⟩]

instance instMulAfrTensorComplete (n : ℕ) : Mul (AfrTensorComplete n) where
  mul s t := ofTensorCoeff fun α β ↦
    ∑ p ∈ Finset.mulAntidiagonal α, ∑ q ∈ Finset.mulAntidiagonal β,
      tensorCoeff p.1 q.1 s * tensorCoeff p.2 q.2 t

theorem tensorCoeff_mul {n : ℕ} (α β : Word n) (s t : AfrTensorComplete n) :
    tensorCoeff α β (s * t) =
      ∑ p ∈ Finset.mulAntidiagonal α, ∑ q ∈ Finset.mulAntidiagonal β,
        tensorCoeff p.1 q.1 s * tensorCoeff p.2 q.2 t := by rfl

private theorem mulAntidiagonal_assoc_sum {A : Type*} [Monoid A] [Finset.HasMulAntidiagonal A]
    (α : A) (f : A → A → A → ℝ) :
    ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ p2 ∈ Finset.mulAntidiagonal p1.1,
      f p2.1 p2.2 p1.2 =
    ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ p2 ∈ Finset.mulAntidiagonal p1.2,
      f p1.1 p2.1 p2.2 := by
  classical
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s ↦ ⟨(s.2.1, s.2.2 * s.1.2), (s.2.2, s.1.2)⟩)
    (fun t ↦ ⟨(t.1.1 * t.2.1, t.2.2), (t.1.1, t.2.1)⟩)
    (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · rcases s with ⟨⟨a12, a3⟩, ⟨a1, a2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs ⊢
    exact ⟨by rw [← mul_assoc, hs.2, hs.1], trivial⟩
  · rcases t with ⟨⟨a1, a23⟩, ⟨a2, a3⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at ht ⊢
    exact ⟨by rw [mul_assoc, ht.2, ht.1], trivial⟩
  · rcases s with ⟨⟨a12, a3⟩, ⟨a1, a2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs
    obtain ⟨_, h2⟩ := hs
    subst h2
    rfl
  · rcases t with ⟨⟨a1, a23⟩, ⟨a2, a3⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at ht
    obtain ⟨_, h2⟩ := ht
    subst h2
    rfl

instance instRingAfrTensorComplete (n : ℕ) : Ring (AfrTensorComplete n) :=
  { (inferInstance : AddCommGroup (AfrTensorComplete n)) with
    one := 1
    mul := (· * ·)
    one_mul := fun s ↦ by
      ext α β
      rw [tensorCoeff_mul, Finset.sum_eq_single (1, α)]
      · rw [Finset.sum_eq_single (1, β)]
        · simp
        · intro q hq hne
          have hq1 : q.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by
            have := Finset.mem_mulAntidiagonal.mp hq; simpa [h1] using this))
          rw [tensorCoeff_one_eq_ite, ite_eq_right (by simp [hq1]), zero_mul]
        · simp
      · intro p hp hne
        have hp1 : p.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by
          have := Finset.mem_mulAntidiagonal.mp hp; simpa [h1] using this))
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [tensorCoeff_one_eq_ite, ite_eq_right (by simp [hp1]), zero_mul]
      · simp
    mul_one := fun s ↦ by
      ext α β
      rw [tensorCoeff_mul, Finset.sum_eq_single (α, 1)]
      · rw [Finset.sum_eq_single (β, 1)]
        · simp
        · intro q hq hne
          have hq2 : q.2 ≠ 1 := fun h2 ↦ hne (Prod.ext (by
            have := Finset.mem_mulAntidiagonal.mp hq; simpa [h2] using this) h2)
          rw [tensorCoeff_one_eq_ite, ite_eq_right (by simp [hq2]), mul_zero]
        · simp
      · intro p hp hne
        have hp2 : p.2 ≠ 1 := fun h2 ↦ hne (Prod.ext (by
          have := Finset.mem_mulAntidiagonal.mp hp; simpa [h2] using this) h2)
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [tensorCoeff_one_eq_ite, ite_eq_right (by simp [hp2]), mul_zero]
      · simp
    zero_mul := fun s ↦ by ext α β; simp [tensorCoeff_mul]
    mul_zero := fun s ↦ by ext α β; simp [tensorCoeff_mul]
    left_distrib := fun r s t ↦ by
      ext α β; simp [tensorCoeff_mul, mul_add, Finset.sum_add_distrib]
    right_distrib := fun r s t ↦ by
      ext α β; simp [tensorCoeff_mul, add_mul, Finset.sum_add_distrib]
    mul_assoc := fun r s t ↦ by
      ext α β
      simp only [tensorCoeff_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ q1 ∈ Finset.mulAntidiagonal β,
            ∑ p2 ∈ Finset.mulAntidiagonal p1.1, ∑ q2 ∈ Finset.mulAntidiagonal q1.1,
              tensorCoeff p2.1 q2.1 r * tensorCoeff p2.2 q2.2 s * tensorCoeff p1.2 q1.2 t
          = ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ p2 ∈ Finset.mulAntidiagonal p1.1,
              ∑ q1 ∈ Finset.mulAntidiagonal β, ∑ q2 ∈ Finset.mulAntidiagonal q1.1,
                tensorCoeff p2.1 q2.1 r * tensorCoeff p2.2 q2.2 s * tensorCoeff p1.2 q1.2 t :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ p2 ∈ Finset.mulAntidiagonal p1.2,
              ∑ q1 ∈ Finset.mulAntidiagonal β, ∑ q2 ∈ Finset.mulAntidiagonal q1.1,
                tensorCoeff p1.1 q2.1 r * tensorCoeff p2.1 q2.2 s * tensorCoeff p2.2 q1.2 t :=
            mulAntidiagonal_assoc_sum α fun a1 a2 a3 ↦
              ∑ q1 ∈ Finset.mulAntidiagonal β, ∑ q2 ∈ Finset.mulAntidiagonal q1.1,
                tensorCoeff a1 q2.1 r * tensorCoeff a2 q2.2 s * tensorCoeff a3 q1.2 t
        _ = ∑ p1 ∈ Finset.mulAntidiagonal α, ∑ p2 ∈ Finset.mulAntidiagonal p1.2,
              ∑ q1 ∈ Finset.mulAntidiagonal β, ∑ q2 ∈ Finset.mulAntidiagonal q1.2,
                tensorCoeff p1.1 q1.1 r * (tensorCoeff p2.1 q2.1 s * tensorCoeff p2.2 q2.2 t) := by
            refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
            have := mulAntidiagonal_assoc_sum β fun b1 b2 b3 ↦
              tensorCoeff p1.1 b1 r * tensorCoeff p2.1 b2 s * tensorCoeff p2.2 b3 t
            simpa only [mul_assoc] using this
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm }

instance instAlgebraAfrTensorComplete (n : ℕ) : Algebra ℝ (AfrTensorComplete n) :=
  Algebra.ofModule
    (fun r s t ↦ by ext α β; simp [tensorCoeff_mul, mul_assoc, Finset.mul_sum])
    (fun r s t ↦ by
      ext α β
      simp only [tensorCoeff_mul, tensorCoeff_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

instance instTopologicalSpaceAfrTensorComplete (n : ℕ) :
    TopologicalSpace (AfrTensorComplete n) :=
  inferInstanceAs (TopologicalSpace (Word n × Word n → ℝ))

instance instT2SpaceAfrTensorComplete (n : ℕ) : T2Space (AfrTensorComplete n) :=
  inferInstanceAs (T2Space (Word n × Word n → ℝ))

instance instIsTopologicalAddGroupAfrTensorComplete (n : ℕ) :
    IsTopologicalAddGroup (AfrTensorComplete n) :=
  inferInstanceAs (IsTopologicalAddGroup (Word n × Word n → ℝ))

@[continuity, fun_prop]
theorem continuous_tensorCoeff {n : ℕ} (α β : Word n) :
    Continuous (tensorCoeff α β : AfrTensorComplete n → ℝ) :=
  continuous_apply (α, β)

theorem continuous_tensor_iff_forall_coeff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → AfrTensorComplete n} :
    Continuous f ↔ ∀ α β : Word n, Continuous (fun x ↦ tensorCoeff α β (f x)) := by
  have hpi : Continuous (fun x (p : Word n × Word n) ↦ tensorCoeff p.1 p.2 (f x)) ↔
      ∀ p : Word n × Word n, Continuous (fun x ↦ tensorCoeff p.1 p.2 (f x)) :=
    continuous_pi_iff
  exact hpi.trans ⟨fun h α β ↦ h (α, β), fun h ⟨α, β⟩ ↦ h α β⟩

instance instContinuousMulAfrTensorComplete (n : ℕ) : ContinuousMul (AfrTensorComplete n) where
  continuous_mul := by
    rw [continuous_tensor_iff_forall_coeff]
    intro α β
    simp_rw [tensorCoeff_mul]
    fun_prop

instance instIsTopologicalRingAfrTensorComplete (n : ℕ) :
    IsTopologicalRing (AfrTensorComplete n) where

/-- Elementary tensor $x \otimes y \in \overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes}
\overline{\mathrm{Afr}}_n$ of two formal series. -/
def tmulComplete {n : ℕ} : AfrComplete n →ₗ[ℝ] AfrComplete n →ₗ[ℝ] AfrTensorComplete n :=
  LinearMap.mk₂ ℝ (fun x y ↦ ofTensorCoeff fun α β ↦ coeff α x * coeff β y)
    (fun x₁ x₂ y ↦ by ext α β; simp [add_mul])
    (fun r x y ↦ by ext α β; simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext α β; simp [mul_add])
    (fun r x y ↦ by ext α β; simp [mul_left_comm])

@[simp]
theorem tensorCoeff_tmulComplete {n : ℕ} (α β : Word n) (x y : AfrComplete n) :
    tensorCoeff α β (tmulComplete x y) = coeff α x * coeff β y := by rfl

@[simp]
theorem tmulComplete_one_one (n : ℕ) :
    tmulComplete (1 : AfrComplete n) 1 = 1 := by
  ext α β
  rw [tensorCoeff_tmulComplete, coeff_one_eq_ite, coeff_one_eq_ite, tensorCoeff_one_eq_ite]
  split_ifs <;> simp_all

@[simp]
theorem tmulComplete_mul_tmulComplete {n : ℕ} (x₁ y₁ x₂ y₂ : AfrComplete n) :
    tmulComplete x₁ y₁ * tmulComplete x₂ y₂ = tmulComplete (x₁ * x₂) (y₁ * y₂) := by
  ext α β
  rw [tensorCoeff_mul, tensorCoeff_tmulComplete, coeff_mul, coeff_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [tensorCoeff_tmulComplete, tensorCoeff_tmulComplete]
    ring

theorem tmulComplete_pow {n : ℕ} (x y : AfrComplete n) (m : ℕ) :
    (tmulComplete x y) ^ m = tmulComplete (x ^ m) (y ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, tmulComplete_mul_tmulComplete, pow_succ, pow_succ]

@[continuity, fun_prop]
theorem continuous_tmulComplete {n : ℕ} :
    Continuous (fun p : AfrComplete n × AfrComplete n ↦ tmulComplete p.1 p.2) := by
  rw [continuous_tensor_iff_forall_coeff]
  intro α β
  simp_rw [tensorCoeff_tmulComplete]
  exact ((continuous_coeff α).comp continuous_fst).mul ((continuous_coeff β).comp continuous_snd)

/-- Canonical algebra embedding $\mathrm{Afr}_n \otimes_{\mathbb{R}} \mathrm{Afr}_n
\hookrightarrow \overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$. -/
def tensorToComplete (n : ℕ) : Afr n ⊗[ℝ] Afr n →ₐ[ℝ] AfrTensorComplete n :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift (LinearMap.compl₂ (tmulComplete.comp (afrToComplete n).toLinearMap)
      (afrToComplete n).toLinearMap))
    (fun x₁ x₂ y₁ y₂ ↦ by simp [map_mul])
    (by simp)

@[simp]
theorem tensorToComplete_tmul {n : ℕ} (x y : Afr n) :
    tensorToComplete n (x ⊗ₜ[ℝ] y) = tmulComplete (afrToComplete n x) (afrToComplete n y) := by
  simp [tensorToComplete]

theorem tensorCoeff_tensorToComplete {n : ℕ} (α β : Word n) (t : Afr n ⊗[ℝ] Afr n) :
    tensorCoeff α β (tensorToComplete n t) =
      TensorProduct.lid ℝ ℝ (TensorProduct.map (coeffAfr α) (coeffAfr β) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.map_tmul]
  | add s t hs ht => simp [hs, ht]

/-- The canonical algebra map $\mathrm{Afr}_n \otimes \mathrm{Afr}_n \to
\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$ is injective. -/
theorem tensorToComplete_injective (n : ℕ) : Function.Injective (tensorToComplete n) := by
  let b := FreeAlgebra.basisFreeMonoid ℝ (Fin n)
  let bb := b.tensorProduct b
  intro s t hst
  apply bb.ext_elem
  rintro ⟨α, β⟩
  have hc := congrArg (tensorCoeff α β) hst
  rw [tensorCoeff_tensorToComplete, tensorCoeff_tensorToComplete] at hc
  have hcoord : ∀ u : Afr n ⊗[ℝ] Afr n,
      bb.coord (α, β) u =
        TensorProduct.lid ℝ ℝ (TensorProduct.map (coeffAfr α) (coeffAfr β) u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      simp [bb, b, Module.Basis.coord_apply, coeffAfr_apply, mul_comm]
    | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  change bb.coord (α, β) s = bb.coord (α, β) t
  rw [hcoord, hcoord, hc]

/-- Truncated series $\sum_{j \le N} x^{[j]} \in \mathrm{Afr}_n$. -/
def truncToAfr {n : ℕ} (N : ℕ) (x : AfrComplete n) : Afr n :=
  ∑ j ∈ Finset.range (N + 1), ∑ α ∈ finiteWordsOfLength n j, coeff α x • monomialAfr α

theorem coeffAfr_truncToAfr_of_le {n N : ℕ} {α : Word n} (hα : wordLength α ≤ N)
    (x : AfrComplete n) :
    coeffAfr α (truncToAfr N x) = coeff α x := by
  rw [truncToAfr, map_sum, Finset.sum_eq_single (wordLength α)]
  · rw [map_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [coeffAfr_monomialAfr_of_ne (Ne.symm hβα)]
    · intro hnot
      exact (hnot (mem_finiteWordsOfLength.mpr rfl)).elim
  · intro j _ hj
    rw [map_sum]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [mem_finiteWordsOfLength] at hβ
    have hne : α ≠ β := fun h ↦ hj (by rw [← hβ, ← h])
    simp [coeffAfr_monomialAfr_of_ne hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

private theorem tensorCoeff_coproductAfr_monomialAfr_eq_zero {n : ℕ} {μ α β : Word n}
    (hne : wordLength μ ≠ wordLength α + wordLength β) :
    tensorCoeff α β (tensorToComplete n (coproductAfr n (monomialAfr μ))) = 0 := by
  rw [coproductAfr_monomialAfr, map_sum, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [tensorToComplete_tmul, tensorCoeff_tmulComplete, afrToComplete_monomialAfr,
    afrToComplete_monomialAfr]
  by_cases h1 : α = subword μ I
  · have h2 : β ≠ subword μ Iᶜ := by
      intro h2
      apply hne
      have hcard : I.card + Iᶜ.card = wordLength μ := by simp
      rw [h1, h2, wordLength_subword, wordLength_subword, hcard]
    rw [coeff_monomial_of_ne h2, mul_zero]
  · rw [coeff_monomial_of_ne h1, zero_mul]

private theorem tensorCoeff_coproductAfr_congr {n : ℕ} {x y : Afr n} {N : ℕ}
    (hxy : ∀ μ : Word n, wordLength μ ≤ N → coeffAfr μ x = coeffAfr μ y)
    {α β : Word n} (hαβ : wordLength α + wordLength β ≤ N) :
    tensorCoeff α β (tensorToComplete n (coproductAfr n x)) =
      tensorCoeff α β (tensorToComplete n (coproductAfr n y)) := by
  let b := FreeAlgebra.basisFreeMonoid ℝ (Fin n)
  have hexp : ∀ z : Afr n, tensorCoeff α β (tensorToComplete n (coproductAfr n z)) =
      ∑ μ ∈ TauCeti.WordSeries.wordsOfLengthLe N,
        coeffAfr μ z * tensorCoeff α β (tensorToComplete n (coproductAfr n (monomialAfr μ))) := by
    intro z
    have hlin : (tensorCoeff α β).comp ((tensorToComplete n).toLinearMap.comp
        (coproductAfr n).toLinearMap) =
        ∑ μ ∈ TauCeti.WordSeries.wordsOfLengthLe N,
          tensorCoeff α β (tensorToComplete n (coproductAfr n (monomialAfr μ))) • coeffAfr μ := by
      refine b.ext fun ν ↦ ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, b, ← monomialAfr_def]
      by_cases hν : wordLength ν ≤ N
      · rw [Finset.sum_eq_single ν]
        · rw [coeffAfr_monomialAfr_self, mul_one]
        · intro μ _ hμν
          rw [coeffAfr_monomialAfr_of_ne hμν, mul_zero]
        · intro hnot
          have hν' : ν ∈ TauCeti.WordSeries.wordsOfLengthLe N :=
            TauCeti.WordSeries.mem_wordsOfLengthLe.mpr (by rwa [← wordLength_def])
          exact (hnot hν').elim
      · have hne : wordLength ν ≠ wordLength α + wordLength β := by omega
        rw [tensorCoeff_coproductAfr_monomialAfr_eq_zero hne]
        symm
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        have hμN : wordLength μ ≤ N := by
          rw [wordLength_def]; exact TauCeti.WordSeries.mem_wordsOfLengthLe.mp hμ
        have hne_word : μ ≠ ν := fun h ↦ hν (h ▸ hμN)
        rw [coeffAfr_monomialAfr_of_ne hne_word, mul_zero]
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_comm] using DFunLike.congr_fun hlin z
  rw [hexp x, hexp y]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [hxy μ (by rw [wordLength_def]; exact TauCeti.WordSeries.mem_wordsOfLengthLe.mp hμ)]

/-- Completed coproduct $\Delta : \overline{\mathrm{Afr}}_n \to
\overline{\mathrm{Afr}}_n \mathbin{\widehat\otimes} \overline{\mathrm{Afr}}_n$ extending
`coproductAfr` continuously. -/
def coproductComplete (n : ℕ) : AfrComplete n →ₐ[ℝ] AfrTensorComplete n where
  toFun x := ofTensorCoeff fun α β ↦
    tensorCoeff α β (tensorToComplete n
      (coproductAfr n (truncToAfr (wordLength α + wordLength β) x)))
  map_one' := by
    ext α β
    rw [tensorCoeff_ofTensorCoeff]
    rw [tensorCoeff_coproductAfr_congr (y := 1) (N := wordLength α + wordLength β)
      (fun μ hμ ↦ by
        rw [coeffAfr_truncToAfr_of_le hμ, ← coeff_afrToComplete μ 1, map_one (afrToComplete n)])
      le_rfl, map_one, map_one]
  map_mul' x y := by
    ext α β
    rw [tensorCoeff_ofTensorCoeff]
    let N := wordLength α + wordLength β
    have hmul : ∀ μ : Word n, wordLength μ ≤ N →
        coeffAfr μ (truncToAfr N (x * y)) = coeffAfr μ (truncToAfr N x * truncToAfr N y) := by
      intro μ hμ
      rw [coeffAfr_truncToAfr_of_le hμ, ← coeff_afrToComplete μ (truncToAfr N x * truncToAfr N y),
        map_mul (afrToComplete n), coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hlen : wordLength uv.1 + wordLength uv.2 = wordLength μ := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
      rw [coeff_afrToComplete, coeff_afrToComplete,
        coeffAfr_truncToAfr_of_le (by omega), coeffAfr_truncToAfr_of_le (by omega)]
    rw [tensorCoeff_coproductAfr_congr hmul le_rfl, map_mul, map_mul, tensorCoeff_mul,
      tensorCoeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hp_len : wordLength p.1 + wordLength p.2 = wordLength α := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hp]
    have hq_len : wordLength q.1 + wordLength q.2 = wordLength β := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hq]
    rw [tensorCoeff_ofTensorCoeff, tensorCoeff_ofTensorCoeff]
    rw [tensorCoeff_coproductAfr_congr (x := truncToAfr (wordLength p.1 + wordLength q.1) x)
        (y := truncToAfr N x) (N := wordLength p.1 + wordLength q.1)
        (fun μ hμ ↦ by
          rw [coeffAfr_truncToAfr_of_le hμ, coeffAfr_truncToAfr_of_le (by omega)]) le_rfl,
      tensorCoeff_coproductAfr_congr (x := truncToAfr (wordLength p.2 + wordLength q.2) y)
        (y := truncToAfr N y) (N := wordLength p.2 + wordLength q.2)
        (fun μ hμ ↦ by
          rw [coeffAfr_truncToAfr_of_le hμ, coeffAfr_truncToAfr_of_le (by omega)]) le_rfl]
  map_zero' := by
    ext α β
    rw [tensorCoeff_ofTensorCoeff]
    rw [tensorCoeff_coproductAfr_congr (y := 0) (N := wordLength α + wordLength β)
      (fun μ hμ ↦ by rw [coeffAfr_truncToAfr_of_le hμ]; simp) le_rfl, map_zero, map_zero]
  map_add' x y := by
    ext α β
    rw [tensorCoeff_add, tensorCoeff_ofTensorCoeff, tensorCoeff_ofTensorCoeff,
      tensorCoeff_ofTensorCoeff]
    have hadd : truncToAfr (wordLength α + wordLength β) (x + y) =
        truncToAfr (wordLength α + wordLength β) x +
          truncToAfr (wordLength α + wordLength β) y := by
      simp [truncToAfr, add_smul, Finset.sum_add_distrib]
    rw [hadd, map_add, map_add, tensorCoeff_add]
  commutes' r := by
    ext α β
    rw [tensorCoeff_ofTensorCoeff]
    rw [tensorCoeff_coproductAfr_congr (y := algebraMap ℝ (Afr n) r)
      (N := wordLength α + wordLength β)
      (fun μ hμ ↦ by
        rw [coeffAfr_truncToAfr_of_le hμ, ← coeff_afrToComplete μ (algebraMap ℝ (Afr n) r),
          AlgHom.commutes]) le_rfl,
      AlgHom.commutes, AlgHom.commutes]

/-- Coefficient of $\omega^\alpha \otimes \omega^\beta$ in $\Delta(x)$ as a weighted sum over
shuffles $\mu$ of $\alpha$ and $\beta$. -/
theorem tensorCoeff_coproductComplete {n : ℕ} (α β : Word n) (x : AfrComplete n) :
    tensorCoeff α β (coproductComplete n x) =
      ∑ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
        coeff μ x *
          (Nat.card {I : Finset (Fin (wordLength μ)) //
            subword μ I = α ∧ subword μ Iᶜ = β} : ℝ) := by
  classical
  change tensorCoeff α β (tensorToComplete n
    (coproductAfr n (truncToAfr (wordLength α + wordLength β) x))) = _
  rw [truncToAfr, map_sum, map_sum, map_sum,
    Finset.sum_eq_single (wordLength α + wordLength β)]
  · simp_rw [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    rw [coproductAfr_monomialAfr, map_sum, map_sum]
    simp only [tensorToComplete_tmul, tensorCoeff_tmulComplete, afrToComplete_monomialAfr,
      coeff_monomial_eq_ite, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases h : subword μ I = α ∧ subword μ Iᶜ = β
    · have h' : β = subword μ Iᶜ ∧ α = subword μ I := ⟨h.2.symm, h.1.symm⟩
      rw [ite_eq_left h', ite_eq_left h, Nat.cast_one]
    · have h' : ¬(β = subword μ Iᶜ ∧ α = subword μ I) := fun ⟨h2, h1⟩ ↦ h ⟨h1.symm, h2.symm⟩
      rw [ite_eq_right h', ite_eq_right h, Nat.cast_zero]
  · intro j _ hj
    simp_rw [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [mem_finiteWordsOfLength] at hμ
    rw [tensorCoeff_coproductAfr_monomialAfr_eq_zero (by omega), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

@[continuity, fun_prop]
theorem continuous_coproductComplete (n : ℕ) :
    Continuous (coproductComplete n : AfrComplete n → AfrTensorComplete n) := by
  rw [continuous_tensor_iff_forall_coeff]
  intro α β
  simp_rw [tensorCoeff_coproductComplete]
  fun_prop

theorem coproductComplete_afrToComplete {n : ℕ} (x : Afr n) :
    coproductComplete n (afrToComplete n x) = tensorToComplete n (coproductAfr n x) := by
  ext α β
  change tensorCoeff α β (tensorToComplete n
    (coproductAfr n (truncToAfr (wordLength α + wordLength β) (afrToComplete n x)))) = _
  exact tensorCoeff_coproductAfr_congr
    (fun μ hμ ↦ by rw [coeffAfr_truncToAfr_of_le hμ, coeff_afrToComplete]) le_rfl

@[simp]
theorem coproductComplete_omega (n : ℕ) (j : Fin n) :
    coproductComplete n (omega n j) = tmulComplete (omega n j) 1 + tmulComplete 1 (omega n j) := by
  rw [← afrToComplete_omegaAfr, coproductComplete_afrToComplete, coproductAfr_omegaAfr,
    map_add, tensorToComplete_tmul, tensorToComplete_tmul, map_one, afrToComplete_omegaAfr]

theorem coproductComplete_dilation {n : ℕ} (ξ : ℝ) (x : AfrComplete n) :
    coproductComplete n (dilation ξ x) =
      ofTensorCoeff fun α β ↦ ξ ^ (wordLength α + wordLength β) *
        tensorCoeff α β (coproductComplete n x) := by
  ext α β
  rw [tensorCoeff_ofTensorCoeff, tensorCoeff_coproductComplete, tensorCoeff_coproductComplete,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hlen : wordLength μ = wordLength α + wordLength β := mem_finiteWordsOfLength.mp hμ
  have hpow : ξ ^ wordLength μ = ξ ^ (wordLength α + wordLength β) := congrArg (ξ ^ ·) hlen
  rw [coeff_dilation, hpow]
  ring

theorem coproductComplete_homogPart {n : ℕ} (j : ℕ) (x : AfrComplete n) (α β : Word n) :
    tensorCoeff α β (coproductComplete n (homogPart j x)) =
      if wordLength α + wordLength β = j then tensorCoeff α β (coproductComplete n x) else 0 := by
  rw [tensorCoeff_coproductComplete, tensorCoeff_coproductComplete]
  split_ifs with h
  · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [coeff_homogPart_of_eq (by rw [mem_finiteWordsOfLength.mp hμ, h])]
  · refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [coeff_homogPart_of_ne (by rw [mem_finiteWordsOfLength.mp hμ]; exact h), zero_mul]

private theorem coeff_seriesExp_eq_sum_of_le {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) {α : Word n} {N : ℕ} (hN : wordLength α ≤ N) :
    coeff α (seriesExp x) =
      ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ)⁻¹) * coeff α (x ^ m) := by
  rw [coeff_seriesExp]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [coeff_pow_eq_zero_of_wordLength_lt hx (by omega), mul_zero]

private theorem tensorCoeff_tmulComplete_seriesExp {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) (α β : Word n) :
    ∑ m ∈ Finset.range (wordLength α + wordLength β + 1),
        ((m.factorial : ℝ)⁻¹) *
          tensorCoeff α β ((tmulComplete x (1 : AfrComplete n) + tmulComplete 1 x) ^ m) =
      tensorCoeff α β (tmulComplete (seriesExp x) (seriesExp x)) := by
  let N := wordLength α + wordLength β
  have hcomm : Commute (tmulComplete x (1 : AfrComplete n)) (tmulComplete 1 x) := by
    simp [Commute, SemiconjBy]
  rw [tensorCoeff_tmulComplete,
    coeff_seriesExp_eq_sum_of_le hx (N := N) (by omega),
    coeff_seriesExp_eq_sum_of_le hx (N := N) (by omega)]
  have hlhs : ∑ m ∈ Finset.range (N + 1),
      ((m.factorial : ℝ)⁻¹) * tensorCoeff α β ((tmulComplete x 1 + tmulComplete 1 x) ^ m) =
      ∑ m ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal m,
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcomm.add_pow', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hm := Finset.mem_antidiagonal.mp hij
    rw [tmulComplete_pow, tmulComplete_pow, one_pow, one_pow, tmulComplete_mul_tmulComplete,
      mul_one, one_mul, ← Nat.cast_smul_eq_nsmul ℝ, tensorCoeff_smul, tensorCoeff_tmulComplete]
    have hchoose : (m.choose ij.1 : ℝ) * ((m.factorial : ℝ)⁻¹) =
        ((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹) := by
      have hfac : (m.choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast (by
          rw [← hm]
          simpa [Nat.add_sub_cancel_left] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2))
      have hf1 : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      linarith
    calc ((m.factorial : ℝ)⁻¹) *
          ((m.choose ij.1 : ℝ) * (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)))
        = ((m.choose ij.1 : ℝ) * ((m.factorial : ℝ)⁻¹)) *
            (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)) := by ring
      _ = _ := by rw [hchoose]
  rw [hlhs, Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  have hbij : ∑ s ∈ (Finset.range (N + 1)).sigma Finset.antidiagonal,
      (((s.2.1.factorial : ℝ)⁻¹) * ((s.2.2.factorial : ℝ)⁻¹)) *
        (coeff α (x ^ s.2.1) * coeff β (x ^ s.2.2)) =
      ∑ ij ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun ij ↦ ij.1 + ij.2 ≤ N),
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)) := by
    refine Finset.sum_nbij' (fun s ↦ s.2) (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
      (fun s hs ↦ ?_) (fun ij hij ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · rw [Finset.mem_filter] at hij
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
      dsimp only
      omega
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      exact Sigma.ext hs.2 (by simp)
  rw [hbij]
  have hsub : ∑ ij ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun ij ↦ ij.1 + ij.2 ≤ N),
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)) =
      ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          (coeff α (x ^ ij.1) * coeff β (x ^ ij.2)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
    simp only [Finset.mem_filter, not_and] at hnot
    have hgt : N < ij.1 + ij.2 := by have := hnot hij; omega
    by_cases h1 : wordLength α < ij.1
    · rw [coeff_pow_eq_zero_of_wordLength_lt hx h1, zero_mul, mul_zero]
    · rw [coeff_pow_eq_zero_of_wordLength_lt hx (α := β) (by omega), mul_zero, mul_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun ij _ ↦ by ring

/-- The exponential of a primitive formal series is grouplike:
$\Delta(\exp x) = \exp x \otimes \exp x$. -/
theorem coproductComplete_seriesExp_of_primitive {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n)
    (hprim : coproductComplete n x = tmulComplete x 1 + tmulComplete 1 x) :
    coproductComplete n (seriesExp x) = tmulComplete (seriesExp x) (seriesExp x) := by
  have hsum := (hasSum_seriesExp hx).map (coproductComplete n).toAddMonoidHom
    (continuous_coproductComplete n)
  ext α β
  have hsum_ab := hsum.map (tensorCoeff α β).toAddMonoidHom (continuous_tensorCoeff α β)
  let N := wordLength α + wordLength β
  have hfin : ∀ m ∉ Finset.range (N + 1),
      tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • x ^ m)) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [map_smul, tensorCoeff_smul, tensorCoeff_coproductComplete]
    have h0 : ∑ μ ∈ finiteWordsOfLength n N, coeff μ (x ^ m) *
        (Nat.card {I : Finset (Fin (wordLength μ)) //
          subword μ I = α ∧ subword μ Iᶜ = β} : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      rw [coeff_pow_eq_zero_of_wordLength_lt hx (by rw [mem_finiteWordsOfLength.mp hμ]; omega),
        zero_mul]
    rw [h0, mul_zero]
  have hval : tensorCoeff α β (coproductComplete n (seriesExp x)) =
      ∑ m ∈ Finset.range (N + 1),
        ((m.factorial : ℝ)⁻¹) * tensorCoeff α β ((coproductComplete n x) ^ m) := by
    have hs : HasSum
        (fun m ↦ tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • x ^ m)))
        (∑ m ∈ Finset.range (N + 1),
          tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • x ^ m))) :=
      hasSum_sum_of_ne_finset_zero hfin
    have heq : tensorCoeff α β (coproductComplete n (seriesExp x)) =
        ∑ m ∈ Finset.range (N + 1),
          tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • x ^ m)) :=
      hsum_ab.unique hs
    rw [heq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_pow, tensorCoeff_smul]
  rw [hval, hprim]
  exact tensorCoeff_tmulComplete_seriesExp hx α β

/-- The logarithm of a grouplike formal series with constant term $1$ is primitive:
$\Delta(\ln g) = \ln g \otimes 1 + 1 \otimes \ln g$. -/
theorem coproductComplete_seriesLog_of_grouplike {n : ℕ} {g : AfrComplete n}
    (hg1 : coeff 1 g = 1) (hgl : coproductComplete n g = tmulComplete g g) :
    coproductComplete n (seriesLog g) =
      tmulComplete (seriesLog g) 1 + tmulComplete 1 (seriesLog g) := by
  let z := seriesLog g
  have hz : z ∈ AfrCompletePos n := seriesLog_mem_AfrCompletePos g
  have hgz : seriesExp z = g := seriesExp_seriesLog hg1
  have hpow_zero : ∀ {s : AfrTensorComplete n},
      tensorCoeff 1 1 s = 0 → ∀ {α β : Word n} {m : ℕ},
        wordLength α + wordLength β < m → tensorCoeff α β (s ^ m) = 0 := by
    intro s hs α β m hlt
    induction m generalizing α β with
    | zero => omega
    | succ m ih =>
      rw [pow_succ, tensorCoeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      have hp_len : wordLength p.1 + wordLength p.2 = wordLength α := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hp]
      have hq_len : wordLength q.1 + wordLength q.2 = wordLength β := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hq]
      by_cases h0 : wordLength p.2 + wordLength q.2 = 0
      · have hp2 : p.2 = 1 := wordLength_eq_zero.mp (by omega)
        have hq2 : q.2 = 1 := wordLength_eq_zero.mp (by omega)
        rw [hp2, hq2, hs, mul_zero]
      · rw [ih (by omega), zero_mul]
  let A := coproductComplete n z
  let B := tmulComplete z 1 + tmulComplete 1 z
  have hA0 : tensorCoeff 1 1 A = 0 := by
    change tensorCoeff 1 1 (coproductComplete n z) = 0
    rw [tensorCoeff_coproductComplete]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ1 : μ = 1 := wordLength_eq_zero.mp (by simpa using mem_finiteWordsOfLength.mp hμ)
    rw [hμ1, mem_AfrCompletePos.mp hz, zero_mul]
  have hB0 : tensorCoeff 1 1 B = 0 := by
    simp [B, mem_AfrCompletePos.mp hz]
  have hexp_eq : ∀ α β : Word n,
      ∑ m ∈ Finset.range (wordLength α + wordLength β + 1),
        ((m.factorial : ℝ)⁻¹) * tensorCoeff α β (A ^ m) =
      ∑ m ∈ Finset.range (wordLength α + wordLength β + 1),
        ((m.factorial : ℝ)⁻¹) * tensorCoeff α β (B ^ m) := by
    intro α β
    have hsumA := ((hasSum_seriesExp hz).map (coproductComplete n).toAddMonoidHom
      (continuous_coproductComplete n)).map (tensorCoeff α β).toAddMonoidHom
      (continuous_tensorCoeff α β)
    have hfinA : ∀ m ∉ Finset.range (wordLength α + wordLength β + 1),
        tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • z ^ m)) = 0 := by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [map_smul, map_pow, tensorCoeff_smul, hpow_zero hA0 (by omega), mul_zero]
    have hA_val : tensorCoeff α β (coproductComplete n (seriesExp z)) =
        ∑ m ∈ Finset.range (wordLength α + wordLength β + 1),
          ((m.factorial : ℝ)⁻¹) * tensorCoeff α β (A ^ m) := by
      have heq : tensorCoeff α β (coproductComplete n (seriesExp z)) =
          ∑ m ∈ Finset.range (wordLength α + wordLength β + 1),
            tensorCoeff α β (coproductComplete n (((m.factorial : ℝ)⁻¹) • z ^ m)) :=
        hsumA.unique (hasSum_sum_of_ne_finset_zero hfinA)
      rw [heq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, map_pow, tensorCoeff_smul]
    have hB_val := (tensorCoeff_tmulComplete_seriesExp hz α β).symm
    rw [← hA_val, hgz, hgl, ← hgz, hB_val]
  have hdeg : ∀ d : ℕ, ∀ α β : Word n, wordLength α + wordLength β = d →
      tensorCoeff α β A = tensorCoeff α β B := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α β hd
      cases d with
      | zero =>
        have hα : α = 1 := wordLength_eq_zero.mp (by omega)
        have hβ : β = 1 := wordLength_eq_zero.mp (by omega)
        rw [hα, hβ, hA0, hB0]
      | succ d =>
        have hpow_eq : ∀ m : ℕ, 2 ≤ m → ∀ u v : Word n, wordLength u + wordLength v ≤ d + 1 →
            tensorCoeff u v (A ^ m) = tensorCoeff u v (B ^ m) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            intro u v huv
            rw [pow_succ, pow_succ, tensorCoeff_mul, tensorCoeff_mul]
            refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            have hp_len : wordLength p.1 + wordLength p.2 = wordLength u := by
              rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hp]
            have hq_len : wordLength q.1 + wordLength q.2 = wordLength v := by
              rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hq]
            by_cases h2 : wordLength p.2 + wordLength q.2 = 0
            · have hp2 : p.2 = 1 := wordLength_eq_zero.mp (by omega)
              have hq2 : q.2 = 1 := wordLength_eq_zero.mp (by omega)
              rw [hp2, hq2, hA0, hB0, mul_zero, mul_zero]
            · by_cases h1 : wordLength p.1 + wordLength q.1 = 0
              · have hmpos : 1 ≤ m := by omega
                rw [hpow_zero hA0 (by omega), hpow_zero hB0 (by omega), zero_mul, zero_mul]
              · have hright : tensorCoeff p.2 q.2 A = tensorCoeff p.2 q.2 B :=
                  ih (wordLength p.2 + wordLength q.2) (by omega) p.2 q.2 rfl
                have hleft : tensorCoeff p.1 q.1 (A ^ m) = tensorCoeff p.1 q.1 (B ^ m) := by
                  rcases eq_or_ne m 1 with rfl | hm1
                  · rw [pow_one, pow_one]
                    exact ih (wordLength p.1 + wordLength q.1) (by omega) p.1 q.1 rfl
                  · exact ihm (by omega) p.1 q.1 (by omega)
                rw [hleft, hright]
        have he := hexp_eq α β
        rw [hd, Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_range_succ', Finset.sum_range_succ'] at he
        have htail : ∑ x ∈ Finset.range d,
            (((x + 1 + 1).factorial : ℝ)⁻¹) * tensorCoeff α β (A ^ (x + 1 + 1)) =
            ∑ x ∈ Finset.range d,
            (((x + 1 + 1).factorial : ℝ)⁻¹) * tensorCoeff α β (B ^ (x + 1 + 1)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpow_eq (x + 1 + 1) (by omega) α β (by omega)]
        rw [htail] at he
        simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
          pow_zero, pow_one, one_mul] at he
        linarith
  ext α β
  exact hdeg (wordLength α + wordLength β) α β rfl

end Papers.arxiv_2411_11184
