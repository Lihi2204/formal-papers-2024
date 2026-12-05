module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.BinaryBigInt

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2411_02473.ComplexityNP

/-!
# `NP`-Completeness of `SCHMIDT-PARTITION` and Optimization Collapse Corollary

Completes the complexity formalization of Section 5 (`main.tex`,
lines 513–526) inside `Papers.«arxiv-2411.02473»`:
1. Soundness and completeness of the prime-product Karp reduction
   `x3cToSchmidtPartition : ExactThreeCoverInstance → SchmidtPartitionInstance`
   (`x3cToSchmidtPartition_mem_iff`, `polyTimeManyOneReducible_exactThreeCover_schmidtPartition`).
2. Unconditional `NP`-hardness and `NP`-completeness of `schmidtPartitionLanguage`
   (`schmidtPartitionLanguage_isNPHard`, `schmidtPartitionLanguage_isNPComplete`,
   `inP_schmidtPartitionLanguage_iff_eq`, `schmidtPartitionLanguage_witness_separation`).
3. Optimization corollary (`main.tex:524–526`): characterization of `maxBipartitionSchmidtRank`
   in terms of bipartite quantum Schmidt decompositions
   (`exists_bipartition_achieving_maxBipartitionSchmidtRank`,
   `rank_le_maxBipartitionSchmidtRank_of_hasPartitionedSchmidtDecomp`) and polynomial-time
   collapse from a polynomial-time solver for `maxBipartitionSchmidtRank`
   (`inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank`,
   `inP_eq_inNP_of_computableInPolyTime_maxBipartitionSchmidtRank`).

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–538
  (Theorem 9, `\label{thm:Spart}`, and Corollary 1).
- `main.tex:529–534` sketches a reduction to `SUBSET SUM` using real logarithms `log(d_i)` and
  inequality thresholds `≥ K`; we formalize a direct exact integer prime-product Karp reduction from
  `exactThreeCoverLanguage` under standard Lean axioms (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

/-! ### 1. Exact prime-product correctness of `x3cToSchmidtPartition` -/

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

private lemma tripleWeight_eq_prod_toFinset {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) :
    tripleWeight t = ∏ x ∈ t.toFinset n, primeOfIdx x.1 := by
  have hwf := ExactThreeCoverTriple.wellFormed_iff.mp ht
  have h12 : t.a₁ ≠ t.a₂ := by omega
  have h13 : t.a₁ ≠ t.a₃ := by omega
  have h23 : t.a₂ ≠ t.a₃ := by omega
  rw [t.toFinset_eq_of_wellFormed ht, Finset.prod_insert (by simp [Fin.ext_iff, h12, h13]),
    Finset.prod_insert (by simp [Fin.ext_iff, h23]), Finset.prod_singleton, tripleWeight_def,
    mul_assoc]

private lemma prime_numElts_not_dvd_tripleWeight {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) : ¬ primeOfIdx n ∣ tripleWeight t := by
  intro hdvd
  rw [tripleWeight_def] at hdvd
  have hp := prime_primeOfIdx n
  have hdvd3 : primeOfIdx n ∣ primeOfIdx t.a₁ ∨
      primeOfIdx n ∣ primeOfIdx t.a₂ ∨ primeOfIdx n ∣ primeOfIdx t.a₃ := by
    rcases hp.dvd_mul.mp hdvd with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hne : ∀ {k : ℕ}, k < n → ¬ primeOfIdx n ∣ primeOfIdx k := fun {k} hk hdiv ↦ by
    have heq : primeOfIdx n = primeOfIdx k :=
      ((prime_primeOfIdx k).dvd_iff_eq hp.ne_one).mp hdiv |>.symm
    have hnk := primeOfIdx_strictMono.injective heq
    omega
  rcases hdvd3 with h1 | h2 | h3
  · exact hne ht.a₁_lt h1
  · exact hne ht.a₂_lt h2
  · exact hne ht.a₃_lt h3

private lemma list_prod_eq_fin_prod (l : List ℕ) :
    l.prod = ∏ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private lemma x3cProdM_eq_prod_fin (I : ExactThreeCoverInstance) :
    x3cProdM I = ∏ i : Fin I.triples.length, tripleWeight I.triples[i] := by
  rw [x3cProdM_def, list_prod_eq_fin_prod]
  exact Fintype.prod_equiv
    (finCongr (show (I.triples.map tripleWeight).length = I.triples.length by simp))
    _ _ fun i ↦ by simp [List.getElem_map]

private lemma x3cToSchmidtPartition_prod_dims {I : ExactThreeCoverInstance}
    (hWF : I.IsWellFormed) (hdvd : x3cProdP I.numElts ∣ x3cProdM I) :
    (∏ k : Fin (x3cToSchmidtPartition I).dims.length,
        (x3cToSchmidtPartition I).dims[k]) =
      (primeOfIdx I.numElts * x3cProdM I) * (primeOfIdx I.numElts * x3cProdM I) := by
  rw [← list_prod_eq_fin_prod, x3cToSchmidtPartition_of_pos hWF hdvd]
  dsimp only
  rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← x3cProdM_def I]
  have hmul : (x3cProdM I / x3cProdP I.numElts) * x3cProdP I.numElts = x3cProdM I :=
    Nat.div_mul_cancel hdvd
  calc x3cProdM I * ((primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) *
          (primeOfIdx I.numElts * x3cProdP I.numElts))
      = (primeOfIdx I.numElts * x3cProdM I) *
          (primeOfIdx I.numElts * ((x3cProdM I / x3cProdP I.numElts) * x3cProdP I.numElts)) := by
        ring
    _ = (primeOfIdx I.numElts * x3cProdM I) * (primeOfIdx I.numElts * x3cProdM I) := by
        rw [hmul]

private lemma prod_filter_fin_add_two {m : ℕ} (P : Fin (m + 2) → Prop) [DecidablePred P]
    (f : Fin (m + 2) → ℕ) :
    (∏ k ∈ Finset.univ.filter P, f k) =
      (∏ i : Fin m, if P ⟨i.1, by omega⟩ then f ⟨i.1, by omega⟩ else 1) *
        (if P ⟨m, by omega⟩ then f ⟨m, by omega⟩ else 1) *
        (if P ⟨m + 1, by omega⟩ then f ⟨m + 1, by omega⟩ else 1) := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  rfl

private lemma x3cToSchmidtPartition_mem_of_mem {I : ExactThreeCoverInstance}
    (hI : I ∈ exactThreeCoverLanguage) :
    x3cToSchmidtPartition I ∈ schmidtPartitionLanguage := by
  obtain ⟨hWF, C, hC⟩ := (mem_exactThreeCoverLanguage_iff).mp hI
  obtain ⟨hsub, hdisj, huni⟩ :=
    (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mp hC
  have hex : ∀ S : ↥C, ∃ j : Fin I.triples.length,
      (I.triples[j]).toFinset I.numElts = S.1 := by
    intro ⟨S, hSC⟩
    obtain ⟨t, ht, hSt⟩ :=
      (ExactThreeCoverInstance.mem_collection_iff).mp (hsub hSC)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨j, hj⟩, hSt⟩
  choose idx hidx using hex
  have hidx_inj : Function.Injective idx := fun S₁ S₂ h ↦ by
    apply Subtype.ext
    rw [← hidx S₁, ← hidx S₂, h]
  let E_T : Finset (Fin I.triples.length) := Finset.univ.image idx
  have hprod_ET : (∏ i ∈ E_T, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
    calc (∏ i ∈ E_T, tripleWeight I.triples[i])
        = ∏ S ∈ (Finset.univ : Finset ↥C), tripleWeight I.triples[idx S] :=
          Finset.prod_image fun a _ b _ h ↦ hidx_inj h
      _ = ∏ S ∈ C.attach, ∏ x ∈ S.1, primeOfIdx x.1 := by
          refine Finset.prod_congr rfl fun S _ ↦ ?_
          have ht : (I.triples[idx S]).WellFormed I.numElts :=
            hWF.2 I.triples[(idx S).1] (List.getElem_mem (idx S).2)
          rw [tripleWeight_eq_prod_toFinset ht]
          exact congrArg (Finset.prod · fun x ↦ primeOfIdx x.1) (hidx S)
      _ = ∏ S ∈ C, ∏ x ∈ S, primeOfIdx x.1 := by
          simpa using Finset.prod_attach C (fun S ↦ ∏ x ∈ S, primeOfIdx x.1)
      _ = ∏ x ∈ C.biUnion id, primeOfIdx x.1 := (Finset.prod_biUnion hdisj).symm
      _ = ∏ x : Fin I.numElts, primeOfIdx x.1 := by rw [huni]
      _ = x3cProdP I.numElts := (x3cProdP_def I.numElts).symm
  have hmulM : (∏ i ∈ E_T, tripleWeight I.triples[i]) *
      (∏ i ∈ E_Tᶜ, tripleWeight I.triples[i]) = x3cProdM I := by
    rw [Finset.prod_mul_prod_compl E_T, x3cProdM_eq_prod_fin]
  have hdvd : x3cProdP I.numElts ∣ x3cProdM I :=
    ⟨∏ i ∈ E_Tᶜ, tripleWeight I.triples[i], by rw [← hmulM, hprod_ET]⟩
  have hcompl : (∏ i ∈ E_Tᶜ, tripleWeight I.triples[i]) =
      x3cProdM I / x3cProdP I.numElts := by
    rw [hprod_ET, mul_comm] at hmulM
    exact Nat.eq_div_of_mul_eq_left (x3cProdP_pos I.numElts).ne' hmulM
  let J := x3cToSchmidtPartition I
  have hJ : J = ⟨I.triples.map tripleWeight ++
      [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
        primeOfIdx I.numElts * x3cProdP I.numElts],
      primeOfIdx I.numElts * x3cProdM I⟩ := x3cToSchmidtPartition_of_pos hWF hdvd
  have hdiv_pos : 1 ≤ x3cProdM I / x3cProdP I.numElts :=
    Nat.div_pos (Nat.le_of_dvd (x3cProdM_pos I) hdvd) (x3cProdP_pos I.numElts)
  have hJwf : J.IsWellFormed := by
    rw [SchmidtPartitionInstance.isWellFormed_iff, hJ]
    refine ⟨fun d hd ↦ ?_, Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdM_pos I)⟩
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨t, _, rfl⟩ | rfl | rfl
    · exact tripleWeight_pos t
    · exact Nat.mul_pos (primeOfIdx_pos I.numElts) hdiv_pos
    · exact Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdP_pos I.numElts)
  let m := I.triples.length
  have hlen : J.dims.length = m + 2 := by rw [hJ]; simp [m]
  let P_E : Fin J.dims.length → Bool := fun k ↦
    if h : k.1 < m then decide (⟨k.1, h⟩ ∈ E_T) else decide (k.1 = m)
  let E : Finset (Fin J.dims.length) := Finset.univ.filter (fun k ↦ P_E k = true)
  let dimsAt : Fin (m + 2) → ℕ := fun k ↦ J.dims[Fin.cast hlen.symm k]
  have hdims_lt : ∀ i : Fin m, dimsAt ⟨i.1, by omega⟩ = tripleWeight I.triples[i] := fun i ↦ by
    dsimp [dimsAt]
    simp only [hJ]
    rw [List.getElem_append_left (by simp [m])]
    simp
  have hdims_m : dimsAt ⟨m, by omega⟩ =
      primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
    dsimp [dimsAt]; simp only [hJ]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  have hdims_m1 : dimsAt ⟨m + 1, by omega⟩ = primeOfIdx I.numElts * x3cProdP I.numElts := by
    dsimp [dimsAt]; simp only [hJ]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  let E' : Finset (Fin (m + 2)) := E.map (finCongr hlen).toEmbedding
  have hE'mem (k : Fin (m + 2)) :
      k ∈ E' ↔ (if h : k.1 < m then ⟨k.1, h⟩ ∈ E_T else k.1 = m) := by
    simp only [E', Finset.mem_map, Equiv.coe_toEmbedding, finCongr_apply, E, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_cast]
    constructor
    · rintro ⟨a, ha, hval⟩
      dsimp only [P_E] at ha
      by_cases hk : k.1 < m
      · split_ifs at ha with ha_lt
        · simp only [decide_eq_true_eq] at ha
          simpa [hk, Fin.ext_iff, hval] using ha
        · omega
      · split_ifs at ha with ha_lt
        · omega
        · simp only [decide_eq_true_eq] at ha
          simpa [hk] using hval.symm.trans ha
    · intro hk
      refine ⟨Fin.cast hlen.symm k, ?_, rfl⟩
      dsimp only [P_E]
      simp only [Fin.val_cast]
      split_ifs <;> simp_all
  have hprodE : (∏ k ∈ E, J.dims[k]) = J.target := by
    have hcong : (∏ k ∈ E, J.dims[k]) = ∏ k ∈ E', dimsAt k := by
      rw [Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
    have hsplit : (∏ k ∈ E', dimsAt k) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∈ E'), dimsAt k) := by
      congr 1; ext k; simp
    rw [hcong, hsplit, prod_filter_fin_add_two]
    have h1 : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ E'
        then dimsAt ⟨i.1, by omega⟩ else 1) = ∏ i ∈ E_T, tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [hE'mem]) fun i _ ↦ hdims_lt i
    have hm_in : (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' := (hE'mem _).mpr (by simp)
    have hm1_notin : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E' := by simp [hE'mem]
    have h2 : (if (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' then dimsAt ⟨m, by omega⟩ else 1) =
        primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
      simp only [hm_in, ↓reduceIte, hdims_m]
    have h3 : (if (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ E'
        then dimsAt ⟨m + 1, by omega⟩ else 1) = 1 := by
      simp only [hm1_notin, ↓reduceIte]
    rw [h1, h2, h3, mul_one, hprod_ET, hJ]
    dsimp only
    rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
  have hprodEc : (∏ k ∈ Eᶜ, J.dims[k]) = J.target := by
    have hEc : Eᶜ.map (finCongr hlen).toEmbedding = E'ᶜ := by
      ext k; simp [E', Finset.mem_compl]
    have hcong : (∏ k ∈ Eᶜ, J.dims[k]) = ∏ k ∈ E'ᶜ, dimsAt k := by
      rw [← hEc, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
    have hsplit : (∏ k ∈ E'ᶜ, dimsAt k) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∉ E'), dimsAt k) := by
      congr 1; ext k; simp
    rw [hcong, hsplit, prod_filter_fin_add_two]
    have h1 : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∉ E'
        then dimsAt ⟨i.1, by omega⟩ else 1) = ∏ i ∈ E_Tᶜ, tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp [hE'mem]) fun i _ ↦ hdims_lt i
    have hm_in : (⟨m, by omega⟩ : Fin (m + 2)) ∈ E' := (hE'mem _).mpr (by simp)
    have hm1_notin : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E' := by simp [hE'mem]
    have h2 : (if (⟨m, by omega⟩ : Fin (m + 2)) ∉ E' then dimsAt ⟨m, by omega⟩ else 1) = 1 := by
      simp only [hm_in, not_true_eq_false, ↓reduceIte]
    have h3 : (if (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ E'
        then dimsAt ⟨m + 1, by omega⟩ else 1) = primeOfIdx I.numElts * x3cProdP I.numElts := by
      simp only [hm1_notin, not_false_eq_true, ↓reduceIte, hdims_m1]
    rw [h1, h2, h3, mul_one, hcompl, hJ]
    dsimp only
    rw [mul_left_comm, Nat.div_mul_cancel hdvd]
  exact (mem_schmidtPartitionLanguage_iff J).mpr ⟨hJwf, E, hprodE.ge, hprodEc.ge⟩

private lemma exactCover_of_prod_tripleWeight_eq {I : ExactThreeCoverInstance}
    (hWF : I.IsWellFormed) (F : Finset (Fin I.triples.length))
    (hprod : (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts) :
    I.HasExactCover := by
  let n := I.numElts
  let S : Fin I.triples.length → Finset (Fin n) := fun i ↦ (I.triples[i]).toFinset n
  have hprodS : (∏ i ∈ F, ∏ x ∈ S i, primeOfIdx x.1) = ∏ x : Fin n, primeOfIdx x.1 := by
    calc (∏ i ∈ F, ∏ x ∈ S i, primeOfIdx x.1)
        = ∏ i ∈ F, tripleWeight I.triples[i] := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (tripleWeight_eq_prod_toFinset (hWF.2 _ (List.getElem_mem _))).symm
      _ = x3cProdP n := hprod
      _ = ∏ x : Fin n, primeOfIdx x.1 := x3cProdP_def n
  have hcov : ∀ x : Fin n, ∃ i ∈ F, x ∈ S i := by
    intro x
    have hdx : primeOfIdx x.1 ∣ ∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1 := by
      rw [hprodS]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    obtain ⟨i, hiF, hdi⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x.1) _ _).mp hdx
    obtain ⟨y, hyS, hxy⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x.1) _ _).mp hdi
    have hpk := prime_primeOfIdx y.1
    have hpx := prime_primeOfIdx x.1
    have heq : primeOfIdx x.1 = primeOfIdx y.1 := (hpk.dvd_iff_eq hpx.ne_one).mp hxy |>.symm
    have hval : x = y := Fin.ext (primeOfIdx_strictMono.injective heq)
    exact ⟨i, hiF, hval ▸ hyS⟩
  have hdisj : ∀ i₁ ∈ F, ∀ i₂ ∈ F, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro x₀ hx₁ hx₂
    have hrhs : (∏ x : Fin n, primeOfIdx x.1) =
        primeOfIdx x₀.1 * ∏ x ∈ Finset.univ.erase x₀, primeOfIdx x.1 :=
      (Finset.mul_prod_erase Finset.univ (fun x : Fin n ↦ primeOfIdx x.1)
        (Finset.mem_univ x₀)).symm
    have hlhs : primeOfIdx x₀.1 * primeOfIdx x₀.1 ∣
        ∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1 := by
      have h1 : (∏ i ∈ F, ∏ y ∈ S i, primeOfIdx y.1) =
          (∏ y ∈ S i₁, primeOfIdx y.1) *
            ∏ i ∈ F.erase i₁, ∏ y ∈ S i, primeOfIdx y.1 :=
        (Finset.mul_prod_erase F (fun i ↦ ∏ y ∈ S i, primeOfIdx y.1) hi₁).symm
      have h2 : (∏ i ∈ F.erase i₁, ∏ y ∈ S i, primeOfIdx y.1) =
          (∏ y ∈ S i₂, primeOfIdx y.1) *
            ∏ i ∈ (F.erase i₁).erase i₂, ∏ y ∈ S i, primeOfIdx y.1 :=
        (Finset.mul_prod_erase (F.erase i₁) (fun i ↦ ∏ y ∈ S i, primeOfIdx y.1)
          (Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩)).symm
      rw [h1, h2]
      have hd1 : primeOfIdx x₀.1 ∣ ∏ y ∈ S i₁, primeOfIdx y.1 :=
        Finset.dvd_prod_of_mem _ hx₁
      have hd2 : primeOfIdx x₀.1 ∣ ∏ y ∈ S i₂, primeOfIdx y.1 :=
        Finset.dvd_prod_of_mem _ hx₂
      calc primeOfIdx x₀.1 * primeOfIdx x₀.1
          ∣ (∏ y ∈ S i₁, primeOfIdx y.1) * (∏ y ∈ S i₂, primeOfIdx y.1) := mul_dvd_mul hd1 hd2
        _ ∣ (∏ y ∈ S i₁, primeOfIdx y.1) *
              ((∏ y ∈ S i₂, primeOfIdx y.1) *
                ∏ i ∈ (F.erase i₁).erase i₂, ∏ y ∈ S i, primeOfIdx y.1) := by
          rw [← mul_assoc]
          exact dvd_mul_right _ _
    rw [hprodS, hrhs] at hlhs
    have hdiv : primeOfIdx x₀.1 ∣ ∏ x ∈ Finset.univ.erase x₀, primeOfIdx x.1 :=
      (Nat.mul_dvd_mul_iff_left (primeOfIdx_pos x₀.1)).mp hlhs
    obtain ⟨y, hy, hxy⟩ :=
      (prime_dvd_finset_prod_iff (prime_primeOfIdx x₀.1) _ _).mp hdiv
    have heq : primeOfIdx x₀.1 = primeOfIdx y.1 :=
      ((prime_primeOfIdx y.1).dvd_iff_eq (prime_primeOfIdx x₀.1).ne_one).mp hxy |>.symm
    have hval : x₀ = y := Fin.ext (primeOfIdx_strictMono.injective heq)
    exact (Finset.mem_erase.mp hy).1 hval.symm
  let C : Finset (Finset (Fin n)) := F.image S
  refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mpr
    ⟨?_, ?_, ?_⟩⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (ExactThreeCoverInstance.mem_collection_iff).mpr
      ⟨I.triples[i], List.getElem_mem _, rfl⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg S h)
    exact hdisj i₁ hi₁ i₂ hi₂ hi_ne
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨i, hiF, hxi⟩ := hcov x
    exact ⟨S i, Finset.mem_image_of_mem S hiF, hxi⟩

private lemma mem_of_x3cToSchmidtPartition_mem {I : ExactThreeCoverInstance}
    (hJ : x3cToSchmidtPartition I ∈ schmidtPartitionLanguage) :
    I ∈ exactThreeCoverLanguage := by
  have hcond : I.IsWellFormed ∧ x3cProdP I.numElts ∣ x3cProdM I := by
    by_contra hneg
    rw [x3cToSchmidtPartition_of_neg hneg] at hJ
    exact noWitnessSchmidtPartition_not_mem hJ
  obtain ⟨hWF, hdvd⟩ := hcond
  let J := x3cToSchmidtPartition I
  have hJeq : J = ⟨I.triples.map tripleWeight ++
      [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
        primeOfIdx I.numElts * x3cProdP I.numElts],
      primeOfIdx I.numElts * x3cProdM I⟩ := x3cToSchmidtPartition_of_pos hWF hdvd
  obtain ⟨_, E, hEge, hEcge⟩ := (mem_schmidtPartitionLanguage_iff J).mp hJ
  let T := primeOfIdx I.numElts * x3cProdM I
  have hTpos : 0 < T := Nat.mul_pos (primeOfIdx_pos I.numElts) (x3cProdM_pos I)
  have hTge1 : T ≤ ∏ k ∈ E, J.dims[k] := by simpa [J, hJeq, T] using hEge
  have hTge2 : T ≤ ∏ k ∈ Eᶜ, J.dims[k] := by simpa [J, hJeq, T] using hEcge
  have hprodAll : (∏ k ∈ E, J.dims[k]) * (∏ k ∈ Eᶜ, J.dims[k]) = T * T := by
    rw [Finset.prod_mul_prod_compl E]
    exact x3cToSchmidtPartition_prod_dims hWF hdvd
  have hEeq : (∏ k ∈ E, J.dims[k]) = T := by nlinarith
  have hEceq : (∏ k ∈ Eᶜ, J.dims[k]) = T := by nlinarith
  let m := I.triples.length
  have hlen : J.dims.length = m + 2 := by rw [hJeq]; simp [m]
  let dimsAt : Fin (m + 2) → ℕ := fun k ↦ J.dims[Fin.cast hlen.symm k]
  have hdims_lt : ∀ i : Fin m, dimsAt ⟨i.1, by omega⟩ = tripleWeight I.triples[i] := fun i ↦ by
    dsimp [dimsAt]; simp only [hJeq]
    rw [List.getElem_append_left (by simp [m])]; simp
  have hdims_m : dimsAt ⟨m, by omega⟩ =
      primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) := by
    dsimp [dimsAt]; simp only [hJeq]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  have hdims_m1 : dimsAt ⟨m + 1, by omega⟩ = primeOfIdx I.numElts * x3cProdP I.numElts := by
    dsimp [dimsAt]; simp only [hJeq]; rw [List.getElem_append_right (by simp [m])]; simp [m]
  let E' : Finset (Fin (m + 2)) := E.map (finCongr hlen).toEmbedding
  have hprodE' : (∏ k ∈ E', dimsAt k) = T := by
    rw [← hEeq, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
  have hprodEc' : (∏ k ∈ E'ᶜ, dimsAt k) = T := by
    have hEc : Eᶜ.map (finCongr hlen).toEmbedding = E'ᶜ := by
      ext k; simp [E', Finset.mem_compl]
    rw [← hEceq, ← hEc, Finset.prod_map]; exact Finset.prod_congr rfl fun k _ ↦ rfl
  have hnot_dvd : ∀ S : Finset (Fin m),
      ¬ primeOfIdx I.numElts ∣ ∏ i ∈ S, tripleWeight I.triples[i] := by
    intro S hd
    obtain ⟨i, _, hi⟩ := (prime_dvd_finset_prod_iff (prime_primeOfIdx I.numElts) _ _).mp hd
    exact prime_numElts_not_dvd_tripleWeight (hWF.2 _ (List.getElem_mem _)) hi
  let k1 : Fin (m + 2) := ⟨m, by omega⟩
  let k2 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have splitProd (S : Finset (Fin (m + 2))) :
      (∏ k ∈ S, dimsAt k) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S),
          tripleWeight I.triples[i]) *
        (if k1 ∈ S then primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) else 1) *
        (if k2 ∈ S then primeOfIdx I.numElts * x3cProdP I.numElts else 1) := by
    have hflt : (∏ k ∈ S, dimsAt k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 2) ↦ k ∈ S), dimsAt k := by
      congr 1; ext k; simp
    rw [hflt, prod_filter_fin_add_two]
    have hpre : (∏ i : Fin m, if (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S
        then dimsAt ⟨i.1, by omega⟩ else 1) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin (m + 2)) ∈ S),
          tripleWeight I.triples[i] := by
      rw [← Finset.prod_filter]
      exact Finset.prod_congr rfl fun i _ ↦ hdims_lt i
    rw [hpre, hdims_m, hdims_m1]
  have hk12 : (k1 ∈ E' ∧ k2 ∉ E') ∨ (k1 ∉ E' ∧ k2 ∈ E') := by
    by_cases h1 : k1 ∈ E' <;> by_cases h2 : k2 ∈ E'
    · exfalso
      have hsp := splitProd E'ᶜ
      simp only [Finset.mem_compl, h1, h2, not_true_eq_false, ↓reduceIte, mul_one] at hsp
      rw [hprodEc'] at hsp
      exact hnot_dvd _ ⟨x3cProdM I, by simpa [T] using hsp.symm⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso
      have hsp := splitProd E'
      simp only [h1, h2, ↓reduceIte, mul_one] at hsp
      rw [hprodE'] at hsp
      exact hnot_dvd _ ⟨x3cProdM I, by simpa [T] using hsp.symm⟩
  have hF_eq : ∃ F : Finset (Fin m), (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
    have extractF : ∀ {F : Finset (Fin m)},
        (∏ i ∈ F, tripleWeight I.triples[i]) *
          (primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) = T →
        (∏ i ∈ F, tripleWeight I.triples[i]) = x3cProdP I.numElts := by
      intro F hF
      have hP_eq : x3cProdP I.numElts *
          (primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts)) = T := by
        dsimp only [T]
        rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
      have hpos : 0 < primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) :=
        Nat.mul_pos (primeOfIdx_pos _)
          (Nat.div_pos (Nat.le_of_dvd (x3cProdM_pos _) hdvd) (x3cProdP_pos _))
      exact Nat.mul_right_cancel hpos (hF.trans hP_eq.symm)
    rcases hk12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsp := splitProd E'
      simp only [h1, h2, ↓reduceIte, mul_one] at hsp
      exact ⟨_, extractF (hsp.symm.trans hprodE')⟩
    · have hsp := splitProd E'ᶜ
      simp only [Finset.mem_compl, h1, h2, not_false_eq_true, not_true_eq_false, ↓reduceIte,
        mul_one] at hsp
      exact ⟨_, extractF (hsp.symm.trans hprodEc')⟩
  obtain ⟨F, hF⟩ := hF_eq
  exact (mem_exactThreeCoverLanguage_iff).mpr
    ⟨hWF, exactCover_of_prod_tripleWeight_eq hWF F hF⟩

/-- Exact membership equivalence for the prime-product Karp reduction `x3cToSchmidtPartition`. -/
theorem x3cToSchmidtPartition_mem_iff (I : ExactThreeCoverInstance) :
    I ∈ exactThreeCoverLanguage ↔ x3cToSchmidtPartition I ∈ schmidtPartitionLanguage :=
  ⟨x3cToSchmidtPartition_mem_of_mem, mem_of_x3cToSchmidtPartition_mem⟩

/-! ### 2. Unconditional `NP`-hardness and `NP`-completeness (`thm:Spart`) -/

/-- `exactThreeCoverLanguage` is polynomial-time many-one reducible to
`schmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_schmidtPartition :
    PolyTimeManyOneReducible encodeExactThreeCover encodeSchmidtPartition
      exactThreeCoverLanguage schmidtPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToSchmidtPartition, computableInPolyTime_x3cToSchmidtPartition,
      x3cToSchmidtPartition_mem_iff⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to `schmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_schmidtPartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeSchmidtPartition
      threeSATLanguage schmidtPartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
    polyTimeManyOneReducible_exactThreeCover_schmidtPartition

/-- `schmidtPartitionLanguage` is unconditionally `NP`-hard under `encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_isNPHard :
    IsNPHard encodeSchmidtPartition schmidtPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_schmidtPartition

/-- **Theorem (`thm:Spart`, `main.tex:517–522`)**: `schmidtPartitionLanguage` is unconditionally
`NP`-complete under the binary encoding `encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_isNPComplete :
    IsNPComplete encodeSchmidtPartition schmidtPartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible schmidtPartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_schmidtPartition

/-- `P = NP` collapse equivalence at `schmidtPartitionLanguage`. -/
theorem inP_schmidtPartitionLanguage_iff_eq :
    InP encodeSchmidtPartition schmidtPartitionLanguage ↔
      {S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
        {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S} :=
  schmidtPartitionLanguage_isNPComplete.inP_iff_eq

/-- Concrete non-vacuity separation witness for `schmidtPartitionLanguage`. -/
theorem schmidtPartitionLanguage_witness_separation :
    yesWitnessSchmidtPartition ∈ schmidtPartitionLanguage ∧
      noWitnessSchmidtPartition ∉ schmidtPartitionLanguage :=
  ⟨yesWitnessSchmidtPartition_mem, noWitnessSchmidtPartition_not_mem⟩

/-- Concrete witness for the `main.tex:520–522` erratum: `dims = [2, 2, 2]`, `target = 2` belongs
to `schmidtPartitionLanguage`, even though no bipartition makes both side products equal. -/
theorem schmidtPartition_asymmetric_witness :
    (⟨[2, 2, 2], 2⟩ : SchmidtPartitionInstance) ∈ schmidtPartitionLanguage ∧
      ¬ ∃ E : Finset (Fin ([2, 2, 2] : List ℕ).length),
        (∏ i ∈ E, ([2, 2, 2] : List ℕ)[i]) = ∏ i ∈ Eᶜ, ([2, 2, 2] : List ℕ)[i] := by
  refine ⟨(mem_schmidtPartitionLanguage_iff _).mpr
    ⟨(SchmidtPartitionInstance.isWellFormed_iff _).mpr ⟨by decide, by decide⟩, {0}, by decide,
      by decide⟩, by decide⟩

/-! ### 3. Optimization Corollary (`main.tex:524–526`) -/

private lemma one_le_maxBipartitionSchmidtRank {ds : List ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d) :
    1 ≤ maxBipartitionSchmidtRank ds := by
  have h1 : (1 : ℕ) ≤ min (∏ i ∈ (∅ : Finset (Fin ds.length)), ds[i])
      (∏ i ∈ (∅ : Finset (Fin ds.length))ᶜ, ds[i]) := by
    rw [Finset.prod_empty]
    exact le_min le_rfl (Finset.one_le_prod fun i _ ↦ hpos ds[i] (List.getElem_mem _))
  rw [maxBipartitionSchmidtRank_def]
  exact h1.trans (Finset.le_sup'
    (fun E : Finset (Fin ds.length) ↦ min (∏ i ∈ E, ds[i]) (∏ i ∈ Eᶜ, ds[i]))
    (Finset.mem_univ ∅))

/-- **Optimization Corollary (Existence and Achievability, `main.tex:524–526`)**: for any
positive local Hilbert-space dimensions `ds`, there exists a bipartition `π` and a normalized
state `ψ` achieving `maxBipartitionSchmidtRank ds`. -/
theorem exists_bipartition_achieving_maxBipartitionSchmidtRank {ds : List ℕ}
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    ∃ π : Fin ds.length → Fin 2, ∃ ψ : (∀ j : Fin ds.length, Fin ds[j]) → ℂ,
      IsNormalizedVec ψ ∧ HasPartitionedSchmidtDecompOfRank π ψ (maxBipartitionSchmidtRank ds) := by
  refine (exists_bipartition_hasPartitionedSchmidtDecomp_iff ds
    (maxBipartitionSchmidtRank ds) (one_le_maxBipartitionSchmidtRank hpos)).mpr ?_
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
    (fun F : Finset (Fin ds.length) ↦ min (∏ i ∈ F, ds[i]) (∏ i ∈ Fᶜ, ds[i]))
  rw [← maxBipartitionSchmidtRank_def] at hE
  exact ⟨E, hE.symm ▸ min_le_left _ _, hE.symm ▸ min_le_right _ _⟩

/-- **Optimization Corollary (Optimality Upper Bound, `main.tex:524–526`)**: no partitioned
Schmidt decomposition across any bipartition of `ds` can exceed `maxBipartitionSchmidtRank ds`. -/
theorem rank_le_maxBipartitionSchmidtRank_of_hasPartitionedSchmidtDecomp {ds : List ℕ}
    {π : Fin ds.length → Fin 2} {ψ : (∀ j : Fin ds.length, Fin ds[j]) → ℂ} {r : ℕ}
    (hdecomp : HasPartitionedSchmidtDecompOfRank π ψ r) :
    r ≤ maxBipartitionSchmidtRank ds := by
  obtain ⟨_, u, _, horth, _⟩ := (hasPartitionedSchmidtDecompOfRank_iff π ψ r).mp hdecomp
  let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ π j = 0
  have hEc : Eᶜ = Finset.univ.filter fun j ↦ π j = 1 := by
    ext j
    simp only [E, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (by omega : (π j).1 = 0 ∨ (π j).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
  have hcard (p : Fin 2) :
      Fintype.card (PartitionPartIdx (fun j ↦ ds[j]) π p) =
        ∏ i ∈ Finset.univ.filter (fun j ↦ π j = p), ds[i] := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subtype (Finset.univ.filter fun j ↦ π j = p)
      (fun _ ↦ by simp) (fun j ↦ ds[j])).symm
  have hle (p : Fin 2) : r ≤ Fintype.card (PartitionPartIdx (fun j ↦ ds[j]) π p) := by
    have ho := (isOrthonormalVecFamily_iff_orthonormal (u p)).mp (horth p)
    simpa [Fintype.card_fin, finrank_euclideanSpace] using
      ho.linearIndependent.fintype_card_le_finrank
  have h0 : r ≤ ∏ i ∈ E, ds[i] := (hle 0).trans_eq (hcard 0)
  have h1 : r ≤ ∏ i ∈ Eᶜ, ds[i] := (hle 1).trans_eq ((hcard 1).trans (by rw [hEc]))
  rw [maxBipartitionSchmidtRank_def]
  exact (le_min h0 h1).trans (Finset.le_sup'
    (fun F : Finset (Fin ds.length) ↦ min (∏ i ∈ F, ds[i]) (∏ i ∈ Fᶜ, ds[i]))
    (Finset.mem_univ E))

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma bitsVal_encodeBinaryNat (n : ℕ) :
    bitsVal (encodeBinaryNat n).length (fun j ↦ (encodeBinaryNat n).getD j false) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [bitsVal_def]
    · rw [encodeBinaryNat_eq_cons n hn0, bitsVal_def, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      have hmul : (∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
          if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
          2 * bitsVal (encodeBinaryNat (n / 2)).length
            (fun j ↦ (encodeBinaryNat (n / 2)).getD j false) := by
        rw [bitsVal_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hmul, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma bitsVal_encodeBinaryNat_of_le (n B : ℕ)
    (hB : (encodeBinaryNat n).length ≤ B) :
    bitsVal B (fun j ↦ (encodeBinaryNat n).getD j false) = n := by
  rw [bitsVal_def, show B = (encodeBinaryNat n).length + (B - (encodeBinaryNat n).length) by omega,
    Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (B - (encodeBinaryNat n).length),
      if (encodeBinaryNat n).getD ((encodeBinaryNat n).length + x) false = true then
        2 ^ ((encodeBinaryNat n).length + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [List.getD_eq_getElem?_getD]
  rw [hz, add_zero, ← bitsVal_def]
  exact bitsVal_encodeBinaryNat n

private lemma count_lt_range_eq (N m : ℕ) (hm : m ≤ N) :
    ((List.range N).filter fun p ↦ decide (p < m)).length = m := by
  induction N with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases lt_or_eq_of_le hm with hlt | hEq
    · have hN : ¬ N < m := by omega
      simp [ih (Nat.lt_succ_iff.mp hlt), hN]
    · rw [hEq]
      have hself : (List.range N).filter (fun p ↦ decide (p < N + 1)) = List.range N :=
        List.filter_eq_self.mpr fun p hp ↦
          decide_eq_true (Nat.lt_trans (List.mem_range.mp hp) (Nat.lt_succ_self N))
      rw [hself]
      simp

private def tokLen (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦
    (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length

private def extractTarget (L : List Bool) : List Bool :=
  (List.range (tokLen L)).map fun j ↦ L.getD (2 * j + 1) false

private def extractDims (L : List Bool) : List Bool :=
  (List.range (L.length - 2 * (tokLen L + 1))).map fun j ↦ L.getD (2 * (tokLen L + 1) + j) false

private lemma tokLen_encodeSchmidtPartition (I : SchmidtPartitionInstance) :
    tokLen (encodeSchmidtPartition I) = (encodeBinaryNat I.target).length := by
  let L := encodeSchmidtPartition I
  let m₀ := (encodeBinaryNat I.target).length
  have hL : L = encodeBinaryNatList (I.target :: I.dims) := encodeSchmidtPartition_def I
  have hlen : L.length / 2 = m₀ + 1 + (encodeBinaryNatList I.dims).length / 2 := by
    rw [hL, (enc_len_props I.dims).2 I.target]
  have hall (p : ℕ) (hp : p < L.length / 2) :
      ((List.range (p + 1)).all fun q ↦ L.getD (2 * q) false) = decide (p < m₀) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      by_contra hge
      have hm_mem : m₀ ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
      have ht := h m₀ hm_mem
      rw [hL, (getD_enc_cons I.target I.dims 0).2.1] at ht
      cases ht
    · intro hpm q hq
      have hqm : q < m₀ := by have := List.mem_range.mp hq; omega
      rw [hL]
      exact ((getD_enc_cons I.target I.dims q).1 hqm).1
  dsimp only [tokLen]
  rw [List.filter_congr fun p hp ↦ hall p (List.mem_range.mp hp)]
  exact count_lt_range_eq (L.length / 2) m₀ (by omega)

private lemma extractTarget_encodeSchmidtPartition (I : SchmidtPartitionInstance) :
    extractTarget (encodeSchmidtPartition I) = encodeBinaryNat I.target := by
  rw [extractTarget, tokLen_encodeSchmidtPartition I]
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [encodeSchmidtPartition_def, ((getD_enc_cons I.target I.dims j).1 (by simpa using hj1)).2,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj1)]
  rfl

private lemma extractDims_encodeSchmidtPartition (I : SchmidtPartitionInstance) :
    extractDims (encodeSchmidtPartition I) = encodeBinaryNatList I.dims := by
  let pfx := (encodeBinaryNat I.target).flatMap (fun b ↦ [true, b]) ++ [false, false]
  have hpfx : pfx.length = 2 * ((encodeBinaryNat I.target).length + 1) := by
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ih => simp [ih]; omega
    simp only [pfx, List.length_append, List.length_cons, List.length_nil, hfm]; omega
  have hL : encodeSchmidtPartition I = pfx ++ encodeBinaryNatList I.dims := by
    rw [encodeSchmidtPartition_def, encodeBinaryNatList_cons, List.append_assoc]
  rw [extractDims, tokLen_encodeSchmidtPartition I, hL, List.length_append, hpfx,
    Nat.add_sub_cancel_left]
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpfx,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa using hj1)]
  rfl

section OptCollapseHelpers
private abbrev CIP' := @ComputableInPolyTime
private abbrev idB' : List Bool → List Bool := id
private lemma pconst' {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : CIP' ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pfst' {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP' (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd' {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP' (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma padd' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP' ea unaryUnit f) (hg : CIP' ea unaryUnit g) :
    CIP' ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP' ea unaryUnit f) (hg : CIP' ea unaryUnit g) :
    CIP' ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP' ea unaryUnit f) (hg : CIP' ea unaryUnit g) :
    CIP' ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP' ea unaryUnit f) (hg : CIP' ea unaryUnit g) :
    CIP' ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pgetD' {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : CIP' ea id f) (hg : CIP' ea unaryUnit g) :
    CIP' ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end OptCollapseHelpers

/-- **Optimization Corollary (Polynomial-Time Collapse, `main.tex:524–526`)**: if
`maxBipartitionSchmidtRank` is computable in polynomial time under binary encodings
`(encodeBinaryNatList, encodeBinaryNat)`, then `schmidtPartitionLanguage` belongs to
`InP encodeSchmidtPartition`. -/
theorem inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionSchmidtRank) :
    InP encodeSchmidtPartition schmidtPartitionLanguage := by
  have hL_enc : ComputableInPolyTime encodeSchmidtPartition idB' encodeSchmidtPartition :=
    (computableInPolyTime_id idB').reencode fun _ ↦ rfl
  have hB_enc : ComputableInPolyTime encodeSchmidtPartition unaryUnit
      (fun I ↦ (encodeSchmidtPartition I).length / 2) :=
    pdiv' (hL_enc.comp (computableInPolyTime_length idB')) (pconst' _ _ 2)
  have hWF : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ decide I.IsWellFormed) :=
    ((pgetD' hL_enc (pconst' _ _ 0)).and ((psub' hB_enc (pconst' _ _ 1)).forall_lt
      ((pgetD' (pfst'.comp hL_enc) (pmul' (pconst' _ _ 2) psnd')).or
        (pgetD' (pfst'.comp hL_enc)
          (pmul' (pconst' _ _ 2) (padd' psnd' (pconst' _ _ 1))))))).of_eq
      fun I ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, isWellFormed_iff_enc]
        simp [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  have hTokLen_id : ComputableInPolyTime idB' unaryUnit tokLen :=
    ((pdiv' (computableInPolyTime_length idB') (pconst' _ _ 2)).count_lt
      ((padd' psnd' (pconst' _ _ 1)).forall_lt
        (pgetD' (pfst'.comp pfst') (pmul' (pconst' _ _ 2) psnd')))).of_eq fun L ↦ rfl
  have hTarget_id : ComputableInPolyTime idB' idB' extractTarget :=
    (hTokLen_id.build_bool_list
      (pgetD' pfst' (padd' (pmul' (pconst' _ _ 2) psnd') (pconst' _ _ 1)))).of_eq fun L ↦ rfl
  have hDims_id : ComputableInPolyTime idB' idB' extractDims :=
    ((psub' (computableInPolyTime_length idB')
        (pmul' (pconst' _ _ 2) (padd' hTokLen_id (pconst' _ _ 1)))).build_bool_list
      (pgetD' pfst' (padd' (pmul' (pconst' _ _ 2) (padd' (pfst'.comp hTokLen_id)
        (pconst' _ _ 1))) psnd'))).of_eq fun L ↦ rfl
  have hTarget : ComputableInPolyTime encodeSchmidtPartition idB'
      (fun I ↦ encodeBinaryNat I.target) :=
    ComputableInPolyTime.reencode hTarget_id (fun I ↦ (extractTarget_encodeSchmidtPartition I).symm)
  have hDims : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList
      (fun I ↦ I.dims) :=
    ComputableInPolyTime.reencode hDims_id (fun I ↦ (extractDims_encodeSchmidtPartition I).symm)
  have hMaxNat : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNat
      (fun I ↦ maxBipartitionSchmidtRank I.dims) := hDims.comp hopt
  have hBits_id : ComputableInPolyTime encodeBinaryNat idB' encodeBinaryNat :=
    (computableInPolyTime_id idB').reencode fun _ ↦ rfl
  have hMaxBits : ComputableInPolyTime encodeSchmidtPartition idB'
      (fun I ↦ encodeBinaryNat (maxBipartitionSchmidtRank I.dims)) := hMaxNat.comp hBits_id
  have hWidth : ComputableInPolyTime encodeSchmidtPartition unaryUnit
      (fun I ↦ (encodeBinaryNat I.target).length +
        (encodeBinaryNat (maxBipartitionSchmidtRank I.dims)).length) :=
    padd' (hTarget.comp (computableInPolyTime_length idB'))
      (hMaxBits.comp (computableInPolyTime_length idB'))
  have hLe : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ bbLe ((encodeBinaryNat I.target).length +
          (encodeBinaryNat (maxBipartitionSchmidtRank I.dims)).length)
        (encodeBinaryNat I.target) (encodeBinaryNat (maxBipartitionSchmidtRank I.dims))) :=
    (hWidth.prodMk (hTarget.prodMk hMaxBits)).comp computableInPolyTime_bbLe
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hWF.and hLe⟩
  rw [mem_schmidtPartitionLanguage_iff_le_maxBipartitionSchmidtRank, Bool.and_eq_true,
    decide_eq_true_eq, bbLe_iff,
    bitsVal_encodeBinaryNat_of_le I.target _ (Nat.le_add_right _ _),
    bitsVal_encodeBinaryNat_of_le (maxBipartitionSchmidtRank I.dims) _ (Nat.le_add_left _ _)]

/-- **Optimization Corollary (`P = NP` Collapse, `main.tex:524–526`)**: if
`maxBipartitionSchmidtRank` is computable in polynomial time under binary encodings, then
`InP encodeSchmidtPartition` equals `InNP encodeSchmidtPartition`. -/
theorem inP_eq_inNP_of_computableInPolyTime_maxBipartitionSchmidtRank
    (hopt : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat maxBipartitionSchmidtRank) :
    {S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
      {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S} :=
  inP_schmidtPartitionLanguage_iff_eq.mp
    (inP_schmidtPartitionLanguage_of_computableInPolyTime_maxBipartitionSchmidtRank hopt)

end Papers.arxiv_2411_02473

