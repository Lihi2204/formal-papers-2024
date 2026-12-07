module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v2), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Optimization.Scheduling.StepEncoding
public import Papers.arxiv_2411_05703.ReducedRankAndTensor
public import Papers.arxiv_2411_05703.UnitaryAndPurification

import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Binary `SCHMIDT-PARTITION`: Quantum-Logarithmic Equivalence and `NP` Membership

Formalizes the `SCHMIDT-PARTITION` decision problem (`main.tex`, lines 287–290) under canonical
prefix-free binary encoding (`Computability.encodeBinaryNatList`) for Mithilesh Kumar,
*"On properties of Schmidt Decomposition"*, `arXiv:2411.05703v2`, establishes the exact three-way
equivalence between genuine quantum bipartitions on `PartFiber`, combinatorial subset products,
and the `Real.log` additive criterion (`main.tex`, line 295), and proves unconditional membership
in `Computability.InNP` together with concrete yes- and no-instance witnesses.

## Main declarations

- `Papers.«arxiv-2411.05703».SchmidtPartitionInstance`, `encodeSchmidtPartition`,
  `encodeSchmidtPartition_injective`: binary-encoded instance carrier `(dims, threshold)`.
- `Papers.«arxiv-2411.05703».HasBipartiteSchmidtState`, `schmidtPartitionLanguage`: quantum
  bipartition Schmidt-number semantics (`main.tex`, lines 287–290).
- `Papers.«arxiv-2411.05703».hasBipartiteSchmidtState_iff_prod`,
  `hasBipartiteSchmidtState_iff_log`: equivalence with combinatorial product bounds and the
  additive `Real.log` criterion (`main.tex`, line 295).
- `Papers.«arxiv-2411.05703».schmidtPartitionLanguage_inNP`: unconditional membership in
  `Computability.InNP`.
- `Papers.«arxiv-2411.05703».yesWitnessSchmidtPartition`, `noWitnessSchmidtPartition`,
  `schmidtPartition_witness_separation`: concrete positive and negative witnesses.

## Source correspondence

- `main.tex`, Section II: definition of `SCHMIDT-PARTITION`
  (lines 287–290) and the dimension-product / logarithm equivalence in Theorem 4
  (`\label{thm:Spart}`, lines 291–296).

## Formalization notes

See `Papers/arxiv-2411.05703/README.md` regarding the presentation of `threshold` (`K`) on line 288
and the binary-encoding proof direction on lines 294–296.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Computability Scheduling
open QuantumInformation (IsNormalizedState isNormalizedState_iff)
open scoped ComplexInnerProductSpace

/-! ### 1. Instance Carrier, Binary Encoding, and Quantum Semantics -/

section QuantumAndLog

/-- An instance `(dims, threshold)` of `SCHMIDT-PARTITION`, representing $n$ subsystems of
dimensions $d_1, \dots, d_n$ and target Schmidt number $K$ (`main.tex`, lines 287–290). -/
@[ext]
structure SchmidtPartitionInstance where
  /-- List of local subsystem Hilbert-space dimensions `d_1, ..., d_n`. -/
  dims : List ℕ
  /-- Target bipartite Schmidt number `K`. -/
  threshold : ℕ
  deriving DecidableEq

/-- Canonical prefix-free binary encoding of a `SchmidtPartitionInstance` via
`Computability.encodeBinaryNatList`. -/
def encodeSchmidtPartition (I : SchmidtPartitionInstance) : List Bool :=
  encodeBinaryNatList (I.threshold :: I.dims)

theorem encodeSchmidtPartition_def (I : SchmidtPartitionInstance) :
    encodeSchmidtPartition I = encodeBinaryNatList (I.threshold :: I.dims) := by rfl

theorem encodeSchmidtPartition_injective : Function.Injective encodeSchmidtPartition := by
  intro I₁ I₂ h
  have heq := encodeBinaryNatList_injective h
  have hth : I₁.threshold = I₂.threshold := congrArg (fun l ↦ l.headD 0) heq
  have hdims : I₁.dims = I₂.dims := congrArg List.tail heq
  exact SchmidtPartitionInstance.ext hdims hth

theorem dims_length_le_length_encodeSchmidtPartition (I : SchmidtPartitionInstance) :
    I.dims.length ≤ (encodeSchmidtPartition I).length := by
  have h := length_le_length_encodeBinaryNatList (I.threshold :: I.dims)
  rw [encodeSchmidtPartition_def]
  rw [List.length_cons] at h
  omega

/-- Quantum bipartition semantics for `SCHMIDT-PARTITION`: `2 ≤ dims.length`, every subsystem has
dimension `1 ≤ d`, and there exists a surjective bipartition `p : Fin dims.length → Fin 2` and a
normalized bipartite state $\lvert\psi\rangle$ of Schmidt number `K`. -/
def HasBipartiteSchmidtState (dims : List ℕ) (K : ℕ) : Prop :=
  2 ≤ dims.length ∧ (∀ d ∈ dims, 1 ≤ d) ∧
    ∃ (p : Fin dims.length → Fin 2), Function.Surjective p ∧
      ∃ ψ : EuclideanSpace ℂ (∀ j : Fin 2, PartFiber p (fun i ↦ Fin dims[i]) j),
        IsNormalizedState ψ ∧ HasSchmidtRank ψ K ∧ schmidtNumber ψ = K

theorem hasBipartiteSchmidtState_def (dims : List ℕ) (K : ℕ) :
    HasBipartiteSchmidtState dims K =
      (2 ≤ dims.length ∧ (∀ d ∈ dims, 1 ≤ d) ∧
        ∃ (p : Fin dims.length → Fin 2), Function.Surjective p ∧
          ∃ ψ : EuclideanSpace ℂ (∀ j : Fin 2, PartFiber p (fun i ↦ Fin dims[i]) j),
            IsNormalizedState ψ ∧ HasSchmidtRank ψ K ∧ schmidtNumber ψ = K) := by rfl

/-- The `SCHMIDT-PARTITION` decision language under binary encoding `encodeSchmidtPartition`. -/
def schmidtPartitionLanguage : Set SchmidtPartitionInstance :=
  {I | HasBipartiteSchmidtState I.dims I.threshold}

theorem schmidtPartitionLanguage_def :
    schmidtPartitionLanguage = {I : SchmidtPartitionInstance |
      HasBipartiteSchmidtState I.dims I.threshold} := by rfl

@[simp]
theorem mem_schmidtPartitionLanguage_iff (I : SchmidtPartitionInstance) :
    I ∈ schmidtPartitionLanguage ↔ HasBipartiteSchmidtState I.dims I.threshold := by rfl

private theorem card_partFiber_eq_prod {n : ℕ} (p : Fin n → Fin 2) (dims : Fin n → ℕ)
    (j : Fin 2) :
    Fintype.card (PartFiber p (fun i ↦ Fin (dims i)) j) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ p i = j), dims i := by
  classical
  have hpi : Fintype.card (PartFiber p (fun i ↦ Fin (dims i)) j) =
      Fintype.card (∀ i : {i : Fin n // p i = j}, Fin (dims i.1)) := rfl
  rw [hpi, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_coe_sort (Finset.univ.filter fun i ↦ p i = j)]
  let eqv : {i : Fin n // p i = j} ≃ ↥(Finset.univ.filter fun i ↦ p i = j) :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl

private theorem filter_eq_one_eq_compl_zero {n : ℕ} (p : Fin n → Fin 2) :
    Finset.univ.filter (fun i ↦ p i = 1) = (Finset.univ.filter (fun i ↦ p i = 0))ᶜ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  by_cases h : p i = 0
  · simp [h]
  · have h1 : p i = 1 := by omega
    simp [h1]

private theorem hasSchmidtRank_norm_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {ψ : EuclideanSpace ℂ (∀ i, α i)} {K : ℕ}
    (hnorm : IsNormalizedState ψ) (hr : HasSchmidtRank ψ K) : 1 ≤ K := by
  by_contra hK
  have hK0 : K = 0 := by omega
  subst hK0
  obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
  have hsum := (isSchmidtDecomposition_iff.mp hd).2.2
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact hnorm.ne_zero hsum

private theorem euclid_sum_apply {β κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℂ β) (x : β) : (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem norm_sq_of_schmidt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} (h : IsSchmidtDecomposition ψ lam e) :
    ‖ψ‖ ^ 2 = ∑ l : Fin r, lam l ^ 2 := by
  obtain ⟨_, horth, rfl⟩ := isSchmidtDecomposition_iff.mp h
  have hb : Orthonormal ℂ (fun l : Fin r ↦ piKet (fun i ↦ e i l)) :=
    orthonormal_piKet_of_nonempty horth
  rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hb,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Complex.conj_ofReal, sq]
  push_cast; rfl

/-- Exact equivalence between quantum bipartition states (`HasBipartiteSchmidtState dims K`) and
existence of a proper subset `S` of subsystem indices whose part dimensions both reach `K`
(`main.tex`, line 295). -/
theorem hasBipartiteSchmidtState_iff_prod (dims : List ℕ) (K : ℕ) :
    HasBipartiteSchmidtState dims K ↔
      2 ≤ dims.length ∧ (∀ d ∈ dims, 1 ≤ d) ∧ 1 ≤ K ∧
        ∃ S : Finset (Fin dims.length), S.Nonempty ∧ Sᶜ.Nonempty ∧
          K ≤ (∏ i ∈ S, dims[i]) ∧ K ≤ (∏ i ∈ Sᶜ, dims[i]) := by
  classical
  constructor
  · rintro ⟨hlen, hpos, p, hp, ψ, hnorm, hr, _⟩
    have hK := hasSchmidtRank_norm_pos hnorm hr
    obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
    have he := (isSchmidtDecomposition_iff.mp hd).2.1
    let S : Finset (Fin dims.length) := Finset.univ.filter fun i ↦ p i = 0
    obtain ⟨i₀, hi₀⟩ := hp 0
    obtain ⟨i₁, hi₁⟩ := hp 1
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hSc : Sᶜ.Nonempty := ⟨i₁, by simp [S, hi₁]⟩
    have hcard0 : K ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 0) := by
      simpa [finrank_euclideanSpace] using (he 0).linearIndependent.fintype_card_le_finrank
    have hcard1 : K ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 1) := by
      simpa [finrank_euclideanSpace] using (he 1).linearIndependent.fintype_card_le_finrank
    rw [card_partFiber_eq_prod] at hcard0 hcard1
    rw [filter_eq_one_eq_compl_zero p] at hcard1
    exact ⟨hlen, hpos, hK, S, hS, hSc, hcard0, hcard1⟩
  · rintro ⟨hlen, hpos, hK, S, hS, hSc, hprodS, hprodSc⟩
    refine ⟨hlen, hpos, fun i ↦ if i ∈ S then 0 else 1, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · obtain ⟨i, hi⟩ := hS
        exact ⟨i, by simp [hi]⟩
      · obtain ⟨i, hi⟩ := hSc
        have hni : i ∉ S := Finset.mem_compl.mp hi
        exact ⟨i, by simp [hni]⟩
    · let p : Fin dims.length → Fin 2 := fun i ↦ if i ∈ S then 0 else 1
      have hS_eq : Finset.univ.filter (fun i ↦ p i = 0) = S := by
        ext i; simp [p]
      have hSc_eq : Finset.univ.filter (fun i ↦ p i = 1) = Sᶜ := by
        ext i; simp [p]
      have hcard0 : K ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 0) := by
        rw [card_partFiber_eq_prod, hS_eq]; exact hprodS
      have hcard1 : K ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 1) := by
        rw [card_partFiber_eq_prod, hSc_eq]; exact hprodSc
      have hcard : ∀ j : Fin 2, K ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) j) :=
        fun j ↦ by fin_cases j <;> assumption
      let emb : ∀ j : Fin 2, Fin K ↪ PartFiber p (fun i ↦ Fin dims[i]) j := fun j ↦
        ⟨fun l ↦ (Fintype.equivFin _).symm (Fin.castLE (hcard j) l),
          (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective (hcard j))⟩
      let e : ∀ j : Fin 2, Fin K → EuclideanSpace ℂ (PartFiber p (fun i ↦ Fin dims[i]) j) :=
        fun j l ↦ stdKet (emb j l)
      have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
      let c : ℝ := 1 / Real.sqrt (K : ℝ)
      have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr hK_pos)
      let lam : Fin K → ℝ := fun _ ↦ c
      let ψ : EuclideanSpace ℂ (∀ j : Fin 2, PartFiber p (fun i ↦ Fin dims[i]) j) :=
        ∑ l : Fin K, (lam l : ℂ) • piKet (fun j ↦ e j l)
      have horth : ∀ j : Fin 2, Orthonormal ℂ (e j) := fun j ↦
        orthonormal_stdKet.comp (emb j) (emb j).injective
      have hd : IsSchmidtDecomposition ψ lam e :=
        isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ hc_pos, horth, rfl⟩
      have hr : HasSchmidtRank ψ K := hasSchmidtRank_iff.mpr ⟨lam, e, hd⟩
      have hsq := norm_sq_of_schmidt hd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lam, c,
        div_pow, one_pow, Real.sq_sqrt hK_pos.le, mul_one_div_cancel hK_pos.ne'] at hsq
      have hnorm : IsNormalizedState ψ :=
        (isNormalizedState_iff ψ).mpr (by nlinarith [norm_nonneg ψ])
      exact ⟨ψ, hnorm, hr, schmidtNumber_eq_of_hasSchmidtRank hr⟩

/-- Logarithmic reformulation of `SCHMIDT-PARTITION` (`main.tex`, line 295): for positive
subsystem dimensions and $K \ge 1$, `HasBipartiteSchmidtState dims K` holds if and only if there
exists a proper bipartition `(S, Sᶜ)` with both log-sums at least $\log K$. -/
theorem hasBipartiteSchmidtState_iff_log {dims : List ℕ} {K : ℕ}
    (hlen : 2 ≤ dims.length) (hpos : ∀ d ∈ dims, 1 ≤ d) (hK : 1 ≤ K) :
    HasBipartiteSchmidtState dims K ↔
      ∃ S : Finset (Fin dims.length), S.Nonempty ∧ Sᶜ.Nonempty ∧
        Real.log (K : ℝ) ≤ ∑ i ∈ S, Real.log (dims[i] : ℝ) ∧
        Real.log (K : ℝ) ≤ ∑ i ∈ Sᶜ, Real.log (dims[i] : ℝ) := by
  rw [hasBipartiteSchmidtState_iff_prod]
  have hdi_pos : ∀ i : Fin dims.length, (0 : ℝ) < (dims[i] : ℝ) := fun i ↦ by
    exact_mod_cast hpos _ (List.getElem_mem i.2)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  constructor
  · rintro ⟨_, _, _, S, hS, hSc, h1, h2⟩
    refine ⟨S, hS, hSc, ?_, ?_⟩
    · rw [← Real.log_prod (fun i _ ↦ (hdi_pos i).ne'),
        Real.log_le_log_iff hK_pos (Finset.prod_pos fun i _ ↦ hdi_pos i)]
      exact_mod_cast h1
    · rw [← Real.log_prod (fun i _ ↦ (hdi_pos i).ne'),
        Real.log_le_log_iff hK_pos (Finset.prod_pos fun i _ ↦ hdi_pos i)]
      exact_mod_cast h2
  · rintro ⟨S, hS, hSc, h1, h2⟩
    refine ⟨hlen, hpos, hK, S, hS, hSc, ?_, ?_⟩
    · rw [← Real.log_prod (fun i _ ↦ (hdi_pos i).ne'),
        Real.log_le_log_iff hK_pos (Finset.prod_pos fun i _ ↦ hdi_pos i)] at h1
      exact_mod_cast h1
    · rw [← Real.log_prod (fun i _ ↦ (hdi_pos i).ne'),
        Real.log_le_log_iff hK_pos (Finset.prod_pos fun i _ ↦ hdi_pos i)] at h2
      exact_mod_cast h2

end QuantumAndLog

/-! ### 2. Binary Token Extraction and Membership in `Computability.InNP` -/

section BinaryAndNP

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
end PolyComb

/-- Compatibility between `encodeBinaryNat` (`Nat.bits`) and `Nat.digits 2`. -/
theorem encodeBinaryNat_eq_digits (n : ℕ) :
    encodeBinaryNat n = (Nat.digits 2 n).map (fun d ↦ decide (d = 1)) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [encodeBinaryNat_zero]
    · have heq : encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
            Nat.bit0_bits k (by omega)]
          rfl
        · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
            Nat.bit1_bits k]
          rfl
      rw [heq, Nat.digits_eq_cons_digits_div (by decide) hn0, List.map_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]

/-- Evaluating `binVal` on `encodeBinaryNat n` recovers `n`. -/
theorem binVal_encodeBinaryNat (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [encodeBinaryNat_zero]
    · rw [encodeBinaryNat_eq_digits, Nat.digits_eq_cons_digits_div (by decide) hn0, List.map_cons,
        binVal_cons, ← encodeBinaryNat_eq_digits,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Trimming `bs : List Bool` yields `encodeBinaryNat (binVal bs)`. -/
theorem binTrim_eq_encodeBinaryNat (bs : List Bool) :
    binTrim bs = encodeBinaryNat (binVal bs) := by
  rw [binTrim_eq_digits, encodeBinaryNat_eq_digits]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma enc_len_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => rw [encodeBinaryNatList_nil]; rfl
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 :=
    (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 :=
    (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private def delimCount (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def binNthRaw (L : List Bool) (k : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (delimCount L p = k) then
      [L.getD (2 * p + 1) false]
    else []

private lemma binNthRaw_length_le (L : List Bool) (k : ℕ) :
    (binNthRaw L k).length ≤ L.length / 2 := by
  have hsub : ∀ m : ℕ, ((List.range m).flatMap fun p ↦
      if L.getD (2 * p) false && decide (delimCount L p = k) then
        [L.getD (2 * p + 1) false] else []).length ≤ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]
      split_ifs
      · simp only [List.length_singleton]; omega
      · simp only [List.length_nil, Nat.add_zero]; exact ih.trans (Nat.le_succ m)
  exact hsub (L.length / 2)

private lemma delimCount_cons_lt (d : ℕ) (ds : List ℕ) {p : ℕ}
    (hp : p ≤ (encodeBinaryNat d).length) :
    delimCount (encodeBinaryNatList (d :: ds)) p = 0 := by
  rw [delimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqm := List.mem_range.mp hq
  rw [((getD_enc_cons d ds q).1 (by omega)).1]
  decide

private lemma delimCount_cons_ge (d : ℕ) (ds : List ℕ) (q : ℕ) :
    delimCount (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + delimCount (encodeBinaryNatList ds) q := by
  let m := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  let L' := encodeBinaryNatList ds
  let f : ℕ → Bool := fun r ↦ !(L.getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := delimCount_cons_lt d ds le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, L, m, (getD_enc_cons d ds 0).2.1,
      Bool.not_false]
    rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length = delimCount L' q := by
    rw [List.filter_map, List.length_map, delimCount]
    congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f, L, L', m]
      rw [(getD_enc_cons d ds r).2.2.2.1]
  change ((List.range (m + 1 + q)).filter f).length = 1 + delimCount L' q
  rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h1, h2, h3]

private lemma binNthRaw_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    binNthRaw (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
  induction ds generalizing k with
  | nil => simp [binNthRaw, encodeBinaryNat_zero, encodeBinaryNatList_nil]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let B := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    let g : ℕ → List Bool := fun p ↦
      if L.getD (2 * p) false && decide (delimCount L p = k) then
        [L.getD (2 * p + 1) false]
      else []
    have hpre : (List.range m).flatMap g = if k = 0 then encodeBinaryNat d else [] := by
      by_cases hk : k = 0
      · subst hk
        have hrb : encodeBinaryNat d =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have hflat : ∀ l : List Bool, l.flatMap (fun b ↦ [b]) = l := fun l ↦ by
          induction l with
          | nil => rfl
          | cons _ _ h => simp [h]
        rw [ite_eq_left rfl]
        conv_rhs => rw [hrb, ← hflat ((List.range m).map _), List.flatMap_map]
        refine List.flatMap_congr fun p hp ↦ ?_
        have hpm := List.mem_range.mp hp
        dsimp only [g, L]
        rw [((getD_enc_cons d ds p).1 hpm).1, ((getD_enc_cons d ds p).1 hpm).2,
          delimCount_cons_lt d ds hpm.le]
        rfl
      · rw [ite_eq_right hk, List.flatMap_eq_nil_iff]
        intro p hp
        have hpm := List.mem_range.mp hp
        dsimp only [g, L]
        rw [delimCount_cons_lt d ds hpm.le, decide_eq_false (Ne.symm hk), Bool.and_false]
        rfl
    have hmid : [m].flatMap g = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, g, L, m,
        (getD_enc_cons d ds 0).2.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hpost : ((List.range B).map (m + 1 + ·)).flatMap g =
        if k = 0 then [] else binNthRaw L' (k - 1) := by
      rw [List.flatMap_map]
      cases k with
      | zero =>
        rw [ite_eq_left rfl, List.flatMap_eq_nil_iff]
        intro q _
        dsimp only [Function.comp_def, g, L, m]
        rw [delimCount_cons_ge d ds q]
        simp
      | succ k' =>
        rw [ite_eq_right (Nat.succ_ne_zero k'), Nat.add_sub_cancel, binNthRaw]
        refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, g, L, L', m]
        rw [(getD_enc_cons d ds q).2.2.2.1, (getD_enc_cons d ds q).2.2.2.2,
          delimCount_cons_ge d ds q, Nat.add_comm 1]
        simp
    change (List.range ((encodeBinaryNatList (d :: ds)).length / 2)).flatMap g = _
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, hpre, hmid, hpost]
    cases k with
    | zero => simp
    | succ k' => simpa [List.getD_cons_succ] using ih k'

private lemma computableInPolyTime_binNthRaw :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p ↦ binNthRaw p.1 p.2) := by
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hB : ComputableInPolyTime enc1 unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv (plen pfst) (pconst 2)
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hDelim : ComputableInPolyTime enc2 unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ delimCount q.1.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp hL2) (pmul (pconst 2) psnd)).not |>.of_eq fun _ ↦ rfl
  have hk2 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2) := psnd
  have hcond := (pgetD hL2 (pmul (pconst 2) hp2)).and (peq hDelim hk2)
  have hbit := pgetD hL2 (padd (pmul (pconst 2) hp2) (pconst 1))
  have hf : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ if q.1.1.getD (2 * q.2) false && decide (delimCount q.1.1 q.2 = q.1.2) then
        [q.1.1.getD (2 * q.2 + 1) false] else []) :=
    ComputableInPolyTime.ite hcond (pcons hbit (pconst [])) (pconst [])
  exact (hB.build_flatMap_bool hf).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_len_binNatList :
    ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds ↦ ds.length) := by
  let idB : List Bool → List Bool := id
  have hL : ComputableInPolyTime encodeBinaryNatList idB encodeBinaryNatList :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hB : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ (encodeBinaryNatList ds).length / 2) := pdiv (plen hL) (pconst 2)
  have hcnt := hB.count_lt (pgetD (pfst.comp hL) (pmul (pconst 2) psnd)).not
  refine hcnt.of_eq fun ds ↦ ?_
  change ((List.range ((encodeBinaryNatList ds).length / 2)).filter fun p ↦
    !((encodeBinaryNatList ds).getD (2 * p) false)).length = ds.length
  induction ds with
  | nil => rw [encodeBinaryNatList_nil]; simp
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      dsimp only [f]
      rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1]
      decide
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
        Bool.not_false]
      rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]
      congr 1
      exact List.filter_congr fun q _ ↦ by
        dsimp only [Function.comp_def, f]
        rw [(getD_enc_cons d ds q).2.2.2.1]
    change ((List.range ((encodeBinaryNatList (d :: ds)).length / 2)).filter f).length = _
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]
    omega

private def prodSideStep (side : Bool)
    (q : ((SchmidtPartitionInstance × List Bool) × ℕ) × List Bool) : List Bool :=
  if (q.1.1.2.getD q.1.2 false) == side then
    binMul q.2 (binNthRaw (encodeSchmidtPartition q.1.1.1) (q.1.2 + 1))
  else q.2

private lemma prodSide_iter_inv (I : SchmidtPartitionInstance) (w : List Bool) (side : Bool) :
    ∀ j ≤ I.dims.length,
      binVal (iterUnary (prodSideStep side) (fun _ ↦ [true]) (I, w) j) =
        (∏ i ∈ (Finset.range j).filter (fun i ↦ w.getD i false = side), I.dims.getD i 0) ∧
      (iterUnary (prodSideStep side) (fun _ ↦ [true]) (I, w) j).length ≤
        1 + j * (encodeSchmidtPartition I).length := by
  intro j hj
  induction j with
  | zero => simp [iterUnary_zero]
  | succ j ih =>
    obtain ⟨hval, hlen⟩ := ih (by omega)
    rw [iterUnary_succ]
    dsimp only [prodSideStep]
    have hnth : binNthRaw (encodeSchmidtPartition I) (j + 1) = encodeBinaryNat (I.dims.getD j 0) :=
      by rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_succ]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hw : w.getD j false = side
    · have hnot : j ∉ (Finset.range j).filter (fun i ↦ w.getD i false = side) := by simp
      rw [hw, beq_self_eq_true]
      simp only [↓reduceIte, Finset.prod_insert hnot, binVal_binMul, hval, hnth,
        binVal_encodeBinaryNat, Nat.mul_comm]
      refine ⟨trivial, ?_⟩
      have hblen := binNthRaw_length_le (encodeSchmidtPartition I) (j + 1)
      have hml := length_binMul_le (iterUnary (prodSideStep side) (fun _ ↦ [true]) (I, w) j)
        (encodeBinaryNat (I.dims.getD j 0))
      rw [hnth] at hblen
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hb : ((w.getD j false) == side) = false := beq_false_of_ne hw
      rw [hb, ite_eq_right Bool.false_ne_true, ite_eq_right hw]
      refine ⟨hval, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma prod_range_filter_eq_finset {dims : List ℕ} (w : List Bool) (side : Bool) :
    (∏ i ∈ (Finset.range dims.length).filter (fun i ↦ w.getD i false = side), dims.getD i 0) =
      ∏ i ∈ (Finset.univ.filter (fun i : Fin dims.length ↦ w.getD i.1 false = side)), dims[i] := by
  refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
      (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    fun i hi ↦ ?_
  have hi_lt : i < dims.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]

/-- `schmidtPartitionLanguage` belongs unconditionally to
`Computability.InNP encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_inNP :
    InNP encodeSchmidtPartition schmidtPartitionLanguage := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList encodeSchmidtPartition idB
  let enc1 := encodeProdList enc unaryUnit
  have hEnc : ComputableInPolyTime encodeSchmidtPartition idB encodeSchmidtPartition :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hCons : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList
      (fun I ↦ I.threshold :: I.dims) :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime encodeSchmidtPartition unaryUnit (fun I ↦ I.dims.length) := by
    have hcons : ComputableInPolyTime encodeSchmidtPartition unaryUnit
        (fun I ↦ I.dims.length + 1) :=
      (hCons.comp computableInPolyTime_len_binNatList).of_eq fun I ↦ by simp
    exact (psub hcons (pconst 1)).of_eq fun I ↦ by simp
  have hL : ComputableInPolyTime enc idB (fun p ↦ encodeSchmidtPartition p.1) := pfst.comp hEnc
  have hL1 : ComputableInPolyTime enc1 idB (fun q ↦ encodeSchmidtPartition q.1.1) := pfst.comp hL
  have hW : ComputableInPolyTime enc idB Prod.snd := psnd
  have hW1 : ComputableInPolyTime enc1 idB (fun q : (SchmidtPartitionInstance × List Bool) × ℕ ↦
      q.1.2) := pfst.comp hW
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.dims.length) := pfst.comp hn0
  have hBinK : ComputableInPolyTime enc idB
      (fun p ↦ binNthRaw (encodeSchmidtPartition p.1) 0) :=
    (hL.prodMk (pconst 0)).comp computableInPolyTime_binNthRaw
  have hKPos : ComputableInPolyTime enc encodeBool
      (fun p ↦ binLe [true] (binNthRaw (encodeSchmidtPartition p.1) 0)) :=
    ((pconst [true]).prodMk hBinK).comp computableInPolyTime_binLe
  have hnGe2 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (2 ≤ p.1.dims.length)) :=
    ple (pconst 2) hn
  have hDimI : ComputableInPolyTime enc1 idB
      (fun q ↦ binNthRaw (encodeSchmidtPartition q.1.1) (q.2 + 1)) :=
    (hL1.prodMk (padd psnd (pconst 1))).comp computableInPolyTime_binNthRaw
  have hDimsPos : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.dims.length).all
        fun i ↦ binLe [true] (binNthRaw (encodeSchmidtPartition p.1) (i + 1))) :=
    hn.forall_lt (((pconst [true]).prodMk hDimI).comp computableInPolyTime_binLe)
  have hBit : ComputableInPolyTime enc1 encodeBool
      (fun q : (SchmidtPartitionInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    pgetD hW1 psnd
  have hNonT : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.dims.length).any fun i ↦ p.2.getD i false) :=
    hn.exists_lt hBit
  have hNonF : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.dims.length).any fun i ↦ !(p.2.getD i false)) :=
    hn.exists_lt hBit.not
  let mkProdSide (side : Bool) :
      ComputableInPolyTime enc idB
        (fun p ↦ iterUnary (prodSideStep side) (fun _ ↦ [true]) p p.1.dims.length) := by
    let enc2 := encodeProdList enc1 idB
    have hstep : ComputableInPolyTime enc2 idB (prodSideStep side) :=
      (ComputableInPolyTime.ite ((pfst.comp hBit).beq_bool (pconst side))
        ((psnd.prodMk (pfst.comp hDimI)).comp computableInPolyTime_binMul) psnd).of_eq
        fun _ ↦ rfl
    exact hn.iterate_unary (pconst [true]) hstep (Polynomial.C 1 + Polynomial.X ^ 2)
      fun ⟨I, w⟩ j hj ↦ by
        have hlen := (prodSide_iter_inv I w side j hj).2
        have h1 : j ≤ (encodeSchmidtPartition I).length :=
          hj.trans (dims_length_le_length_encodeSchmidtPartition I)
        have h2 : (encodeSchmidtPartition I).length ≤ (enc (I, w)).length := by simp [enc]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        nlinarith
  have hProdT := (hBinK.prodMk (mkProdSide true)).comp computableInPolyTime_binLe
  have hProdF := (hBinK.prodMk (mkProdSide false)).comp computableInPolyTime_binLe
  have hV := (((((hKPos.and hnGe2).and hDimsPos).and hNonT).and hNonF).and hProdT).and hProdF
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  rw [mem_schmidtPartitionLanguage_iff, hasBipartiteSchmidtState_iff_prod]
  simp only [Polynomial.eval_X, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', binLe_eq_decide]
  have hbinOne : binVal [true] = 1 := by simp [binVal_cons, binVal_nil]
  have hbinK : binVal (binNthRaw (encodeSchmidtPartition I) 0) = I.threshold := by
    rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_zero,
      binVal_encodeBinaryNat]
  have hbinD : ∀ (i : ℕ) (hi : i < I.dims.length),
      binVal (binNthRaw (encodeSchmidtPartition I) (i + 1)) = I.dims[i] := fun i hi ↦ by
    rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_succ,
      binVal_encodeBinaryNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  constructor
  · rintro ⟨hlen, hpos, hK, S, hS, hSc, hprodS, hprodSc⟩
    let w : List Bool := (List.finRange I.dims.length).map fun i ↦ decide (i ∈ S)
    have hw_len : w.length ≤ (encodeSchmidtPartition I).length := by
      simp only [w, List.length_map, List.length_finRange]
      exact dims_length_le_length_encodeSchmidtPartition I
    have hw_get : ∀ i : Fin I.dims.length, w.getD i.1 false = decide (i ∈ S) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w])]
      simp [w]
    have hSF : Finset.univ.filter (fun i : Fin I.dims.length ↦ w.getD i.1 false = false) = Sᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rw [hw_get i]; simp
    have hST : Finset.univ.filter (fun i : Fin I.dims.length ↦ w.getD i.1 false = true) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw_get i]; simp
    refine ⟨w, hw_len, ⟨⟨⟨⟨⟨⟨?_, hlen⟩, fun i hi ↦ ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [hbinOne, hbinK]; exact hK
    · rw [hbinOne, hbinD i hi]; exact hpos _ (List.getElem_mem hi)
    · obtain ⟨i, hi⟩ := hS
      exact ⟨i.1, i.2, by rw [hw_get i]; simp [hi]⟩
    · obtain ⟨i, hi⟩ := hSc
      have hni : i ∉ S := Finset.mem_compl.mp hi
      exact ⟨i.1, i.2, by rw [hw_get i]; simp [hni]⟩
    · rw [hbinK, (prodSide_iter_inv I w true I.dims.length le_rfl).1,
        prod_range_filter_eq_finset w true, hST]
      exact hprodS
    · rw [hbinK, (prodSide_iter_inv I w false I.dims.length le_rfl).1,
        prod_range_filter_eq_finset w false, hSF]
      exact hprodSc
  · rintro ⟨w, _, ⟨⟨⟨⟨⟨⟨hK, hlen⟩, hpos⟩, ⟨iT, hiT, hwT⟩⟩, ⟨iF, hiF, hwF⟩⟩, hprodT⟩, hprodF⟩⟩
    let S : Finset (Fin I.dims.length) :=
      Finset.univ.filter fun i ↦ w.getD i.1 false = true
    have hSc : Sᶜ = Finset.univ.filter fun i : Fin I.dims.length ↦ w.getD i.1 false = false := by
      ext i; simp [S]
    refine ⟨hlen, fun d hd ↦ ?_, ?_, S,
      ⟨⟨iT, hiT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT⟩⟩,
      ⟨⟨iF, hiF⟩, by rw [hSc]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwF⟩⟩, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have h := hpos i hi
      rwa [hbinOne, hbinD i hi] at h
    · rwa [hbinOne, hbinK] at hK
    · rw [hbinK, (prodSide_iter_inv I w true I.dims.length le_rfl).1,
        prod_range_filter_eq_finset w true] at hprodT
      exact hprodT
    · rw [hbinK, (prodSide_iter_inv I w false I.dims.length le_rfl).1,
        prod_range_filter_eq_finset w false, ← hSc] at hprodF
      exact hprodF

private lemma range_flatMap_even_pairs (L : List Bool) (hL : L.length % 2 = 0) :
    (List.range (L.length / 2)).flatMap
        (fun q ↦ [L.getD (2 * q) false, L.getD (2 * q + 1) false]) = L := by
  induction hn : L.length / 2 generalizing L with
  | zero =>
    cases L with
    | nil => rfl
    | cons _ tl => cases tl with | nil => simp at hL | cons _ _ => simp at hn
  | succ k ih =>
    cases L with
    | nil => simp at hn
    | cons b₀ tl =>
      cases tl with
      | nil => simp at hL
      | cons b₁ L' =>
        simp only [List.length_cons] at hL hn
        have hk : L'.length / 2 = k := by omega
        have hL' : L'.length % 2 = 0 := by omega
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [mul_zero, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
          List.nil_append, show ∀ q, 2 * (q + 1) = 2 * q + 2 by intro q; omega,
          show ∀ q, 2 * q + 2 + 1 = (2 * q + 1) + 2 by intro q; omega]
        congr 2
        exact ih L' hL' hk

/-- Deciding the standing input validity predicate `2 ≤ I.dims.length ∧ (∀ d ∈ I.dims, 1 ≤ d) ∧
1 ≤ I.threshold` for `SCHMIDT-PARTITION` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_schmidtValidPrefix :
    ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ decide (2 ≤ I.dims.length ∧ (∀ d ∈ I.dims, 1 ≤ d) ∧ 1 ≤ I.threshold)) := by
  let idB : List Bool → List Bool := id
  let enc1 := encodeProdList encodeSchmidtPartition unaryUnit
  have hEnc : ComputableInPolyTime encodeSchmidtPartition idB encodeSchmidtPartition :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hCons : ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList
      (fun I ↦ I.threshold :: I.dims) :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime encodeSchmidtPartition unaryUnit (fun I ↦ I.dims.length) := by
    have hcons : ComputableInPolyTime encodeSchmidtPartition unaryUnit
        (fun I ↦ I.dims.length + 1) :=
      (hCons.comp computableInPolyTime_len_binNatList).of_eq fun I ↦ by simp
    exact (psub hcons (pconst 1)).of_eq fun I ↦ by simp
  have hBinK : ComputableInPolyTime encodeSchmidtPartition idB
      (fun I ↦ binNthRaw (encodeSchmidtPartition I) 0) :=
    (hEnc.prodMk (pconst 0)).comp computableInPolyTime_binNthRaw
  have hKPos : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ binLe [true] (binNthRaw (encodeSchmidtPartition I) 0)) :=
    ((pconst [true]).prodMk hBinK).comp computableInPolyTime_binLe
  have hnGe2 : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ decide (2 ≤ I.dims.length)) := ple (pconst 2) hn
  have hDimI : ComputableInPolyTime enc1 idB
      (fun q ↦ binNthRaw (encodeSchmidtPartition q.1) (q.2 + 1)) :=
    ((pfst.comp hEnc).prodMk (padd psnd (pconst 1))).comp computableInPolyTime_binNthRaw
  have hDimsPos : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ (List.range I.dims.length).all
        fun i ↦ binLe [true] (binNthRaw (encodeSchmidtPartition I) (i + 1))) :=
    hn.forall_lt (((pconst [true]).prodMk hDimI).comp computableInPolyTime_binLe)
  refine ((hnGe2.and hDimsPos).and hKPos).of_eq fun I ↦ ?_
  apply Bool.eq_iff_iff.mpr
  have hbinOne : binVal [true] = 1 := by simp [binVal_cons, binVal_nil]
  have hbinK : binVal (binNthRaw (encodeSchmidtPartition I) 0) = I.threshold := by
    rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_zero,
      binVal_encodeBinaryNat]
  have hbinD : ∀ (i : ℕ) (hi : i < I.dims.length),
      binVal (binNthRaw (encodeSchmidtPartition I) (i + 1)) = I.dims[i] := fun i hi ↦ by
    rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_succ,
      binVal_encodeBinaryNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    binLe_eq_decide]
  constructor
  · rintro ⟨⟨hlen, hpos⟩, hK⟩
    refine ⟨hlen, fun d hd ↦ ?_, by rwa [hbinOne, hbinK] at hK⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have h := hpos i hi
    rwa [hbinOne, hbinD i hi] at h
  · rintro ⟨hlen, hpos, hK⟩
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, by rwa [hbinOne, hbinK]⟩
    rw [hbinOne, hbinD i hi]
    exact hpos _ (List.getElem_mem hi)

/-- Extracting `encodeBinaryNat I.threshold` from `encodeSchmidtPartition I` is computable in
polynomial time. -/
theorem computableInPolyTime_schmidtThresholdBin :
    ComputableInPolyTime encodeSchmidtPartition (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNat I.threshold) := by
  have hEnc : ComputableInPolyTime encodeSchmidtPartition (id : List Bool → List Bool)
      encodeSchmidtPartition := (computableInPolyTime_id id).reencode fun _ ↦ rfl
  exact ((hEnc.prodMk (pconst 0)).comp computableInPolyTime_binNthRaw).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [encodeSchmidtPartition_def, binNthRaw_encodeBinaryNatList, List.getD_cons_zero]

/-- Projecting `SchmidtPartitionInstance.dims` under `(encodeSchmidtPartition,
encodeBinaryNatList)` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_schmidtDims :
    ComputableInPolyTime encodeSchmidtPartition encodeBinaryNatList
      SchmidtPartitionInstance.dims := by
  let idB : List Bool → List Bool := id
  let encL := encodeProdList idB unaryUnit
  have hB : ComputableInPolyTime idB unaryUnit (fun L : List Bool ↦ L.length / 2) :=
    pdiv (plen (computableInPolyTime_id idB)) (pconst 2)
  have hDelim : ComputableInPolyTime encL unaryUnit (fun p : List Bool × ℕ ↦ delimCount p.1 p.2) :=
    psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not |>.of_eq fun _ ↦ rfl
  have hTok := ComputableInPolyTime.ite (ple (pconst 1) hDelim)
    (pcons (pgetD pfst (pmul (pconst 2) psnd))
      (pcons (pgetD pfst (padd (pmul (pconst 2) psnd) (pconst 1))) (pconst [])))
    (pconst [])
  have hDrop := hB.build_flatMap_bool hTok
  have hRaw : ComputableInPolyTime encodeSchmidtPartition idB
      (fun I ↦ encodeBinaryNatList I.dims) := by
    refine hDrop.reencode (ea := encodeSchmidtPartition) (eb := idB)
      (f := fun I ↦ encodeBinaryNatList I.dims) fun I ↦ ?_
    symm
    change (List.range ((encodeBinaryNatList (I.threshold :: I.dims)).length / 2)).flatMap _ = _
    let m := (encodeBinaryNat I.threshold).length
    let B := (encodeBinaryNatList I.dims).length / 2
    let L := encodeBinaryNatList (I.threshold :: I.dims)
    let L' := encodeBinaryNatList I.dims
    let g : ℕ → List Bool := fun p ↦
      if decide (1 ≤ delimCount L p) then [L.getD (2 * p) false, L.getD (2 * p + 1) false] else []
    have h1 : (List.range m).flatMap g = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      dsimp only [g, L]
      rw [delimCount_cons_lt I.threshold I.dims (List.mem_range.mp hp).le]
      rfl
    have h2 : [m].flatMap g = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, g, L, m,
        delimCount_cons_lt I.threshold I.dims le_rfl]
      rfl
    have h3 : ((List.range B).map (m + 1 + ·)).flatMap g = L' := by
      rw [List.flatMap_map]
      have hg : ∀ q ∈ List.range B, g (m + 1 + q) =
          [L'.getD (2 * q) false, L'.getD (2 * q + 1) false] := fun q _ ↦ by
        dsimp only [Function.comp_def, g, L, L', m]
        rw [delimCount_cons_ge I.threshold I.dims q,
          (getD_enc_cons I.threshold I.dims q).2.2.2.1,
          (getD_enc_cons I.threshold I.dims q).2.2.2.2]
        simp
      rw [List.flatMap_congr hg]
      exact range_flatMap_even_pairs L' (enc_len_props I.dims).1
    rw [(enc_len_props I.dims).2 I.threshold, list_range_add (m + 1), List.range_succ,
      List.flatMap_append, List.flatMap_append]
    change (List.range m).flatMap g ++ [m].flatMap g ++
        ((List.range B).map (m + 1 + ·)).flatMap g = L'
    rw [h1, h2, h3, List.nil_append, List.nil_append]
  rcases computableInPolyTime_iff.mp hRaw with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun I ↦ by have ho := M.outputsFun I; exact ho }⟩

end BinaryAndNP

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Concrete positive `SCHMIDT-PARTITION` instance: two qubits (`dims = [2, 2]`) with target
Schmidt number `2`. -/
def yesWitnessSchmidtPartition : SchmidtPartitionInstance := ⟨[2, 2], 2⟩

/-- Concrete negative `SCHMIDT-PARTITION` instance: two qubits (`dims = [2, 2]`) with target
Schmidt number `4`. -/
def noWitnessSchmidtPartition : SchmidtPartitionInstance := ⟨[2, 2], 4⟩

theorem yesWitnessSchmidtPartition_mem :
    yesWitnessSchmidtPartition ∈ schmidtPartitionLanguage := by
  rw [mem_schmidtPartitionLanguage_iff, hasBipartiteSchmidtState_iff_prod]
  let i0 : Fin yesWitnessSchmidtPartition.dims.length := ⟨0, by decide⟩
  let i1 : Fin yesWitnessSchmidtPartition.dims.length := ⟨1, by decide⟩
  have hcompl : ({i0} : Finset (Fin yesWitnessSchmidtPartition.dims.length))ᶜ = {i1} := by
    ext i
    have hi : i.1 < 2 := i.2
    simp only [Finset.mem_compl, Finset.mem_singleton, i0, i1, Fin.ext_iff]
    omega
  refine ⟨by decide, fun d hd ↦ by simp [yesWitnessSchmidtPartition] at hd; omega,
    by decide, {i0}, ⟨i0, Finset.mem_singleton_self i0⟩,
    ⟨i1, Finset.mem_compl.mpr (by simp [i0, i1, Fin.ext_iff])⟩, ?_, ?_⟩
  · rw [Finset.prod_singleton]; dsimp only [i0]; simp [yesWitnessSchmidtPartition]
  · rw [hcompl, Finset.prod_singleton]; dsimp only [i1]; simp [yesWitnessSchmidtPartition]

theorem noWitnessSchmidtPartition_not_mem :
    noWitnessSchmidtPartition ∉ schmidtPartitionLanguage := by
  rw [mem_schmidtPartitionLanguage_iff, hasBipartiteSchmidtState_iff_prod]
  rintro ⟨_, _, _, S, hS, hSc, hprodS, _⟩
  let i0 : Fin noWitnessSchmidtPartition.dims.length := ⟨0, by decide⟩
  let i1 : Fin noWitnessSchmidtPartition.dims.length := ⟨1, by decide⟩
  have hcase : ∀ i : Fin noWitnessSchmidtPartition.dims.length, i = i0 ∨ i = i1 := fun i ↦ by
    have : i.1 < 2 := i.2
    by_cases hi : i.1 = 0
    · exact Or.inl (Fin.ext hi)
    · exact Or.inr (Fin.ext (by dsimp only [i1]; omega))
  have hS0 : S = {i0} ∨ S = {i1} := by
    by_cases h0 : i0 ∈ S <;> by_cases h1 : i1 ∈ S
    · exact absurd hSc (Finset.not_nonempty_iff_eq_empty.mpr (by
        ext i; simp only [Finset.mem_compl, Finset.notMem_empty, iff_false, not_not]
        rcases hcase i with rfl | rfl <;> assumption))
    · left; ext i; simp only [Finset.mem_singleton]
      exact ⟨fun hi ↦ (hcase i).resolve_right (by rintro rfl; exact h1 hi), fun hi ↦ hi ▸ h0⟩
    · right; ext i; simp only [Finset.mem_singleton]
      exact ⟨fun hi ↦ (hcase i).resolve_left (by rintro rfl; exact h0 hi), fun hi ↦ hi ▸ h1⟩
    · exact absurd hS (Finset.not_nonempty_iff_eq_empty.mpr (by
        ext i; simp only [Finset.notMem_empty, iff_false]
        rcases hcase i with rfl | rfl <;> assumption))
  rcases hS0 with rfl | rfl
  · rw [Finset.prod_singleton] at hprodS
    dsimp only [i0] at hprodS; simp [noWitnessSchmidtPartition] at hprodS
  · rw [Finset.prod_singleton] at hprodS
    dsimp only [i1] at hprodS; simp [noWitnessSchmidtPartition] at hprodS

/-- Non-vacuity separation witness showing `schmidtPartitionLanguage` is neither empty nor
universal. -/
theorem schmidtPartition_witness_separation :
    yesWitnessSchmidtPartition ∈ schmidtPartitionLanguage ∧
      noWitnessSchmidtPartition ∉ schmidtPartitionLanguage :=
  ⟨yesWitnessSchmidtPartition_mem, noWitnessSchmidtPartition_not_mem⟩

end Witnesses

end Papers.arxiv_2411_05703
