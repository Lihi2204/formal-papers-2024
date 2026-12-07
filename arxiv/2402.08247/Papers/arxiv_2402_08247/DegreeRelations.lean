module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration
public import Papers.arxiv_2402_08247.Defs

import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Enumeration and Hyper-Enumeration Degree Relations

Formalization of the degree hierarchy relations (Theorem 1.6) and hyper-cototality closure under
enumeration equivalence (Lemma 2.5) from Ang Li, *Introenumerability, Autoreducibility, and
Randomness* (`arXiv:2402.08247v1`), built on `Computability.HyperEnumerationReducible` and its
Sanchis calculus from `PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration`:

- McCarthy's theorem (2018, Theorem 2.2) that every cototal enumeration degree is a uniformly
  introenumerable enumeration degree (`hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`),
  proved unconditionally under standard Lean axioms.
- The direct inclusion from uniformly introenumerable to introenumerable enumeration degrees
  (`hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`), proved unconditionally under
  standard Lean axioms.
- The Goh–Jacobsen-Grocott–Miller–Soskova theorem (`isHyperCototal_of_isIntroenumerable` and
  `hasHyperCototalEDegree_of_hasIntroenumerableEDegree`) that every introenumerable set is
  hyper-cototal and every introenumerable enumeration degree is hyper-cototal, proved
  unconditionally under standard Lean axioms via an enumeration pointed tree construction,
  yielding the complete unconditional `degree_hierarchy_relations` (Theorem 1.6).
- Closure of hyper-cototal sets under enumeration equivalence
  (`isHyperCototal_of_hasHyperCototalEDegree`, Lemma 2.5), proved unconditionally under standard
  Lean axioms via Sanchis's embedding and complement theorems from
  `PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration`.

## Main declarations

- `Papers.arxiv_2402_08247.hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`,
  `Papers.arxiv_2402_08247.hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`,
  `Papers.arxiv_2402_08247.isHyperCototal_of_isIntroenumerable`,
  `Papers.arxiv_2402_08247.hasHyperCototalEDegree_of_hasIntroenumerableEDegree`,
  `Papers.arxiv_2402_08247.degree_hierarchy_relations`: hierarchy of cototal, uniformly
  introenumerable, introenumerable, and hyper-cototal enumeration degrees.
- `Papers.arxiv_2402_08247.isHyperCototal_of_hasHyperCototalEDegree`: every set of hyper-cototal
  enumeration degree is hyper-cototal.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`):
- Section 1 (Theorem 1.6, lines 154–160):
  `hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`,
  `hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`,
  `isHyperCototal_of_isIntroenumerable`,
  `hasHyperCototalEDegree_of_hasIntroenumerableEDegree`, `degree_hierarchy_relations`.
- Section 2 (Lemma 2.5, lines 199–205): `isHyperCototal_of_hasHyperCototalEDegree` (using
  `Computability.hyperEnumerationReducible_of_enumerationReducible`,
  `Computability.hyperEnumerationReducible_compl_of_enumerationReducible`, and
  `Computability.HyperEnumerationReducible.trans`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable Nat.Partrec TauCeti.Enumeration
open PaperLib PaperLib.Computability PaperLib.Enumeration

/-! ### Degree hierarchy relations (Theorem 1.6) and Lemma 2.5 -/

section CototalToUniformlyIntroenumerable

private def negSet (σ : List Bool) : Set ℕ :=
  {j | ∃ h : j < σ.length, σ[j] = false}

private def goodWord (c : Code) (B : Set ℕ) (σ : List Bool) : Prop :=
  ∀ i (hi : i < σ.length),
    (σ[i] = true → i ∈ B) ∧
    (σ[i] = false → i ∉ enumOp (c.domStage σ.length : Set ℕ) (negSet σ))

private def negStageOk (c : Code) (σ : List Bool) : Prop :=
  ∀ i (hi : i < σ.length), σ[i] = false →
    i ∉ enumOp (c.domStage σ.length : Set ℕ) (negSet σ)

private def posCode (σ : List Bool) : ℕ :=
  Finset.equivBitIndices.symm (((List.range σ.length).filter fun i ↦ σ[i]? = some true).toFinset)

private def coversPos (τ σ : List Bool) : Prop :=
  ∃ h : τ.length ≤ σ.length,
    ∀ i (hi : i < τ.length), τ[i] = true → σ[i]'(lt_of_lt_of_le hi h) = true

private lemma goodWord_of_prefix {c : Code} {B : Set ℕ} {τ σ : List Bool}
    (hσ : goodWord c B σ) (hpref : τ <+: σ) : goodWord c B τ := by
  rcases hpref with ⟨r, rfl⟩
  intro i hi
  have hiσ : i < (τ ++ r).length := Nat.lt_of_lt_of_le hi (by simp)
  have hget : (τ ++ r)[i] = τ[i] := List.getElem_append_left hi
  refine ⟨fun ht ↦ (hσ i hiσ).1 (hget.trans ht), fun hf hmem ↦ (hσ i hiσ).2 (hget.trans hf) ?_⟩
  refine enumOp_mono ?_ ?_ hmem
  · exact Finset.coe_subset.mpr (c.monotone_domStage (by simp))
  · rintro j ⟨hj, hjf⟩
    exact ⟨Nat.lt_of_lt_of_le hj (by simp), (List.getElem_append_left hj).trans hjf⟩

private lemma goodWord_prefixWord_setToSeq {c : Code} {B : Set ℕ}
    (hB : enumOp {z | (c.eval z).Dom} Bᶜ = B) (n : ℕ) :
    goodWord c B (prefixWord (setToSeq B) n) := by
  intro i hi
  rw [getElem_prefixWord]
  refine ⟨fun ht ↦ (setToSeq_apply B i).mp ht, fun hf hmem ↦ ?_⟩
  have hiB : i ∉ B := (setToSeq_apply_eq_false B i).mp hf
  apply hiB
  rw [← hB]
  refine enumOp_mono ?_ ?_ hmem
  · intro z hz
    exact Set.mem_ofPred_eq.mpr
      (c.exists_mem_domStage_iff.mp ⟨(prefixWord (setToSeq B) n).length, Finset.mem_coe.mp hz⟩)
  · rintro j ⟨hj, hjf⟩
    rw [getElem_prefixWord] at hjf
    exact (setToSeq_apply_eq_false B j).mp hjf

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

private lemma primrec_posCode : Primrec posCode := by
  have h_filter : Primrec fun σ : List Bool ↦
      (List.range σ.length).filter (fun i ↦ σ[i]? = some true) :=
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.list_length)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
          (Primrec.const (some true)))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂).of_eq fun σ ↦ by
      rw [← List.filterMap_eq_filter]
      congr 1; funext i; by_cases h : σ[i]? = some true <;> simp [Option.guard, h]
  exact Primrec.equivBitIndices_symm_toFinset.comp h_filter

private lemma primrecPred_negStageOk (c : Code) : PrimrecPred (negStageOk c) := by
  have h_bit : PrimrecRel fun (j : ℕ) (p : List Bool × ℕ) ↦
      j < p.1.length ∧ p.1[j]? = some false :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).and
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some false)))
  have h_all_bits : PrimrecPred fun p : List Bool × ℕ ↦
      ∀ j ∈ p.2.unpair.2.bitIndices, j < p.1.length ∧ p.1[j]? = some false :=
    (h_bit.forall_mem_list.comp
      (Primrec.nat_bitIndices.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      Primrec.id).of_eq fun _ ↦ Iff.rfl
  have h_stage : PrimrecRel fun (z : ℕ) (p : List Bool × ℕ) ↦
      z ∈ c.domStage p.1.length :=
    Code.primrecRel_mem_domStage.comp
      ((Primrec.const c).pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      Primrec.fst
  have h_z_bad : PrimrecRel fun (z : ℕ) (p : List Bool × ℕ) ↦
      z ∈ c.domStage p.1.length → z.unpair.1 = p.2 →
        ¬ ∀ j ∈ z.unpair.2.bitIndices, j < p.1.length ∧ p.1[j]? = some false :=
    primrecPred_imp h_stage
      (primrecPred_imp
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (h_all_bits.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)).not)
  have h_i_bad : PrimrecRel fun (i : ℕ) (σ : List Bool) ↦
      σ[i]? = some false →
        ∀ z ∈ List.range σ.length,
          z ∈ c.domStage σ.length → z.unpair.1 = i →
            ¬ ∀ j ∈ z.unpair.2.bitIndices, j < σ.length ∧ σ[j]? = some false :=
    primrecPred_imp
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const (some false)))
      (h_z_bad.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.snd.pair Primrec.fst))
  have h_main : PrimrecPred fun σ : List Bool ↦
      ∀ i ∈ List.range σ.length, σ[i]? = some false →
        ∀ z ∈ List.range σ.length,
          z ∈ c.domStage σ.length → z.unpair.1 = i →
            ¬ ∀ j ∈ z.unpair.2.bitIndices, j < σ.length ∧ σ[j]? = some false :=
    (h_i_bad.forall_mem_list.comp
      (Primrec.list_range.comp Primrec.list_length) Primrec.id).of_eq fun _ ↦ Iff.rfl
  refine h_main.of_eq fun σ ↦ ?_
  simp only [negStageOk, List.mem_range, mem_enumOp, not_exists, not_and]
  constructor
  · intro hall i hi hfalse
    have hi_some : σ[i]? = some false := by rw [List.getElem?_eq_getElem hi, hfalse]
    intro u hu_dom hsub
    have hu_lt : Nat.pair i u < σ.length := Finset.mem_range.mp (c.domStage_subset_range _ hu_dom)
    refine hall i hi hi_some (Nat.pair i u) hu_lt hu_dom (by simp) fun j hj_bits ↦ ?_
    have hj_mem : j ∈ Finset.equivBitIndices u := by simpa using hj_bits
    obtain ⟨hj_lt, hj_false⟩ := hsub hj_mem
    exact ⟨hj_lt, by rw [List.getElem?_eq_getElem hj_lt, hj_false]⟩
  · intro hall i hi hi_some z hz_lt hz_dom hz_fst hbits
    have hfalse : σ[i] = false := by
      rw [List.getElem?_eq_getElem hi] at hi_some
      exact Option.some.inj hi_some
    refine hall i hi hfalse z.unpair.2 (by rwa [← hz_fst, Nat.pair_unpair]) fun j hj_mem ↦ ?_
    obtain ⟨hj_lt, hj_some⟩ := hbits j (by simpa using hj_mem)
    rw [List.getElem?_eq_getElem hj_lt] at hj_some
    exact ⟨hj_lt, Option.some.inj hj_some⟩

private lemma primrecPred_coversPos :
    PrimrecPred fun p : List Bool × List Bool ↦ coversPos p.1 p.2 := by
  have h_bit : PrimrecRel fun (i : ℕ) (p : List Bool × List Bool) ↦
      p.1[i]? = some true → p.2[i]? = some true :=
    primrecPred_imp
      (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some true)))
      (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some true)))
  have h_all : PrimrecPred fun p : List Bool × List Bool ↦
      p.1.length ≤ p.2.length ∧
        ∀ i ∈ List.range p.1.length, p.1[i]? = some true → p.2[i]? = some true :=
    (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).and
      ((h_bit.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id).of_eq
        fun _ ↦ Iff.rfl)
  refine h_all.of_eq fun p ↦ ?_
  simp only [coversPos, List.mem_range]
  refine ⟨fun ⟨hlen, hall⟩ ↦ ⟨hlen, fun i hi htrue ↦ ?_⟩,
    fun ⟨hlen, hall⟩ ↦ ⟨hlen, fun i hi hsome ↦ ?_⟩⟩
  · have hsome : p.1[i]? = some true := by rw [List.getElem?_eq_getElem hi, htrue]
    have hsome₂ := hall i hi hsome
    rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen)] at hsome₂
    exact Option.some.inj hsome₂
  · rw [List.getElem?_eq_getElem hi] at hsome
    rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen), hall i hi (Option.some.inj hsome)]

private lemma goodWord_iff_posCode_and_negStageOk {c : Code} {B : Set ℕ} {σ : List Bool} :
    goodWord c B σ ↔
      (Finset.equivBitIndices (posCode σ) : Set ℕ) ⊆ B ∧ negStageOk c σ := by
  simp only [goodWord, negStageOk, posCode, Finset.equivBitIndices.apply_symm_apply,
    Set.subset_def, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, fun i hi hf ↦ (h i hi).2 hf⟩
    rintro i ⟨hi, hi_some⟩
    rw [List.getElem?_eq_getElem hi] at hi_some
    exact (h i hi).1 (Option.some.inj hi_some)
  · rintro ⟨hpos, hneg⟩ i hi
    refine ⟨fun ht ↦ hpos i ⟨hi, ?_⟩, hneg i hi⟩
    rw [List.getElem?_eq_getElem hi, ht]

private lemma exists_infinite_path_of_infinite_encode {Y : Set ℕ} (hYinf : Y.Infinite)
    (hYT : ∀ t ∈ Y, ∃ σ : List Bool, t = encode σ) :
    ∃ X : ℕ → Bool, ∀ n : ℕ, ∃ σ : List Bool, encode σ ∈ Y ∧ prefixWord X n <+: σ := by
  classical
  let extSet (ρ : List Bool) : Set ℕ := {t ∈ Y | ∃ σ : List Bool, t = encode σ ∧ ρ <+: σ}
  have hext_nil : (extSet []).Infinite := by
    have heq : extSet [] = Y := by
      ext t
      exact ⟨fun ht ↦ ht.1, fun ht ↦ let ⟨σ, hσ⟩ := hYT t ht; ⟨ht, σ, hσ, List.nil_prefix⟩⟩
    rwa [heq]
  have hext_step : ∀ ρ : List Bool, (extSet ρ).Infinite →
      (extSet (ρ ++ [false])).Infinite ∨ (extSet (ρ ++ [true])).Infinite := by
    intro ρ hinf
    by_contra! hboth
    have hsub : extSet ρ ⊆ {encode ρ} ∪ extSet (ρ ++ [false]) ∪ extSet (ρ ++ [true]) := by
      rintro t ⟨htY, σ, rfl, hpref⟩
      rcases hpref with ⟨r, rfl⟩
      cases r with
      | nil => simp
      | cons b r' =>
        cases b
        · left; right
          exact ⟨htY, ρ ++ false :: r', rfl, ⟨r', by simp⟩⟩
        · right
          exact ⟨htY, ρ ++ true :: r', rfl, ⟨r', by simp⟩⟩
    exact hinf (((Set.finite_singleton (encode ρ)).union hboth.1).union hboth.2 |>.subset hsub)
  let step : List Bool → List Bool := fun ρ ↦
    if (extSet (ρ ++ [false])).Infinite then ρ ++ [false] else ρ ++ [true]
  let path : ℕ → List Bool := Nat.rec [] (fun _ ρ ↦ step ρ)
  have hpath_succ : ∀ n : ℕ, path (n + 1) = step (path n) := fun _ ↦ rfl
  have hpath_len : ∀ n : ℕ, (path n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hpath_succ]
      dsimp only [step]
      split_ifs <;> simp [ih]
  have hpath_inf : ∀ n : ℕ, (extSet (path n)).Infinite := by
    intro n
    induction n with
    | zero => exact hext_nil
    | succ n ih =>
      rw [hpath_succ]
      dsimp only [step]
      split_ifs with h0
      · exact h0
      · exact (hext_step (path n) ih).resolve_left h0
  have hpath_pref : ∀ n : ℕ, path n <+: path (n + 1) := by
    intro n
    rw [hpath_succ]
    dsimp only [step]
    split_ifs <;> simp
  let X : ℕ → Bool :=
    fun n ↦ (path (n + 1))[n]'(by have h1 := hpath_len (n + 1); omega)
  have hpref_path : ∀ n : ℕ, prefixWord X n = path n := by
    intro n
    induction n with
    | zero => exact prefixWord_zero X
    | succ n ih =>
      rw [prefixWord_succ, ih]
      refine List.ext_getElem (by simp [hpath_len]) fun i hi₁ hi₂ ↦ ?_
      by_cases hilt : i < n
      · have hpi : i < (path n).length := by rwa [hpath_len]
        rw [List.getElem_append_left hpi, (hpath_pref n).getElem hpi]
      · have hieq : i = n := by
          have : i < n + 1 := by simpa [hpath_len] using hi₁
          omega
        subst hieq
        simp [X, hpath_len]
  refine ⟨X, fun n ↦ ?_⟩
  obtain ⟨t, htY, σ, rfl, hpref⟩ := (hpath_inf n).nonempty
  exact ⟨σ, htY, hpref_path n ▸ hpref⟩

end CototalToUniformlyIntroenumerable

/-- McCarthy's theorem (2018, Theorem 2.2): every cototal enumeration degree is a uniformly
introenumerable enumeration degree. -/
theorem hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree {A : Set ℕ}
    (hA : HasCototalEDegree A) : HasUniformlyIntroenumerableEDegree A := by
  rw [hasCototalEDegree_iff] at hA
  obtain ⟨B, hAB, hB_cot⟩ := hA
  obtain ⟨hAB₁, hAB₂⟩ := enumerationEquiv_iff.mp hAB
  by_cases hBfin : B.Finite
  · have hBre : REPred (· ∈ B) := REPred.finite hBfin
    have hAre : REPred (· ∈ A) := REPred.of_enumerationReducible hAB₁ hBre
    have hAuniv : EnumerationEquiv A Set.univ :=
      enumerationEquiv_iff.mpr
        ⟨(rePred_iff_forall_enumerationReducible.mp hAre) Set.univ,
         (rePred_iff_forall_enumerationReducible.mp REPred.univ) A⟩
    rw [hasUniformlyIntroenumerableEDegree_iff]
    exact ⟨Set.univ, hAuniv, isUniformlyIntroenumerable_univ⟩
  · have hBinf : B.Infinite := hBfin
    rw [isCototal_iff, enumerationReducible_def] at hB_cot
    obtain ⟨W, hW, hWB⟩ := hB_cot
    obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
    let c : Code := ofNat Code e
    have hB_eq : enumOp {z | (c.eval z).Dom} Bᶜ = B := by
      have hW_eq : ceSet e = {z | (c.eval z).Dom} := Set.ext fun z ↦ mem_ceSet
      rwa [← hW_eq]
    let T : Set ℕ := {t | ∃ σ : List Bool, t = encode σ ∧ goodWord c B σ}
    have hT_inf : T.Infinite := by
      let f : ℕ → ℕ := fun n ↦ encode (prefixWord (setToSeq B) n)
      have hinj : Function.Injective f := by
        intro m n hmn
        have hlen := congrArg List.length (encode_injective hmn)
        simpa using hlen
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨prefixWord (setToSeq B) n, rfl, goodWord_prefixWord_setToSeq hB_eq n⟩
    have hBT : EnumerationReducible B T := by
      let R_BT : ℕ → List Bool → Prop := fun z σ ↦
        z.unpair.2 = 2 ^ encode σ ∧ ∃ hi : z.unpair.1 < σ.length, σ[z.unpair.1] = true
      have hR_BT : PrimrecRel R_BT :=
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.encode.comp Primrec.snd))).and
          ((Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
            (Primrec.const (some true))).of_eq fun p ↦ by
            by_cases hlt : p.1.unpair.1 < p.2.length
            · rw [List.getElem?_eq_getElem hlt]; simp [hlt]
            · rw [List.getElem?_eq_none (not_lt.mp hlt)]; simp [hlt])
      let W_BT : Set ℕ := {z | ∃ σ : List Bool, R_BT z σ}
      have hW_BT : REPred (· ∈ W_BT) :=
        (REPred.exists_primcodable hR_BT.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      rw [enumerationReducible_def]
      refine ⟨W_BT, hW_BT, Set.ext fun i ↦ ?_⟩
      rw [mem_enumOp]
      constructor
      · rintro ⟨u, ⟨σ, hu_eq, hi_lt, htrue⟩, hsub⟩
        simp only [Nat.unpair_pair] at hu_eq hi_lt htrue
        subst hu_eq
        have hencT : encode σ ∈ T := by
          have : (Finset.equivBitIndices (2 ^ encode σ) : Set ℕ) = {encode σ} := by ext w; simp
          rw [this] at hsub
          exact hsub rfl
        obtain ⟨σ', henc_eq, hgood⟩ := hencT
        obtain rfl := encode_injective henc_eq
        have hi_lt' : i < σ.length := by simpa using hi_lt
        exact (hgood i hi_lt').1 htrue
      · intro hiB
        let σ := prefixWord (setToSeq B) (i + 1)
        have hi_lt : i < σ.length := by simp [σ]
        have htrue : σ[i] = true := by
          rw [getElem_prefixWord]; exact (setToSeq_apply B i).mpr hiB
        refine ⟨2 ^ encode σ, ⟨σ, by simp, by simpa using hi_lt, by simpa using htrue⟩, ?_⟩
        intro w hw
        have hw_eq : w = encode σ := by simpa using hw
        subst hw_eq
        exact ⟨σ, rfl, goodWord_prefixWord_setToSeq hB_eq (i + 1)⟩
    have hTB : EnumerationReducible T B := by
      let R_TB : ℕ → List Bool → Prop := fun z σ ↦
        z.unpair.1 = encode σ ∧ z.unpair.2 = posCode σ ∧ negStageOk c σ
      have hR_TB : PrimrecRel R_TB :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.encode.comp Primrec.snd)).and
          ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (primrec_posCode.comp Primrec.snd)).and
            ((primrecPred_negStageOk c).comp Primrec.snd))
      let W_TB : Set ℕ := {z | ∃ σ : List Bool, R_TB z σ}
      have hW_TB : REPred (· ∈ W_TB) :=
        (REPred.exists_primcodable hR_TB.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      rw [enumerationReducible_def]
      refine ⟨W_TB, hW_TB, Set.ext fun t ↦ ?_⟩
      rw [mem_enumOp]
      constructor
      · rintro ⟨u, ⟨σ, ht_eq, hu_eq, hneg⟩, hsub⟩
        simp only [Nat.unpair_pair] at ht_eq hu_eq
        subst ht_eq hu_eq
        exact ⟨σ, rfl, goodWord_iff_posCode_and_negStageOk.mpr ⟨hsub, hneg⟩⟩
      · rintro ⟨σ, rfl, hgood⟩
        obtain ⟨hpos, hneg⟩ := goodWord_iff_posCode_and_negStageOk.mp hgood
        exact ⟨posCode σ, ⟨σ, by simp, by simp, hneg⟩, hpos⟩
    have hT_uie : IsUniformlyIntroenumerable T := by
      rw [isUniformlyIntroenumerable_iff]
      let R_int : ℕ → List Bool × List Bool → Prop := fun z p ↦
        z.unpair.1 = encode p.1 ∧ z.unpair.2 = 2 ^ encode p.2 ∧
          negStageOk c p.1 ∧ coversPos p.1 p.2
      have hR_int : PrimrecRel R_int :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))).and
          ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (Primrec.nat_pow.comp (Primrec.const 2)
              (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))).and
            (((primrecPred_negStageOk c).comp (Primrec.fst.comp Primrec.snd)).and
              (primrecPred_coversPos.comp Primrec.snd)))
      let W_int : Set ℕ := {z | ∃ p : List Bool × List Bool, R_int z p}
      have hW_int : REPred (· ∈ W_int) :=
        (REPred.exists_primcodable hR_int.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      refine ⟨hT_inf, W_int, hW_int, fun Y hYT hYinf ↦ Set.Subset.antisymm ?_ ?_⟩
      · intro t ht
        rw [mem_enumOp] at ht
        obtain ⟨u, ⟨⟨τ, σ⟩, ht_eq, hu_eq, hneg, hcov⟩, hsub⟩ := ht
        simp only [Nat.unpair_pair] at ht_eq hu_eq
        subst ht_eq hu_eq
        have henc_σ_Y : encode σ ∈ Y := by
          have : (Finset.equivBitIndices (2 ^ encode σ) : Set ℕ) = {encode σ} := by ext w; simp
          rw [this] at hsub
          exact hsub rfl
        obtain ⟨σ', henc_eq, hgood_σ⟩ := hYT henc_σ_Y
        obtain rfl := encode_injective henc_eq
        refine ⟨τ, rfl, goodWord_iff_posCode_and_negStageOk.mpr ⟨?_, hneg⟩⟩
        simp only [posCode, Finset.equivBitIndices.apply_symm_apply, Set.subset_def,
          Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        rintro i ⟨hi_lt, hi_some⟩
        rw [List.getElem?_eq_getElem hi_lt] at hi_some
        have hi_true : τ[i] = true := Option.some.inj hi_some
        obtain ⟨hlen_cov, hcov_get⟩ := hcov
        have hi_σ_lt : i < σ.length := lt_of_lt_of_le hi_lt hlen_cov
        exact (hgood_σ i hi_σ_lt).1 (hcov_get i hi_lt hi_true)
      · obtain ⟨X, hX⟩ := exists_infinite_path_of_infinite_encode hYinf fun t ht ↦
          let ⟨σ, hσ, _⟩ := hYT ht; ⟨σ, hσ⟩
        have hX_good : ∀ m : ℕ, goodWord c B (prefixWord X m) := by
          intro m
          obtain ⟨σ, hσY, hpref⟩ := hX m
          obtain ⟨σ', henc_eq, hgood_σ⟩ := hYT hσY
          obtain rfl := encode_injective henc_eq
          exact goodWord_of_prefix hgood_σ hpref
        have hX_eq : X = setToSeq B := by
          ext i
          cases hXi : X i
          · symm
            rw [setToSeq_apply_eq_false]
            intro hiB
            rw [← hB_eq, mem_enumOp] at hiB
            obtain ⟨u, hu_dom, huBc⟩ := hiB
            obtain ⟨s₀, hs₀⟩ := c.exists_mem_domStage_iff.mpr (Set.mem_ofPred_eq.mp hu_dom)
            let M := max (i + 1) s₀
            let ρ := prefixWord X M
            have hiM : i < ρ.length := by
              rw [length_prefixWord]
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
            have hρi : ρ[i] = false := by rw [getElem_prefixWord, hXi]
            refine (hX_good M i hiM).2 hρi ?_
            rw [mem_enumOp, length_prefixWord]
            refine ⟨u, Finset.mem_coe.mpr (c.monotone_domStage (le_max_right _ _) hs₀),
              fun j hj ↦ ?_⟩
            have hjBc : j ∈ Bᶜ := huBc hj
            have hju : j < u := by
              have hbit : u.testBit j = true := by simpa using hj
              exact j.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit)
            have hu_pair : u ≤ Nat.pair i u := Nat.right_le_pair i u
            have hpair_lt : Nat.pair i u < s₀ := Finset.mem_range.mp (c.domStage_subset_range _ hs₀)
            have hjM : j < ρ.length := by
              rw [length_prefixWord]
              exact (hju.trans_le hu_pair).trans (hpair_lt.trans_le (le_max_right _ _))
            refine ⟨hjM, ?_⟩
            rw [getElem_prefixWord]
            cases hXj : X j with
            | false => rfl
            | true =>
              have hj_lt_M : j < (prefixWord X M).length := hjM
              have hjB : j ∈ B := (hX_good M j hj_lt_M).1 (by rw [getElem_prefixWord, hXj])
              exact absurd hjB hjBc
          · symm
            rw [setToSeq_apply]
            have hi_lt : i < (prefixWord X (i + 1)).length := by simp
            exact (hX_good (i + 1) i hi_lt).1 (by rw [getElem_prefixWord, hXi])
        rintro t ⟨τ, rfl, hgood_τ⟩
        obtain ⟨σ, hσY, hpref⟩ := hX τ.length
        rw [hX_eq] at hpref
        have hcov : coversPos τ σ := by
          refine ⟨by simpa using hpref.length_le, fun i hi htrue ↦ ?_⟩
          have hiB : i ∈ B := (hgood_τ i hi).1 htrue
          have hi_pref : i < (prefixWord (setToSeq B) τ.length).length := by simpa using hi
          rw [← hpref.getElem hi_pref, getElem_prefixWord]
          exact (setToSeq_apply B i).mpr hiB
        rw [mem_enumOp]
        refine ⟨2 ^ encode σ, ⟨(τ, σ), by simp, by simp,
          (goodWord_iff_posCode_and_negStageOk.mp hgood_τ).2, hcov⟩, ?_⟩
        intro w hw
        have hw_eq : w = encode σ := by simpa using hw
        rwa [hw_eq]
    rw [hasUniformlyIntroenumerableEDegree_iff]
    exact ⟨T, hAB.trans (enumerationEquiv_iff.mpr ⟨hBT, hTB⟩), hT_uie⟩

/-- Every uniformly introenumerable enumeration degree is an introenumerable enumeration
degree. -/
theorem hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree {A : Set ℕ}
    (hA : HasUniformlyIntroenumerableEDegree A) : HasIntroenumerableEDegree A := by
  rw [hasUniformlyIntroenumerableEDegree_iff] at hA
  obtain ⟨B, hAB, hB⟩ := hA
  rw [isUniformlyIntroenumerable_iff] at hB
  obtain ⟨hBinf, W, hW, hB⟩ := hB
  rw [hasIntroenumerableEDegree_iff]
  refine ⟨B, hAB, ?_⟩
  rw [isIntroenumerable_iff]
  refine ⟨hBinf, fun Y hY hYinf ↦ ?_⟩
  rw [enumerationReducible_def]
  exact ⟨W, hW, hB Y hY hYinf⟩

section IntroenumerableToHyperCototal

private def listOfNat (n : ℕ) : List ℕ := (decode (α := List ℕ) n).getD []

private lemma listOfNat_encode (σ : List ℕ) : listOfNat (encode σ) = σ := by
  simp [listOfNat]

private lemma primrec_listOfNat : Primrec listOfNat :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private def listSet (σ : List ℕ) : Set ℕ := {x | x ∈ σ}

private def pathRange (p : ℕ → ℕ) : Set ℕ := {y | ∃ i : ℕ, p i = y}

private def IsDownwardClosed (T : Set (List ℕ)) : Prop :=
  ∀ ⦃σ τ : List ℕ⦄, σ <+: τ → τ ∈ T → σ ∈ T

private def HasPath (T : Set (List ℕ)) : Prop :=
  ∃ p : ℕ → ℕ, ∀ n : ℕ, prefixWord p n ∈ T

private def CoEnumBy (T : Set (List ℕ)) (A : Set ℕ) : Prop :=
  ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∀ σ : List ℕ, σ ∉ T ↔ encode σ ∈ enumOp W A

private def strictIncList (σ : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < σ.length), σ[i] < σ[i + 1]

private lemma strictIncList_of_prefix {σ τ : List ℕ} (h : σ <+: τ) (hτ : strictIncList τ) :
    strictIncList σ := by
  intro i hi
  have hi_lt : i < σ.length := by omega
  have hi1_lt : i + 1 < σ.length := hi
  have hτ_lt : i + 1 < τ.length := lt_of_lt_of_le hi1_lt h.length_le
  rw [h.getElem hi_lt, h.getElem hi1_lt]
  exact hτ i hτ_lt

private lemma primrecPred_strictIncList : PrimrecPred strictIncList := by
  have hrel : PrimrecRel fun (i : ℕ) (σ : List ℕ) ↦ σ[i]?.getD 0 < σ[i + 1]?.getD 0 :=
    Primrec.nat_lt.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const 0))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
        (Primrec.const 0))
  have hpred : PrimrecPred fun σ : List ℕ ↦
      ∀ i ∈ List.range (σ.length - 1), σ[i]?.getD 0 < σ[i + 1]?.getD 0 :=
    (hrel.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)))
      Primrec.id).of_eq fun _ ↦ Iff.rfl
  refine hpred.of_eq fun σ ↦ ?_
  simp only [strictIncList, List.mem_range]
  constructor
  · intro h i hi
    have hi_sub : i < σ.length - 1 := by omega
    have hi0 : i < σ.length := by omega
    simpa [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi] using h i hi_sub
  · intro h i hi
    have hi1 : i + 1 < σ.length := by omega
    have hi0 : i < σ.length := by omega
    simpa [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1] using h i hi1

private lemma primrecPred_mem_list : PrimrecPred fun p : ℕ × List ℕ ↦ p.1 ∈ p.2 := by
  have hrel : PrimrecRel fun (i : ℕ) (p : ℕ × List ℕ) ↦ p.2[i]? ≠ some p.1 :=
    (Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))).not
  have hpred : PrimrecPred fun p : ℕ × List ℕ ↦
      ¬ ∀ i ∈ List.range p.2.length, p.2[i]? ≠ some p.1 :=
    (hrel.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id).not
  refine hpred.of_eq fun p ↦ ?_
  simp only [List.mem_range, not_forall, not_not]
  constructor
  · rintro ⟨i, hi, hget⟩
    rw [List.getElem?_eq_getElem hi] at hget
    exact List.mem_iff_getElem.mpr ⟨i, hi, Option.some.inj hget⟩
  · intro hp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hget]⟩

private lemma primrecPred_isPrefix_list :
    PrimrecPred fun p : List ℕ × List ℕ ↦ p.1 <+: p.2 := by
  have hrel : PrimrecRel fun (i : ℕ) (p : List ℕ × List ℕ) ↦ p.1[i]? = p.2[i]? :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hpred : PrimrecPred fun p : List ℕ × List ℕ ↦
      p.1.length ≤ p.2.length ∧ ∀ i ∈ List.range p.1.length, p.1[i]? = p.2[i]? :=
    (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).and
      ((hrel.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id).of_eq
        fun _ ↦ Iff.rfl)
  refine hpred.of_eq fun p ↦ ?_
  simp only [List.mem_range]
  constructor
  · rintro ⟨hlen, hget⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hi_len : i < p.1.length := by simpa using hi₁
    have hq := hget i hi_len
    rw [List.getElem?_eq_getElem hi_len,
      List.getElem?_eq_getElem (lt_of_lt_of_le hi_len hlen)] at hq
    simpa [List.getElem_take] using Option.some.inj hq
  · intro hpref
    refine ⟨hpref.length_le, fun i hi ↦ ?_⟩
    rw [List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (lt_of_lt_of_le hi hpref.length_le), hpref.getElem hi]

private lemma prefixWord_nat_prefix_of_le (p : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    prefixWord p m <+: prefixWord p n := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [length_prefixWord, hmn]) fun i hi₁ hi₂ ↦ ?_
  simp [getElem_prefixWord, List.getElem_take]

private lemma prefixWord_nat_comparable (p : ℕ → ℕ) (m n : ℕ) :
    prefixWord p m <+: prefixWord p n ∨ prefixWord p n <+: prefixWord p m := by
  rcases le_total m n with hmn | hnm
  · exact Or.inl (prefixWord_nat_prefix_of_le p hmn)
  · exact Or.inr (prefixWord_nat_prefix_of_le p hnm)

private lemma mem_prefixWord_nat_iff {p : ℕ → ℕ} {n x : ℕ} :
    x ∈ prefixWord p n ↔ ∃ i < n, p i = x := by
  simp only [List.mem_iff_getElem, length_prefixWord]
  exact ⟨fun ⟨i, hi, hpi⟩ ↦ ⟨i, hi, by simpa [getElem_prefixWord] using hpi⟩,
    fun ⟨i, hi, hpi⟩ ↦ ⟨i, hi, by simpa [getElem_prefixWord] using hpi⟩⟩

private lemma listSet_mono_of_prefix {σ τ : List ℕ} (h : σ <+: τ) : listSet σ ⊆ listSet τ :=
  fun _ hx ↦ h.subset hx

private lemma listSet_prefixWord_subset {p : ℕ → ℕ} (n : ℕ) :
    listSet (prefixWord p n) ⊆ pathRange p := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_prefixWord_nat_iff.mp hx
  exact ⟨i, rfl⟩

private lemma mem_ceEnumOp_pathRange_iff {e : ℕ} {p : ℕ → ℕ} {x : ℕ} :
    x ∈ ceEnumOp e (pathRange p) ↔ ∃ n : ℕ, x ∈ ceEnumOp e (listSet (prefixWord p n)) := by
  constructor
  · intro hx
    rw [ceEnumOp_apply, mem_enumOp_iff_exists_finset] at hx
    obtain ⟨F, hF, hxF⟩ := hx
    have hN : ∀ y ∈ F, ∃ i : ℕ, p i = y := fun y hy ↦ hF hy
    classical
    let N : ℕ := F.sup (fun y ↦ if h : ∃ i : ℕ, p i = y then Nat.find h + 1 else 0)
    refine ⟨N, ?_⟩
    rw [ceEnumOp_apply]
    refine enumOp_mono Set.Subset.rfl (fun y hy ↦ ?_) hxF
    have hy' : ∃ i : ℕ, p i = y := hN y hy
    have hlt : Nat.find hy' < N := by
      have hle : Nat.find hy' + 1 ≤ N :=
        Finset.le_sup (f := fun y ↦ if h : ∃ i : ℕ, p i = y then Nat.find h + 1 else 0) hy |>.trans'
          (by simp [hy'])
      omega
    exact mem_prefixWord_nat_iff.mpr ⟨Nat.find hy', hlt, Nat.find_spec hy'⟩
  · rintro ⟨n, hn⟩
    rw [ceEnumOp_apply] at hn ⊢
    exact enumOp_mono Set.Subset.rfl (listSet_prefixWord_subset n) hn

private def strictIncIn (X : Set ℕ) : Set (List ℕ) :=
  {σ | strictIncList σ ∧ ∀ x ∈ σ, x ∈ X}

private lemma strictIncIn_downward (X : Set ℕ) : IsDownwardClosed (strictIncIn X) :=
  fun _ _ h hτ ↦ ⟨strictIncList_of_prefix h hτ.1, fun x hx ↦ hτ.2 x (h.subset hx)⟩

private lemma strictIncIn_hasPath {X : Set ℕ} (hX : X.Infinite) : HasPath (strictIncIn X) := by
  let p : ℕ → ℕ := Nat.rec
    (Classical.choose hX.nonempty)
    (fun _ prev ↦ Classical.choose (hX.exists_gt prev))
  have hp_mem : ∀ n : ℕ, p n ∈ X := by
    intro n
    induction n with
    | zero => exact Classical.choose_spec hX.nonempty
    | succ n _ => exact (Classical.choose_spec (hX.exists_gt (p n))).1
  have hp_step : ∀ n : ℕ, p n < p (n + 1) :=
    fun n ↦ (Classical.choose_spec (hX.exists_gt (p n))).2
  refine ⟨p, fun n ↦ ⟨fun i hi ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hi0 : i < n := by
      rw [length_prefixWord] at hi
      omega
    have hi1 : i + 1 < n := by
      simpa [length_prefixWord] using hi
    rw [getElem_prefixWord, getElem_prefixWord]
    exact hp_step i
  · obtain ⟨i, _, rfl⟩ := mem_prefixWord_nat_iff.mp hx
    exact hp_mem i

private lemma strictIncIn_coEnumBy (X : Set ℕ) : CoEnumBy (strictIncIn X) Xᶜ := by
  let W₀ : Set ℕ :=
    {z : ℕ |
      (¬ strictIncList (listOfNat z.unpair.1) ∧ z.unpair.2 = 0) ∨
        ∃ x ∈ listOfNat z.unpair.1, z.unpair.2 = 2 ^ x}
  have hex : PrimrecPred fun z : ℕ ↦ ∃ x ∈ listOfNat z.unpair.1, z.unpair.2 = 2 ^ x := by
    have hrel : PrimrecRel fun (x : ℕ) (z : ℕ) ↦ z.unpair.2 ≠ 2 ^ x :=
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst)).not
    refine ((hrel.forall_mem_list.comp
      (primrec_listOfNat.comp (Primrec.fst.comp Primrec.unpair)) Primrec.id).not).of_eq fun z ↦ ?_
    simp
  have hW₀ : REPred (· ∈ W₀) :=
    ((primrecPred_strictIncList.comp
      (primrec_listOfNat.comp (Primrec.fst.comp Primrec.unpair))).not.and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.id))
        (Primrec.const 0)) |>.or hex).computablePred.to_re
  refine ⟨W₀, hW₀, fun σ ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · intro hnot
    by_cases hinc : strictIncList σ
    · have hexX : ∃ x ∈ σ, x ∉ X := by
        by_contra h
        push Not at h
        exact hnot ⟨hinc, h⟩
      obtain ⟨x, hxσ, hxX⟩ := hexX
      refine ⟨2 ^ x, ?_, ?_⟩
      · simp only [W₀, Set.mem_ofPred_eq, Nat.unpair_pair, listOfNat_encode]
        exact Or.inr ⟨x, hxσ, rfl⟩
      · intro k hk
        have hk_eq : k = x := by simpa using hk
        rwa [hk_eq]
    · refine ⟨0, ?_, by simp⟩
      simp only [W₀, Set.mem_ofPred_eq, Nat.unpair_pair, listOfNat_encode]
      exact Or.inl ⟨hinc, trivial⟩
  · rintro ⟨u, huW, huX⟩ hmem
    simp only [W₀, Set.mem_ofPred_eq, Nat.unpair_pair, listOfNat_encode] at huW
    rcases huW with ⟨hnotinc, _⟩ | ⟨x, hxσ, rfl⟩
    · exact hnotinc hmem.1
    · have hxXc : x ∈ Xᶜ := huX (by simp)
      exact hxXc (hmem.2 x hxσ)

private lemma rePred_mem_ceEnumOp_listSet (e : ℕ) :
    REPred fun p : ℕ × List ℕ ↦ p.1 ∈ ceEnumOp e (listSet p.2) := by
  have hmem : REPred fun q : (ℕ × List ℕ) × ℕ ↦
      Nat.pair q.1.1 q.2 ∈ ceSet e ∧ ∀ k ∈ q.2.bitIndices, k ∈ q.1.2 := by
    have h1 : REPred fun q : (ℕ × List ℕ) × ℕ ↦ Nat.pair q.1.1 q.2 ∈ ceSet e :=
      REPred.preimage
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
        (rePred_mem_ceSet e)
    have hrel : PrimrecRel fun (k : ℕ) (q : (ℕ × List ℕ) × ℕ) ↦ k ∈ q.1.2 :=
      primrecPred_mem_list.comp (Primrec.fst.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have h2 : REPred fun q : (ℕ × List ℕ) × ℕ ↦ ∀ k ∈ q.2.bitIndices, k ∈ q.1.2 :=
      ((hrel.forall_mem_list.comp (Primrec.nat_bitIndices.comp Primrec.snd)
        Primrec.id).of_eq fun _ ↦ Iff.rfl).computablePred.to_re
    exact h1.and h2
  refine (REPred.exists_primcodable hmem).of_eq fun p ↦ ?_
  rw [mem_ceEnumOp]
  simp only [Set.subset_def, Finset.mem_coe, Finset.equivBitIndices_apply, List.mem_toFinset,
    listSet, Set.mem_ofPred_eq]

private lemma coEnumBy_filter_ceEnumOp_subset {T : Set (List ℕ)} {X : Set ℕ}
    (hT : CoEnumBy T Xᶜ) (e : ℕ) :
    CoEnumBy {σ ∈ T | ceEnumOp e (listSet σ) ⊆ X} Xᶜ := by
  obtain ⟨W, hW, hTW⟩ := hT
  let R : ℕ × ℕ → Prop := fun p ↦
    p.2 ∈ ceEnumOp e (listSet (listOfNat p.1.unpair.1)) ∧ p.1.unpair.2 = 2 ^ p.2
  have hR : REPred R :=
    ((rePred_mem_ceEnumOp_listSet e).preimage
      (Primrec.snd.pair
        (primrec_listOfNat.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))).to_comp).and
      ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)).computablePred.to_re)
  let W' : Set ℕ := W ∪ {z : ℕ | ∃ w : ℕ, R (z, w)}
  have hW' : REPred (· ∈ W') := hW.or (REPred.exists_primcodable hR)
  refine ⟨W', hW', fun σ ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · intro hnot
    by_cases hσT : σ ∈ T
    · have hsub : ¬ (ceEnumOp e (listSet σ) ⊆ X) := fun hs ↦ hnot ⟨hσT, hs⟩
      rw [Set.not_subset] at hsub
      obtain ⟨w, hw_ce, hw_X⟩ := hsub
      refine ⟨2 ^ w, Or.inr ⟨w, ?_⟩, ?_⟩
      · simp only [R, Nat.unpair_pair, listOfNat_encode]
        exact ⟨hw_ce, trivial⟩
      · intro k hk
        have hk_eq : k = w := by simpa using hk
        rwa [hk_eq]
    · obtain ⟨u, huW, huX⟩ := mem_enumOp.mp ((hTW σ).mp hσT)
      exact ⟨u, Or.inl huW, huX⟩
  · rintro ⟨u, huW | ⟨w, hwR⟩, huX⟩ hmem
    · exact (hTW σ).mpr (mem_enumOp.mpr ⟨u, huW, huX⟩) hmem.1
    · simp only [R, Nat.unpair_pair, listOfNat_encode] at hwR
      rcases hwR with ⟨hw_ce, rfl⟩
      have hwXc : w ∈ Xᶜ := huX (by simp)
      exact hwXc (hmem.2 hw_ce)

private lemma coEnumBy_filter_comp_re {T : Set (List ℕ)} {X : Set ℕ}
    (hT : CoEnumBy T Xᶜ) (τ : List ℕ) {P : List ℕ → Prop} (hP : REPred fun σ ↦ ¬ P σ) :
    CoEnumBy {σ ∈ T | (σ <+: τ ∨ τ <+: σ) ∧ P σ} Xᶜ := by
  obtain ⟨W, hW, hTW⟩ := hT
  have hcomp : REPred fun σ : List ℕ ↦ ¬ (σ <+: τ ∨ τ <+: σ) :=
    ((primrecPred_isPrefix_list.comp (Primrec.id.pair (Primrec.const τ))).or
      (primrecPred_isPrefix_list.comp ((Primrec.const τ).pair Primrec.id))).not.computablePred.to_re
  let W' : Set ℕ :=
    W ∪ {z : ℕ | z.unpair.2 = 0 ∧
      (¬ (listOfNat z.unpair.1 <+: τ ∨ τ <+: listOfNat z.unpair.1) ∨ ¬ P (listOfNat z.unpair.1))}
  have hW' : REPred (· ∈ W') := by
    refine hW.or ?_
    have hz0 : REPred fun z : ℕ ↦ z.unpair.2 = 0 :=
      (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).computablePred.to_re
    let decFn := (primrec_listOfNat.comp (Primrec.fst.comp Primrec.unpair)).to_comp
    have hbad : REPred fun z : ℕ ↦
        ¬ (listOfNat z.unpair.1 <+: τ ∨ τ <+: listOfNat z.unpair.1) ∨ ¬ P (listOfNat z.unpair.1) :=
      (REPred.preimage decFn hcomp).or (REPred.preimage (Q := fun σ ↦ ¬ P σ) decFn hP)
    exact hz0.and hbad
  refine ⟨W', hW', fun σ ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · intro hnot
    by_cases hσT : σ ∈ T
    · refine ⟨0, Or.inr ?_, by simp⟩
      simp only [Set.mem_ofPred_eq, Nat.unpair_pair, listOfNat_encode, true_and]
      by_cases hcmp : σ <+: τ ∨ τ <+: σ
      · exact Or.inr fun hPσ ↦ hnot ⟨hσT, hcmp, hPσ⟩
      · exact Or.inl hcmp
    · obtain ⟨u, huW, huX⟩ := mem_enumOp.mp ((hTW σ).mp hσT)
      exact ⟨u, Or.inl huW, huX⟩
  · rintro ⟨u, huW | ⟨_, hbad⟩, huX⟩ hmem
    · exact (hTW σ).mpr (mem_enumOp.mpr ⟨u, huW, huX⟩) hmem.1
    · simp only [Nat.unpair_pair, listOfNat_encode] at hbad
      rcases hbad with hncmp | hnP
      · exact hncmp hmem.2.1
      · exact hnP hmem.2.2

private lemma isDownwardClosed_comp_filter {T : Set (List ℕ)} (hT : IsDownwardClosed T)
    (τ : List ℕ) {P : List ℕ → Prop}
    (hP : ∀ ⦃σ₁ σ₂ : List ℕ⦄, σ₁ <+: σ₂ → P σ₂ → P σ₁) :
    IsDownwardClosed {σ ∈ T | (σ <+: τ ∨ τ <+: σ) ∧ P σ} := by
  intro σ₁ σ₂ h12 ⟨h2T, h2cmp, h2P⟩
  refine ⟨hT h12 h2T, ?_, hP h12 h2P⟩
  rcases h2cmp with h2τ | hτ2
  · exact Or.inl (h12.trans h2τ)
  · rcases le_total σ₁.length τ.length with hlen | hlen
    · refine Or.inl (List.prefix_iff_eq_take.mpr
        (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_))
      have hi1 : i < σ₁.length := by simpa using hi
      have hi2 : i < σ₂.length := lt_of_lt_of_le hi1 h12.length_le
      have hiτ : i < τ.length := lt_of_lt_of_le hi1 hlen
      simp [List.getElem_take, h12.getElem hi1, hτ2.getElem hiτ]
    · refine Or.inr (List.prefix_iff_eq_take.mpr
        (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_))
      have hiτ : i < τ.length := by simpa using hi
      have hi1 : i < σ₁.length := lt_of_lt_of_le hiτ hlen
      have hi2 : i < σ₂.length := lt_of_lt_of_le hi1 h12.length_le
      simp [List.getElem_take, h12.getElem hi1, hτ2.getElem hiτ]

private lemma eq_tau_of_mem_of_length_eq {T : Set (List ℕ)} {τ σ : List ℕ}
    (hcomp : ∀ ρ ∈ T, ρ <+: τ ∨ τ <+: ρ) (hσ : σ ∈ T) (hlen : σ.length = τ.length) :
    σ = τ := by
  rcases hcomp σ hσ with hστ | hτσ
  · exact hστ.eq_of_length hlen
  · exact (hτσ.eq_of_length hlen.symm).symm

private lemma exists_tree_ceEnumOp_eq {X : Set ℕ} (hX : IsIntroenumerable X) :
    ∃ (T : Set (List ℕ)) (e : ℕ),
      IsDownwardClosed T ∧ HasPath T ∧ CoEnumBy T Xᶜ ∧
        ∀ p : ℕ → ℕ, (∀ n : ℕ, prefixWord p n ∈ T) → ceEnumOp e (pathRange p) = X := by
  have hX_inf : X.Infinite := (isIntroenumerable_iff.mp hX).1
  have hX_red : ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → EnumerationReducible X Y :=
    (isIntroenumerable_iff.mp hX).2
  by_contra hno
  push Not at hno
  let TreePred : Set (List ℕ) × List ℕ → Prop := fun p ↦
    p.1 ⊆ strictIncIn X ∧ IsDownwardClosed p.1 ∧ HasPath p.1 ∧ CoEnumBy p.1 Xᶜ ∧
      ∀ σ ∈ p.1, σ <+: p.2 ∨ p.2 <+: σ
  let State := { p : Set (List ℕ) × List ℕ // TreePred p }
  have hS0 : State :=
    ⟨(strictIncIn X, []), Set.Subset.rfl, strictIncIn_downward X, strictIncIn_hasPath hX_inf,
      strictIncIn_coEnumBy X, fun _ _ ↦ Or.inr (List.nil_prefix)⟩
  let step : (e : ℕ) → (S : State) → { S' : State //
      S'.1.1 ⊆ S.1.1 ∧ S'.1.2.length = S.1.2.length + 1 ∧ S.1.2 <+: S'.1.2 ∧
        ∀ q : ℕ → ℕ, (∀ n : ℕ, prefixWord q n ∈ S'.1.1) → ceEnumOp e (pathRange q) ≠ X } :=
    fun e S ↦ by
      classical
      let ST : Set (List ℕ) := S.1.1
      let Sτ : List ℕ := S.1.2
      have hSsub : ST ⊆ strictIncIn X := S.2.1
      have hSdown : IsDownwardClosed ST := S.2.2.1
      have hSpath : HasPath ST := S.2.2.2.1
      have hScoenum : CoEnumBy ST Xᶜ := S.2.2.2.2.1
      have hScomp : ∀ σ ∈ ST, σ <+: Sτ ∨ Sτ <+: σ := S.2.2.2.2.2
      let T' : Set (List ℕ) := {σ ∈ ST | ceEnumOp e (listSet σ) ⊆ X}
      have hT'_sub : T' ⊆ strictIncIn X := fun _ h ↦ hSsub h.1
      have hT'_down : IsDownwardClosed T' := by
        intro σ₁ σ₂ h12 ⟨h2T, h2ce⟩
        refine ⟨hSdown h12 h2T, ?_⟩
        rw [ceEnumOp_apply] at h2ce ⊢
        exact (enumOp_mono Set.Subset.rfl (listSet_mono_of_prefix h12)).trans h2ce
      have hT'_co : CoEnumBy T' Xᶜ := coEnumBy_filter_ceEnumOp_subset hScoenum e
      by_cases hp' : HasPath T'
      · have hnot : ∃ p : ℕ → ℕ, (∀ n : ℕ, prefixWord p n ∈ T') ∧
            ceEnumOp e (pathRange p) ≠ X :=
          hno T' e hT'_down hp' hT'_co
        let p := Classical.choose hnot
        have hp_path : ∀ n : ℕ, prefixWord p n ∈ T' := (Classical.choose_spec hnot).1
        have hp_ne : ceEnumOp e (pathRange p) ≠ X := (Classical.choose_spec hnot).2
        have hp_sub : ceEnumOp e (pathRange p) ⊆ X := by
          intro w hw
          obtain ⟨n, hn⟩ := mem_ceEnumOp_pathRange_iff.mp hw
          exact (hp_path n).2 hn
        have hz_ex : ∃ z ∈ X, z ∉ ceEnumOp e (pathRange p) := by
          by_contra h
          push Not at h
          exact hp_ne (Set.Subset.antisymm hp_sub h)
        let z := Classical.choose hz_ex
        have hzX : z ∈ X := (Classical.choose_spec hz_ex).1
        have hzp : z ∉ ceEnumOp e (pathRange p) := (Classical.choose_spec hz_ex).2
        let τ₁ := prefixWord p (Sτ.length + 1)
        let P : List ℕ → Prop := fun σ ↦ z ∉ ceEnumOp e (listSet σ)
        have hP_down : ∀ ⦃σ₁ σ₂ : List ℕ⦄, σ₁ <+: σ₂ → P σ₂ → P σ₁ := by
          intro σ₁ σ₂ h12 h2 h1
          dsimp [P] at h2
          rw [ceEnumOp_apply] at h1 h2
          exact h2 (enumOp_mono Set.Subset.rfl (listSet_mono_of_prefix h12) h1)
        have hP_re : REPred fun σ ↦ ¬ P σ := by
          have h1 := (rePred_mem_ceEnumOp_listSet e).preimage
            ((Primrec.const z).pair Primrec.id).to_comp
          exact h1.of_eq fun σ ↦ by simp [P]
        let T₁ : Set (List ℕ) := {σ ∈ T' | (σ <+: τ₁ ∨ τ₁ <+: σ) ∧ P σ}
        have hτ_eq : prefixWord p Sτ.length = Sτ :=
          eq_tau_of_mem_of_length_eq hScomp (hp_path Sτ.length).1 (length_prefixWord p _)
        have hτ_pref : Sτ <+: τ₁ := by
          rw [← hτ_eq]
          exact prefixWord_nat_prefix_of_le p (Nat.le_succ _)
        refine ⟨⟨(T₁, τ₁), fun _ h ↦ hT'_sub h.1,
            isDownwardClosed_comp_filter hT'_down τ₁ hP_down, ?_,
            coEnumBy_filter_comp_re hT'_co τ₁ hP_re, fun _ h ↦ h.2.1⟩,
          fun _ h ↦ h.1.1, length_prefixWord p _, hτ_pref, fun q hq hqX ↦ ?_⟩
        · refine ⟨p, fun n ↦ ⟨hp_path n, prefixWord_nat_comparable p n _, fun hz_ce ↦ hzp ?_⟩⟩
          exact mem_ceEnumOp_pathRange_iff.mpr ⟨n, hz_ce⟩
        · have hzq : z ∈ ceEnumOp e (pathRange q) := by rw [hqX]; exact hzX
          obtain ⟨n, hn⟩ := mem_ceEnumOp_pathRange_iff.mp hzq
          exact (hq n).2.2 hn
      · let p := Classical.choose hSpath
        have hp_path : ∀ n : ℕ, prefixWord p n ∈ ST := Classical.choose_spec hSpath
        let τ₁ := prefixWord p (Sτ.length + 1)
        let T₁ : Set (List ℕ) := {σ ∈ ST | (σ <+: τ₁ ∨ τ₁ <+: σ) ∧ True}
        have hτ_eq : prefixWord p Sτ.length = Sτ :=
          eq_tau_of_mem_of_length_eq hScomp (hp_path Sτ.length) (length_prefixWord p _)
        have hτ_pref : Sτ <+: τ₁ := by
          rw [← hτ_eq]
          exact prefixWord_nat_prefix_of_le p (Nat.le_succ _)
        have hT_re : REPred fun _ : List ℕ ↦ ¬ True :=
          ((Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 1)).computablePred.to_re).of_eq
            fun _ ↦ by simp
        refine ⟨⟨(T₁, τ₁), fun _ h ↦ hSsub h.1,
            isDownwardClosed_comp_filter hSdown τ₁ (fun _ _ _ _ ↦ trivial), ?_,
            coEnumBy_filter_comp_re hScoenum τ₁ hT_re, fun _ h ↦ h.2.1⟩,
          fun _ h ↦ h.1, length_prefixWord p _, hτ_pref, fun q hq hqX ↦ ?_⟩
        · exact ⟨p, fun n ↦ ⟨hp_path n, prefixWord_nat_comparable p n _, trivial⟩⟩
        · apply hp'
          refine ⟨q, fun n ↦ ⟨(hq n).1, ?_⟩⟩
          rw [← hqX, ceEnumOp_apply, ceEnumOp_apply]
          exact enumOp_mono Set.Subset.rfl (listSet_prefixWord_subset n)
  let seq : ℕ → State := fun e ↦ Nat.rec hS0 (fun k cur ↦ (step k cur).1) e
  have hseq_sub : ∀ e, (seq (e + 1)).1.1 ⊆ (seq e).1.1 := fun e ↦ (step e (seq e)).2.1
  have hseq_len : ∀ e, (seq (e + 1)).1.2.length = (seq e).1.2.length + 1 :=
    fun e ↦ (step e (seq e)).2.2.1
  have hseq_pref : ∀ e, (seq e).1.2 <+: (seq (e + 1)).1.2 := fun e ↦ (step e (seq e)).2.2.2.1
  have hseq_fail : ∀ (e : ℕ) (q : ℕ → ℕ), (∀ n, prefixWord q n ∈ (seq (e + 1)).1.1) →
      ceEnumOp e (pathRange q) ≠ X :=
    fun e ↦ (step e (seq e)).2.2.2.2
  have hseq_sub_le : ∀ {a b : ℕ}, a ≤ b → (seq b).1.1 ⊆ (seq a).1.1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hseq_sub _).trans ih
  have hseq_pref_le : ∀ {a b : ℕ}, a ≤ b → (seq a).1.2 <+: (seq b).1.2 := by
    intro a b hab
    induction hab with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hseq_pref _)
  have hseq_len_ge : ∀ e, e ≤ (seq e).1.2.length := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [hseq_len]; omega
  have htau_mem : ∀ e, (seq e).1.2 ∈ (seq e).1.1 := by
    intro e
    obtain ⟨p, hp⟩ := (seq e).2.2.2.1
    have hlen_mem := hp (seq e).1.2.length
    rwa [eq_tau_of_mem_of_length_eq (seq e).2.2.2.2.2 hlen_mem (length_prefixWord p _)] at hlen_mem
  let pStar : ℕ → ℕ := fun n ↦ (seq (n + 1)).1.2[n]'(by have := hseq_len_ge (n + 1); omega)
  have hpStar_mem : ∀ e n : ℕ, prefixWord pStar n ∈ (seq e).1.1 := by
    intro e n
    let m := max e n
    have hpref_m : prefixWord pStar n <+: (seq m).1.2 := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by
        simp [length_prefixWord, le_trans (le_max_right e n) (hseq_len_ge m)]) fun i hi _ ↦ ?_
      have hin : i < n := by simpa [length_prefixWord] using hi
      have him : i + 1 ≤ m := by omega
      have hpr := hseq_pref_le him
      have hi_len : i < (seq (i + 1)).1.2.length := by have := hseq_len_ge (i + 1); omega
      simp only [List.getElem_take, getElem_prefixWord, pStar]
      exact hpr.getElem hi_len
    exact (seq e).2.2.1 hpref_m (hseq_sub_le (le_max_left e n) (htau_mem m))
  have hpStar_inc : StrictMono pStar := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hmem := (seq 0).2.1 (hpStar_mem 0 (n + 2))
    have hlt := hmem.1 n (by rw [length_prefixWord]; omega)
    simpa [getElem_prefixWord] using hlt
  have hpStar_sub : pathRange pStar ⊆ X := by
    rintro y ⟨i, rfl⟩
    have hmem := (seq 0).2.1 (hpStar_mem 0 (i + 1))
    exact hmem.2 (pStar i) (mem_prefixWord_nat_iff.mpr ⟨i, Nat.lt_succ_self i, rfl⟩)
  have hpStar_inf : (pathRange pStar).Infinite :=
    Set.infinite_range_of_injective hpStar_inc.injective
  have hred : EnumerationReducible X (pathRange pStar) :=
    hX_red (pathRange pStar) hpStar_sub hpStar_inf
  obtain ⟨e, he⟩ := enumerationReducible_iff_exists_ceEnumOp.mp hred
  exact hseq_fail e pStar (fun n ↦ hpStar_mem (e + 1) n) he

end IntroenumerableToHyperCototal

/-- Goh–Jacobsen-Grocott–Miller–Soskova theorem: every introenumerable set is hyper-cototal. -/
theorem isHyperCototal_of_isIntroenumerable {X : Set ℕ}
    (hX : IsIntroenumerable X) : IsHyperCototal X := by
  obtain ⟨T, e, _, hpath, ⟨W_T, hW_T, hTW⟩, he⟩ := exists_tree_ceEnumOp_eq hX
  let R : ℕ × ℕ → Prop := fun p ↦
    Nat.pair p.1.unpair.2.unpair.1 p.2 ∈ ceSet e ∧
      ∀ k ∈ p.2.bitIndices, k ∈ listOfNat p.1.unpair.1
  have hR : REPred R := by
    have h1 : REPred fun p : ℕ × ℕ ↦ Nat.pair p.1.unpair.2.unpair.1 p.2 ∈ ceSet e :=
      REPred.preimage
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))
          Primrec.snd).to_comp
        (rePred_mem_ceSet e)
    have hrel : PrimrecRel fun (k : ℕ) (p : ℕ × ℕ) ↦ k ∈ listOfNat p.1.unpair.1 :=
      primrecPred_mem_list.comp
        (Primrec.fst.pair
          (primrec_listOfNat.comp (Primrec.fst.comp
            (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))))
    have h2 : REPred fun p : ℕ × ℕ ↦ ∀ k ∈ p.2.bitIndices, k ∈ listOfNat p.1.unpair.1 :=
      ((hrel.forall_mem_list.comp (Primrec.nat_bitIndices.comp Primrec.snd)
        Primrec.id).of_eq fun _ ↦ Iff.rfl).computablePred.to_re
    exact h1.and h2
  let W : Set ℕ :=
    {z : ℕ |
      Nat.pair z.unpair.1 z.unpair.2.unpair.2 ∈ W_T ∨
        (z.unpair.2.unpair.2 = 0 ∧ ∃ v : ℕ, R (z, v))}
  have hW : REPred (· ∈ W) := by
    have h1 : REPred fun z : ℕ ↦ Nat.pair z.unpair.1 z.unpair.2.unpair.2 ∈ W_T :=
      REPred.preimage
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp
        hW_T
    have h2 : REPred fun z : ℕ ↦ z.unpair.2.unpair.2 = 0 :=
      (Primrec.eq.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.const 0)).computablePred.to_re
    exact h1.or (h2.and (REPred.exists_primcodable hR))
  rw [isHyperCototal_iff, hyperEnumerationReducible_def]
  refine ⟨W, hW, Set.ext fun x ↦ ?_⟩
  rw [mem_hyperEnumOp]
  constructor
  · intro hxW
    obtain ⟨p, hp⟩ := hpath
    obtain ⟨n, u, huW, huX⟩ := hxW p
    simp only [W, Set.mem_ofPred_eq, Nat.unpair_pair, R, listOfNat_encode] at huW
    rcases huW with huWT | ⟨_, v, hv_ce, hv_bits⟩
    · have hnot : prefixWord p n ∉ T :=
        (hTW (prefixWord p n)).mpr (mem_enumOp.mpr ⟨u, huWT, huX⟩)
      exact absurd (hp n) hnot
    · rw [← he p hp, mem_ceEnumOp]
      refine ⟨v, hv_ce, fun k hk ↦ ?_⟩
      exact listSet_prefixWord_subset n (hv_bits k (by simpa using hk))
  · intro hxX f
    by_cases hf : ∀ n : ℕ, prefixWord f n ∈ T
    · have hxf : x ∈ ceEnumOp e (pathRange f) := by rwa [he f hf]
      obtain ⟨n, hn⟩ := mem_ceEnumOp_pathRange_iff.mp hxf
      rw [mem_ceEnumOp] at hn
      obtain ⟨v, hv_ce, hv_sub⟩ := hn
      refine ⟨n, 0, ?_, by simp⟩
      simp only [W, Set.mem_ofPred_eq, Nat.unpair_pair, R, listOfNat_encode]
      refine Or.inr ⟨trivial, v, hv_ce, fun k hk ↦ ?_⟩
      exact hv_sub (by simpa using hk)
    · push Not at hf
      obtain ⟨n, hn⟩ := hf
      obtain ⟨u, huWT, huX⟩ := mem_enumOp.mp ((hTW (prefixWord f n)).mp hn)
      refine ⟨n, u, ?_, huX⟩
      simp only [W, Set.mem_ofPred_eq, Nat.unpair_pair]
      exact Or.inl huWT

/-- Every introenumerable enumeration degree is a hyper-cototal enumeration degree. -/
theorem hasHyperCototalEDegree_of_hasIntroenumerableEDegree {A : Set ℕ}
    (hA : HasIntroenumerableEDegree A) : HasHyperCototalEDegree A := by
  rw [hasIntroenumerableEDegree_iff] at hA
  obtain ⟨B, hAB, hB⟩ := hA
  rw [hasHyperCototalEDegree_iff]
  exact ⟨B, hAB, isHyperCototal_of_isIntroenumerable hB⟩

/-- `IntroenumerableToHyperCototalHypothesis` holds unconditionally under standard Lean axioms. -/
theorem introenumerableToHyperCototalHypothesis : IntroenumerableToHyperCototalHypothesis :=
  fun _ ↦ hasHyperCototalEDegree_of_hasIntroenumerableEDegree

/-- Theorem 1.6: the hierarchy of cototal, uniformly introenumerable,
introenumerable, and hyper-cototal enumeration degrees. -/
theorem degree_hierarchy_relations :
    (∀ A : Set ℕ, HasCototalEDegree A → HasUniformlyIntroenumerableEDegree A) ∧
    (∀ A : Set ℕ, HasUniformlyIntroenumerableEDegree A → HasIntroenumerableEDegree A) ∧
    (∀ A : Set ℕ, HasIntroenumerableEDegree A → HasHyperCototalEDegree A) :=
  ⟨fun _ ↦ hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree,
   fun _ ↦ hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree,
   fun _ ↦ hasHyperCototalEDegree_of_hasIntroenumerableEDegree⟩

/-- Lemma 2.5: every set of hyper-cototal enumeration degree is hyper-cototal. -/
theorem isHyperCototal_of_hasHyperCototalEDegree {A : Set ℕ}
    (hA : HasHyperCototalEDegree A) : IsHyperCototal A := by
  rw [hasHyperCototalEDegree_iff] at hA
  obtain ⟨B, hAB, hB⟩ := hA
  rw [isHyperCototal_iff] at hB ⊢
  obtain ⟨hAB₁, hAB₂⟩ := enumerationEquiv_iff.mp hAB
  exact (hyperEnumerationReducible_of_enumerationReducible hAB₁).trans
    (hB.trans (hyperEnumerationReducible_compl_of_enumerationReducible hAB₂))

end Papers.arxiv_2402_08247
